import Erdos23.TowerGate

/-! Finite routing data used in the order-nine certificate. Each list
belongs to a target. The reverse index points to the target and slot
for each permitted extension of a source. -/
namespace Erdos23.N5.Tower

def adjoin (g : Nat → Nat → Bool) (s : Nat) : Nat → Nat → Bool
  | 0, 0 => false
  | 0, j+1 => s.testBit j
  | i+1, 0 => s.testBit i
  | i+1, j+1 => g i j

def pairEligible (g x y : Nat) :=
  eligible 5 g x && eligible 5 g (y/2) &&
    ((y%2 == 0) || ((x &&& (y/2)) == 0))

def isoCheck (n : Nat) (p : Nat → Nat) (g h : Nat → Nat → Bool) :=
  (List.range n).all fun i =>
    (p i < n) && (List.range n).all fun j =>
      ((p i != p j) || (i == j)) && (g i j == h (p i) (p j))

structure Link where
  src : Nat
  s : Nat
  p : Nat

def Link.idx (a : Link) (i : Nat) := (a.p >>> (4*i)) % 16
def Join.idx (a : Join) (i : Nat) :=
  shuffleIndex a.swaps (if i == 0 then 6 else if i == 1 then 5 else i-2)

def addr (out : Nat → Nat) (s : Nat) := (out s / 256,out s % 256)

structure Route (A : Type) where
  n : Nat
  m : Nat
  width : Nat
  accepts : Nat → Nat → Bool
  source : A → Nat
  tag : A → Nat
  valid : Nat → A → Bool
  incoming : Nat → List A
  default : A
  find : Nat → Nat → Nat

variable {A : Type}

def Route.atSlot (r : Route A) (j i : Nat) : A :=
  (r.incoming j).getD i r.default

def Route.forward (r : Route A) (i : Nat) : Bool :=
  (List.range r.width).all fun s =>
    !(r.accepts i s) ||
      let pos := addr (r.find i) s
      let a := r.atSlot pos.1 pos.2
      (pos.1 < r.m) && (pos.2 < (r.incoming pos.1).length) &&
        (r.source a == i) && (r.tag a == s)

def Route.backward (r : Route A) (j : Nat) : Bool :=
  let n := (r.incoming j).length
  (n ≤ 256) && (List.range n).all fun k =>
    let a := r.atSlot j k
    let i := r.source a
    let s := r.tag a
    (i < r.n) && (s < r.width) && r.accepts i s && (addr (r.find i) s == (j,k)) &&
      r.valid j a

def Route.Sound (r : Route A) : Prop :=
  Region r.forward 0 r.n ∧ Region r.backward 0 r.m

def links (b n m : Nat) (G H : Nat → Nat) (L : Nat → List Link)
    (F : Nat → Nat → Nat) : Route Link where
  n := n
  m := m
  width := 2^b
  accepts i := eligible b (G i)
  source := Link.src
  tag := Link.s
  valid j a := isoCheck (b+1) a.idx (adjoin (graph (G a.src)) a.s) (graph (H j))
  incoming := L
  default := ⟨0,0,0⟩
  find := F

def joins (G H : Nat → Nat) (L : Nat → List Join) (F : Nat → Nat → Nat) : Route Join where
  n := 14
  m := 107
  width := 2048
  accepts i s := pairEligible (G i) (s%32) (s/32)
  source := Join.src
  tag a := a.x+32*a.y
  valid j a := (a.x < 32) && (a.y < 64) && a.swaps.all goodGate &&
    isoCheck 7 a.idx (adjoin (adjoin (graph (G a.src)) a.x) a.y) (graph (H j))
  incoming := L
  default := ⟨0,0,0,[]⟩
  find := F

def relabel (p : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (s.testBit (p 0)).toNat + 2*relabel (fun i => p (i+1)) s k

end Erdos23.N5.Tower
