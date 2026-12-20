/-! Integer packing for the pair tests. One row represents 256 separate
scores as digits to the base 2^96. The proofs are in TowerDigits. -/
namespace Erdos23.N5.Tower

abbrev Gate := Nat × Nat

def gateIndex (g : Gate) (i : Nat) :=
  if i = g.1 then g.2 else if i = g.2 then g.1 else i

def gateMask (g : Gate) (x : Nat) : Nat :=
  let gap := g.2-g.1
  let y := (x ^^^ (x >>> gap)) &&& (1 <<< g.1)
  x ^^^ y ^^^ (y <<< gap)

def shuffleIndex (s : List Gate) (i : Nat) : Nat := s.foldl (fun m g => gateIndex g m) i
def shuffleMask (s : List Gate) (x : Nat) : Nat := s.foldr gateMask x

def stripe (n : Nat) := ((1 <<< (96*n)) - 1) / ((1 <<< 96)-1)
def digit (x i : Nat) := (x >>> (96*i)) % (1 <<< 96)
def selector (a : Nat) : Nat :=
  let k := 192 * (1 <<< a)
  ((((1 <<< 24576) - 1) / ((1 <<< k)+1)) <<< k)

def gateWord (g : Gate) (x : Nat) : Nat :=
  let gap := 192 * ((1 <<< g.2)-(1 <<< g.1))
  let keep := selector g.1 &&& (((1 <<< 24576)-1) ^^^ selector g.2)
  let y := (x ^^^ (x >>> gap)) &&& keep
  x ^^^ y ^^^ (y <<< gap)

def shuffleWord (s : List Gate) (x : Nat) := s.foldl (fun m g => gateWord g m) x

def repeatFour (x : Nat) : Nat :=
  let y := x ||| (x <<< 6144)
  y ||| (y <<< 12288)

def UnitBias : Int := 1073741824
def RowBias : Int := 19342813113834066795298816

structure Factor where
  row : Nat → Nat

def Factor.val (r : Factor) (x y : Nat) : Int :=
  (digit (r.row x) y : Int) - UnitBias

def Factor.expr (r : Factor) (x y v : Nat) : Int :=
  let a := r.val x y
  let b := r.val (y / 2) (2*(v%32) + v/64)
  380*a*((2*a+72*b)*(stripe 64 : Int) +
    306*((r.row (v%32) % (1 <<< 6144) : Nat) - UnitBias * (stripe 64 : Int)))

def block (L : List Factor) (x y v : Nat) : Nat :=
  (RowBias * (stripe 64 : Int) + (L.map fun r => r.expr x y v).sum).toNat

structure Join where
  src : Nat
  x : Nat
  y : Nat
  swaps : List Gate

def Join.word (L : Nat → List Factor) (j : Join) (s : Nat) :=
  shuffleWord j.swaps (repeatFour (block (L j.src) j.x j.y (shuffleMask j.swaps s)))

def bundle (L : Nat → List Factor) (J : List Join) (s : Nat) : Nat :=
  (J.map fun j => j.word L s).sum

end Erdos23.N5.Tower
