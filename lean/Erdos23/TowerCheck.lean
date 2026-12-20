import Erdos23.TowerWord

/-! Finite predicates in the certificate. They only need the Lean core. -/
namespace Erdos23.N5.Tower

def line (g i : Nat) := (g >>> (9*i)) % 512
def graph (g i j : Nat) : Bool := (line g i).testBit j
def eligible (b g s : Nat) : Bool :=
  (s < 2^b) && (List.range b).all fun i =>
    !(s.testBit i) || ((line g i &&& s) == 0)

def RowTest (fs : Nat → List Factor) (g : Nat) (J : List Join)
    (row : Nat → Nat) (s : Nat) : Bool :=
  !(eligible 7 g s) || (bundle fs J s == row s)

def Region (test : Nat → Bool) (a b : Nat) : Prop :=
  ∀ i : Nat, a ≤ i → i < b → test i = true

theorem region_ok {t : Nat → Bool} {a b : Nat}
    (h : ∀ j : Fin (b-a), t (a+j.val) = true) : Region t a b := by
  intro i lo hi
  have hh := h ⟨i-a,by omega⟩
  change t (a+(i-a)) = true at hh
  rwa [show a+(i-a) = i by omega] at hh

theorem region_join {t : Nat → Bool} {a b c : Nat} (l : Region t a b)
    (r : Region t b c) : Region t a c := by
  intro i lo hi
  by_cases h : i < b
  · exact l i lo h
  · exact r i (by omega) hi

def goodFactorAt (r : Factor) (i : Nat) : Bool :=
  let x := i / 64
  let y := i % 64
  (digit (r.row x) y ≤ 2147483648) &&
    (digit (r.row x) y == digit (r.row (y/2)) (2*x + y%2))

def goodFactorsAt (L : List Factor) (i : Nat) : Bool :=
  L.all fun r => goodFactorAt r i

end Erdos23.N5.Tower
