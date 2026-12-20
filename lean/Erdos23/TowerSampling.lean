import Erdos23.CutBasic
import Erdos23.TowerRates
import Mathlib.Tactic.Ring

/-! Ordered sums on distinct vertices, the pair overlap identity and
the cut count. This module is independent of the degree analysis. -/
namespace Erdos23.N5.Tower
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {V : Type}

noncomputable def take1 (S : Finset V) (g : V → ℤ) := ∑ x ∈ S, g x

noncomputable def take2 (S : Finset V) (g : V → V → ℤ) : ℤ :=
  ∑ a ∈ S, take1 (S.erase a) (g a)

noncomputable def take3 (S : Finset V) (g : V → V → V → ℤ) : ℤ :=
  ∑ a ∈ S, take2 (S.erase a) (g a)

noncomputable def take4 (S : Finset V) (g : V → V → V → V → ℤ) : ℤ :=
  ∑ a ∈ S, take3 (S.erase a) (g a)

theorem swap2 (S : Finset V) (g : V → V → ℤ) :
    take2 S g = take2 S (fun a b => g b a) := by
  have h (f : V → V → ℤ) :
      take2 S f = ∑ x ∈ S, ∑ y ∈ S, if y ≠ x then f x y else 0 := by
    unfold take2 take1
    apply sum_congr rfl
    intro x _
    rw [← sum_filter]
    congr 1
    ext y
    simp [and_comm]
  rw [h,h,sum_comm]
  simp only [ne_comm]

theorem peel_take2 (u : V → V → ℤ) (hu : ∀ x y, u x y = u y x) {S : Finset V}
    {x : V} (hx : x ∈ S) :
    take2 S u = 2 * (∑ z ∈ S.erase x, u x z) + take2 (S.erase x) u := by
  unfold take2 take1
  have h (y : V) (hy : y ∈ S.erase x) :
      (∑ z ∈ S.erase y, u y z) = u x y + ∑ z ∈ (S.erase x).erase y, u y z := by
    have hxy := mem_erase.mpr ⟨(mem_erase.mp hy).1.symm,hx⟩
    rw [hu x y,erase_right_comm,add_sum_erase _ _ hxy]
  rw [← add_sum_erase S _ hx, sum_congr rfl h, sum_add_distrib]
  ring

theorem overlap (S : Finset V) (u : V → V → ℤ) (hu : ∀ x y, u x y = u y x) :
    take2 S (fun x y => u x y * (2*u x y +
      4*(∑ z ∈ (S.erase x).erase y, u y z) + take2 ((S.erase x).erase y) u)) =
      take2 S u * take2 S u := by
  let p (x y : V) := ∑ z ∈ (S.erase x).erase y, u y z
  have h (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S.erase x) :
      take2 S u = 2*u x y + 2*p y x + 2*p x y + take2 ((S.erase x).erase y) u := by
    rw [peel_take2 u hu hx,peel_take2 u hu hy,← add_sum_erase _ (u x) hy]
    unfold p
    rw [show (S.erase y).erase x = (S.erase x).erase y from erase_right_comm]
    ring
  have hswap : take2 S (fun x y => u x y * p x y) =
      take2 S (fun x y => u x y * p y x) := by
    rw [swap2]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by dsimp; rw [hu b a]
  have hpre : take2 S u * take2 S u = take2 S (fun x y => u x y *
      (2*u x y + 2*p y x + 2*p x y + take2 ((S.erase x).erase y) u)) := by
    unfold take2 take1
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y hy => ?_
    exact congrArg (u x y * ·) (h x hx y hy)
  rw [hpre]
  change take2 S (fun x y => u x y * (2*u x y + 4*p x y + _)) = _
  have expand (a b c d : ℤ) : a*(2*a+2*b+2*c+d) =
      a*(2*a+4*c+d) + 2*(a*b) - 2*(a*c) := by ring
  conv_rhs => simp only [expand]
  unfold take2 take1 at hswap ⊢
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [hswap]
  ring

variable (G : SimpleGraph V)

noncomputable def edgeB (a b : V) : Bool := decide (G.Adj a b)

theorem edgeB_comm (x y : V) : edgeB G x y = edgeB G y x := by simp [edgeB,adj_comm]

noncomputable def ink (f : V → Bool) (x y : V) :=
  lit (edgeB G x y) (f x) (f y)

noncomputable def inside (R : Finset V) (f : V → Bool) :=
  ∑ x ∈ R, ∑ y ∈ R, ink G f x y

theorem ink_symm (f : V → Bool) (x y : V) : ink G f x y = ink G f y x := by
  unfold ink
  rw [edgeB_comm G x y]
  cases f x <;> cases f y <;> rfl

theorem ink_self (f : V → Bool) (x : V) : ink G f x x = 0 := by
  simp [ink,lit,edgeB]

private theorem inside_union {R T : Finset V} (hd : Disjoint R T) (f : V → Bool) :
    inside G (R ∪ T) f = inside G R f + inside G T f +
      2*(∑ x ∈ R, ∑ y ∈ T, ink G f x y) := by
  have hs : (∑ x ∈ T, ∑ y ∈ R, ink G f x y) = ∑ x ∈ R, ∑ y ∈ T, ink G f x y := by
    rw [sum_comm]
    simp only [ink_symm]
  unfold inside
  simp only [sum_union hd,sum_add_distrib]
  omega

theorem inside_distinct (R : Finset V) (f : V → Bool) :
    inside G R f = ∑ x ∈ R, ∑ y ∈ R.erase x, ink G f x y := by
  apply sum_congr rfl
  intro x hx
  rw [← add_sum_erase R (ink G f x) hx,ink_self,zero_add]

variable [Fintype V]

private theorem inside_const (S : Finset V) (f : V → Bool) {b : Bool}
    (h : ∀ x ∈ S, f x = b) : inside G S f = (innerTwice G S : ℤ) := by
  unfold inside innerTwice
  rw [Nat.cast_sum]
  refine sum_congr rfl fun x hx => ?_
  have he : S.filter (fun y => G.Adj x y) = G.neighborFinset x ∩ S := by
    ext y
    simp [and_comm]
  have eq := sum_congr (s₁ := S) (s₂ := S) rfl fun y hy =>
    show ink G f x y = if G.Adj x y then (1:ℤ) else 0 by
      simp [ink,lit,h x hx,h y hy,edgeB]
  rw [eq,sum_boole,he]
  rfl

theorem inside_all (f : V → Bool) :
    inside G univ f = (costTwice G (univ.filter fun x => f x = true) : ℤ) := by
  let C := univ.filter fun x => f x = true
  have ht : ∀ x ∈ C, f x = true := fun _ hx => (mem_filter.mp hx).2
  have hf : ∀ x ∈ Cᶜ, f x = false := by
    intro x hx
    simpa [C] using hx
  have hz : (∑ x ∈ C, ∑ y ∈ Cᶜ, ink G f x y) = 0 := by
    exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [ink,lit,ht x hx,hf y hy]
  change _ = (costTwice G C : ℤ)
  rw [← Finset.union_compl C, inside_union G disjoint_compl_right, hz,
    inside_const G C f ht, inside_const G Cᶜ f hf,costTwice,Nat.cast_add]
  omega

end Erdos23.N5.Tower
