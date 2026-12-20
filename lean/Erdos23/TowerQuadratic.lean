import Erdos23.TowerEmb

/-! Order-nine certificate. These identities use ordered samples without
replacement. In particular both orientations of an unordered pair count. -/
namespace Erdos23.N5.Tower
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] (G : SimpleGraph V) {b : ℕ}

section
omit [Fintype V]

def singleScore (a b : ℤ) : ℤ := 18*a*(a+17*b)
def pairScore (a b d : ℤ) : ℤ := 380*a*(2*a+72*b+306*d)

theorem single_score_sum (S : Finset V) (h : S.card = 18) (a : V → ℤ) :
    take2 S (fun x y => singleScore (a x) (a y)) =
      306 * (∑ x ∈ S, a x)^2 := by
  have step (x) (hx : x ∈ S) :
      (∑ y ∈ S.erase x, singleScore (a x) (a y)) =
        306*a x*(∑ y ∈ S, a y) := by
    rw [← add_sum_erase S a hx]
    simp only [singleScore,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
      card_erase_of_mem hx,h]
    norm_num
    ring
  unfold take2 take1
  rw [sum_congr rfl step, ← sum_mul, ← mul_sum]
  ring

theorem pair_score_sum (S : Finset V) (h : S.card = 20) (a : V → V → ℤ)
    (ha : ∀ x y, a x y = a y x) :
    take4 S (fun x y z w => pairScore (a x y) (a y z) (a z w)) =
      116280 * (take2 S a)^2 := by
  let Q (x y : V) := a x y * (2*a x y +
    4 * (∑ z ∈ (S.erase x).erase y, a y z) + take2 ((S.erase x).erase y) a)
  have step (x) (hx : x ∈ S) (y) (hy : y ∈ S.erase x) :
      take2 ((S.erase x).erase y) (fun z w => pairScore (a x y) (a y z) (a z w)) =
        116280 * Q x y := by
    let R := (S.erase x).erase y
    have hr : R.card = 18 := by
      unfold R
      rw [card_erase_of_mem hy,card_erase_of_mem hx,h]
    have last (z) (hz : z ∈ R) :
        (∑ w ∈ R.erase z, pairScore (a x y) (a y z) (a z w)) =
          380*a x y * (17*(2*a x y+72*a y z)+306*(∑ w ∈ R.erase z, a z w)) := by
      simp only [pairScore,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
        card_erase_of_mem hz,hr]
      push_cast
      ring
    change (∑ z ∈ R, ∑ w ∈ R.erase z, pairScore (a x y) (a y z) (a z w)) = _
    rw [sum_congr rfl last]
    simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,hr]
    unfold Q take2 take1 R
    norm_num
    ring
  have hq : take2 S Q = take2 S a * take2 S a := overlap S a ha
  have first : take4 S (fun x y z w => pairScore (a x y) (a y z) (a z w)) =
      take2 S (fun x y => 116280 * Q x y) :=
    sum_congr rfl fun x hx => sum_congr rfl (step x hx)
  rw [first,sq,← hq]
  simp only [take2,take1,← mul_sum]

theorem total2_add (S : Finset V) (f g : V → V → ℤ) :
    take2 S (fun x y => f x y + g x y) = take2 S f + take2 S g := by
  simp only [take2,take1,sum_add_distrib]

theorem total4_add (S : Finset V) (f g : V → V → V → V → ℤ) :
    take4 S (fun x y z t => f x y z t + g x y z t) = take4 S f + take4 S g := by
  simp only [take4,take3,take2,take1,sum_add_distrib]

end

theorem total_mono (g : Pattern) {f h : (Fin b → V) → ℤ}
    (le : ∀ u, Fits G g u → f u ≤ h u) : total G g f ≤ total G g h := by
  apply sum_le_sum
  intro u _
  by_cases hu : Fits G g u
  · simp [hu,le u hu]
  · simp [hu]

theorem total_pos (g : Pattern) {f : (Fin b → V) → ℤ}
    (hf : ∀ u, Fits G g u → 0 ≤ f u) : 0 ≤ total G g f := by
  apply sum_nonneg
  intro u _
  by_cases hu : Fits G g u
  · simp [hu,hf u hu]
  · simp [hu]

theorem total_add (g : Pattern) (f h : (Fin b → V) → ℤ) :
    total G g (fun u => f u + h u) = total G g f + total G g h := by
  unfold total
  rw [← sum_add_distrib]
  exact sum_congr rfl fun u _ => by split <;> simp

theorem total_sum {C : Type} (g : Pattern) (s : Finset C) (f : C → (Fin b → V) → ℤ) :
    total G g (fun u => ∑ c ∈ s, f c u) = ∑ c ∈ s, total G g (f c) := by
  unfold total
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : Fits G g u <;> simp [hu]

end Erdos23.N5.Tower
