module

public import Erdos23.CutBasic

/-! Simultaneous flips from the residual graph into a vertex neighborhood. -/

@[expose] public section

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Truncated subtraction discards the losses of unprofitable flips. -/
noncomputable def gain (R : Finset V) (x : V) : ℕ :=
  2 * localDeg G R x - G.degree x

private theorem cut_degree_identity (S : Finset V) :
    costTwice G S + 2 * (∑ x ∈ S, G.degree x) =
      2 * G.edgeFinset.card + 2 * innerTwice G S := by
  rw [twice_card_edges G S, innerTwice]
  simp_rw [← localDeg_add_compl G S, sum_add_distrib]
  omega

/-- For an independent set of profitable flips, the individual gains add exactly.
Use an additive identity throughout to avoid cancellation in truncated subtraction. -/
theorem costTwice_flip {v : V} {J : Finset V} (hj : J ⊆ residual G v)
    (hi : G.IsIndepSet ↑J) (hp : ∀ x ∈ J, G.degree x ≤ 2 * localDeg G (residual G v) x) :
    costTwice G (G.neighborFinset v ∪ J) + 2 * (∑ x ∈ J, gain G (residual G v) x) =
      costTwice G (G.neighborFinset v) := by
  have hd : Disjoint J (G.neighborFinset v) := by
    exact disjoint_left.mpr fun x hx hxA => mem_compl.mp (hj hx) (mem_insert_of_mem hxA)
  have hg : (∑ x ∈ J, gain G (residual G v) x) +
      2 * (∑ x ∈ J, localDeg G (G.neighborFinset v) x) = ∑ x ∈ J, G.degree x := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have h := localDeg_residual_add G (hj hx)
    have h' := hp x hx
    unfold gain
    omega
  rw [union_comm]
  have h₁ := cut_degree_identity G (G.neighborFinset v)
  have h₂ := cut_degree_identity G (J ∪ G.neighborFinset v)
  rw [sum_union hd, innerTwice_union G hd, innerTwice_eq_zero G hi] at h₂
  omega

theorem independent_gain_le (ht : G.CliqueFree 3) (v : V) (b k : ℕ)
    (hbad : ¬ HasCut G b) (hh : innerTwice G (residual G v) = 2 * (b + 1 + k))
    (I : Finset V) (hI : I ⊆ residual G v) (hi : G.IsIndepSet ↑I) :
    (∑ x ∈ I, gain G (residual G v) x) ≤ k := by
  let J := I.filter fun x => G.degree x < 2 * localDeg G (residual G v) x
  have hj : J ⊆ I := filter_subset _ _
  have he : (∑ x ∈ J, gain G (residual G v) x) = ∑ x ∈ I, gain G (residual G v) x := by
    apply sum_subset hj
    intro x hx hxJ
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => hxJ (mem_filter.mpr ⟨hx, h⟩))
  have hf := costTwice_flip G (hj.trans hI) (hi.mono (coe_subset.mpr hj))
    (fun x hx => le_of_lt (mem_filter.mp hx).2)
  rw [he, costTwice_neighborFinset G ht, hh] at hf
  have hl := costTwice_lower_bound G hbad (G.neighborFinset v ∪ J)
  omega

theorem gain_le_of_mem_residual (ht : G.CliqueFree 3) (v : V) (b k : ℕ)
    (hbad : ¬ HasCut G b) (hh : innerTwice G (residual G v) = 2 * (b + 1 + k))
    {x : V} (hx : x ∈ residual G v) : gain G (residual G v) x ≤ k := by
  simpa using independent_gain_le G ht v b k hbad hh {x} (singleton_subset_iff.mpr hx)
    (by simp [IsIndepSet])

theorem weighted_neighbor_sum (R : Finset V) (w : V → ℕ) :
    (∑ y ∈ R, ∑ x ∈ G.neighborFinset y ∩ R, w x) =
      ∑ x ∈ R, localDeg G R x * w x :=
  sum_neighbor_inter G R R w

theorem neighborhood_flip_bound (ht : G.CliqueFree 3) (v : V) (b k : ℕ)
    (hbad : ¬ HasCut G b) (hh : innerTwice G (residual G v) = 2 * (b + 1 + k)) :
    let R := residual G v
    (∑ x ∈ R, localDeg G R x * gain G R x) ≤ R.card * k := by
  let R := residual G v
  change (∑ x ∈ R, localDeg G R x * gain G R x) ≤ R.card * k
  rw [← weighted_neighbor_sum, ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro y _
  exact independent_gain_le G ht v b k hbad hh _ inter_subset_right
    ((indep_neighborFinset G ht y).mono (coe_subset.mpr inter_subset_left))

end Erdos23
