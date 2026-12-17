import Erdos23.NeighborhoodFlip

/-! Two-step flips exchanging part of a neighborhood with an independent residual set. -/

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Moving a neighbor of the root first increases the signed gain by two. -/
noncomputable def twoStepGain (R : Finset V) (x : V) : ℕ :=
  2 * localDeg G R x + 2 - G.degree x

theorem localDeg_neighborFinset_eq_sub {v x : V} (hx : x ∈ residual G v) :
    localDeg G (G.neighborFinset v) x = G.degree x - localDeg G (residual G v) x := by
  have := localDeg_residual_add G hx
  omega

theorem codegree_twoStepGain_eq {v x : V} (hx : x ∈ residual G v) :
    localDeg G (G.neighborFinset v) x * twoStepGain G (residual G v) x =
      (G.degree x - localDeg G (residual G v) x) *
        (2 * localDeg G (residual G v) x + 2 - G.degree x) := by
  rw [localDeg_neighborFinset_eq_sub G hx, twoStepGain]

private theorem cut_degree_identity (S : Finset V) :
    costTwice G S + 2 * (∑ x ∈ S, G.degree x) =
      2 * G.edgeFinset.card + 2 * innerTwice G S := by
  rw [twice_card_edges G S, innerTwice]
  simp_rw [← localDeg_add_compl G S, sum_add_distrib]
  omega

/-- Exchange J in the neighborhood for I in the residual graph. Edges between
J and I correct the sum of the individual gains, which can have either sign. -/
private theorem exchange_bound (ht : G.CliqueFree 3) (v : V) (b k : ℕ)
    (hbad : ¬ HasCut G b) (hh : innerTwice G (residual G v) = 2 * (b + 1 + k))
    {I J : Finset V} (hI : I ⊆ residual G v) (hi : G.IsIndepSet ↑I)
    (hJ : J ⊆ G.neighborFinset v) :
    (∑ x ∈ I, 2 * localDeg G (residual G v) x) + 2 * (∑ a ∈ J, localDeg G I a) ≤
      (∑ x ∈ I, G.degree x) + k + ∑ a ∈ J, G.degree a := by
  let A := G.neighborFinset v
  let B := A \ J
  have hd : Disjoint I B := disjoint_left.mpr fun _ hx hy =>
    mem_compl.mp (hI hx) (mem_insert_of_mem (mem_sdiff.mp hy).1)
  have hb : G.IsIndepSet ↑B :=
    (indep_neighborFinset G ht v).mono (coe_subset.mpr sdiff_subset)
  have hcross : (∑ a ∈ J, localDeg G I a) = ∑ x ∈ I, localDeg G J x := by
    simpa [localDeg] using sum_neighbor_inter G J I (fun _ => 1)
  have hdeg : (∑ x ∈ I, localDeg G (residual G v) x) +
      ((∑ x ∈ I, localDeg G B x) + ∑ a ∈ J, localDeg G I a) = ∑ x ∈ I, G.degree x := by
    rw [hcross, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [← localDeg_union G (show Disjoint B J from sdiff_disjoint),
      show B ∪ J = A from sdiff_union_of_subset hJ]
    exact localDeg_residual_add G (hI hx)
  have hm := twice_card_edges_neighbor G ht v
  rw [hh, ← sum_sdiff hJ] at hm
  have hc := cut_degree_identity G (I ∪ B)
  rw [sum_union hd, innerTwice_union G hd, innerTwice_eq_zero G hi,
    innerTwice_eq_zero G hb] at hc
  have hl := costTwice_lower_bound G hbad (I ∪ B)
  unfold B A at hc hl hdeg
  rw [← Finset.mul_sum]
  omega

/-- After moving a out of the neighborhood, flip its profitable residual neighbors. -/
theorem neighbor_shift_gain_le (ht : G.CliqueFree 3) (v : V) (b k : ℕ)
    (hbad : ¬ HasCut G b) (hh : innerTwice G (residual G v) = 2 * (b + 1 + k))
    {a : V} (ha : a ∈ G.neighborFinset v) :
    (∑ x ∈ G.neighborFinset a ∩ residual G v, twoStepGain G (residual G v) x) ≤
      k + G.degree a := by
  let R := residual G v
  let I := (G.neighborFinset a ∩ R).filter fun x => G.degree x < 2 * localDeg G R x + 2
  have hs : I ⊆ G.neighborFinset a ∩ R := filter_subset _ _
  have haI := hs.trans inter_subset_left
  have hi := (indep_neighborFinset G ht a).mono (coe_subset.mpr haI)
  have h := exchange_bound G ht v b k hbad hh (hs.trans inter_subset_right) hi
    (singleton_subset_iff.mpr ha)
  rw [sum_singleton, sum_singleton, show localDeg G I a = I.card from
    congrArg Finset.card (inter_eq_right.mpr haI)] at h
  have he : (∑ x ∈ I, twoStepGain G R x) = ∑ x ∈ G.neighborFinset a ∩ R, twoStepGain G R x := by
    apply sum_subset hs
    intro x hx hxi
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun hp => hxi (mem_filter.mpr ⟨hx, hp⟩))
  have hg : (∑ x ∈ I, twoStepGain G R x) + (∑ x ∈ I, G.degree x) =
      ∑ x ∈ I, (2 * localDeg G R x + 2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (le_of_lt (mem_filter.mp hx).2)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm I.card, he] at hg
  unfold R at hg
  omega

/-- Double count the shifted gains, retaining the degree sum on the neighborhood. -/
theorem codegree_shift_flip_bound_sum (ht : G.CliqueFree 3) (v : V) (b k : ℕ)
    (hbad : ¬ HasCut G b) (hh : innerTwice G (residual G v) = 2 * (b + 1 + k)) :
    (∑ x ∈ residual G v, localDeg G (G.neighborFinset v) x * twoStepGain G (residual G v) x) ≤
      G.degree v * k + ∑ a ∈ G.neighborFinset v, G.degree a := by
  have h := sum_le_sum fun a ha => neighbor_shift_gain_le G ht v b k hbad hh (a := a) ha
  rwa [sum_neighbor_inter, sum_add_distrib, sum_const, smul_eq_mul,
    card_neighborFinset_eq_degree] at h

theorem codegree_shift_flip_bound (ht : G.CliqueFree 3) (v : V) (b k : ℕ)
    (hbad : ¬ HasCut G b) (hh : innerTwice G (residual G v) = 2 * (b + 1 + k)) :
    (∑ x ∈ residual G v, localDeg G (G.neighborFinset v) x * twoStepGain G (residual G v) x) ≤
      G.degree v * k + (G.edgeFinset.card - (b + 1 + k)) := by
  have hm := twice_card_edges_neighbor G ht v
  have h := codegree_shift_flip_bound_sum G ht v b k hbad hh
  omega

theorem neighbor_gain_bound_of_nonneg (ht : G.CliqueFree 3) (v : V) (b k : ℕ)
    (hbad : ¬ HasCut G b) (hh : innerTwice G (residual G v) = 2 * (b + 1 + k))
    (hp : ∀ x ∈ residual G v, G.degree x ≤ 2 * localDeg G (residual G v) x)
    {a : V} (ha : a ∈ G.neighborFinset v) :
    (∑ x ∈ G.neighborFinset a ∩ residual G v, gain G (residual G v) x) + G.degree a ≤
      k + 2 := by
  have hva := (G.mem_neighborFinset v a).mp ha
  have hd := disjoint_neighborFinsets G ht hva.symm
  have hc : (G.neighborFinset a ∩ residual G v).card + 1 = G.degree a := by
    have he : G.neighborFinset a ∩ residual G v = (G.neighborFinset a).erase v := by
      ext x
      rw [mem_inter, residual, mem_compl, mem_insert, mem_erase]
      exact ⟨fun h => ⟨fun e => h.2 (.inl e), h.1⟩,
        fun h => ⟨h.2, not_or.mpr ⟨h.1, disjoint_left.mp hd h.2⟩⟩⟩
    rw [he, card_erase_add_one ((G.mem_neighborFinset a v).mpr hva.symm),
      card_neighborFinset_eq_degree]
  have he : (∑ x ∈ G.neighborFinset a ∩ residual G v, twoStepGain G (residual G v) x) =
      ∑ x ∈ G.neighborFinset a ∩ residual G v, (gain G (residual G v) x + 2) := by
    refine sum_congr rfl fun x hx => ?_
    have := hp x (mem_inter.mp hx).2
    unfold twoStepGain gain
    omega
  have h := neighbor_shift_gain_le G ht v b k hbad hh ha
  rw [he, sum_add_distrib, sum_const, smul_eq_mul] at h
  omega

theorem codegree_gain_bound_of_nonneg (ht : G.CliqueFree 3) (v : V) (b k : ℕ)
    (hbad : ¬ HasCut G b) (hh : innerTwice G (residual G v) = 2 * (b + 1 + k))
    (hp : ∀ x ∈ residual G v, G.degree x ≤ 2 * localDeg G (residual G v) x) :
    (∑ x ∈ residual G v, localDeg G (G.neighborFinset v) x * gain G (residual G v) x) +
      (∑ a ∈ G.neighborFinset v, G.degree a) ≤ G.degree v * (k + 2) := by
  have h := sum_le_sum fun a ha => neighbor_gain_bound_of_nonneg G ht v b k hbad hh hp (a := a) ha
  rwa [sum_add_distrib, sum_neighbor_inter, sum_const, smul_eq_mul,
    card_neighborFinset_eq_degree] at h

/-- With I fixed, move every vertex of the root neighborhood that benefits. -/
theorem multi_twoStep_flip_bound (ht : G.CliqueFree 3) (v : V) (b k : ℕ)
    (hbad : ¬ HasCut G b) (hh : innerTwice G (residual G v) = 2 * (b + 1 + k))
    (I : Finset V) (hI : I ⊆ residual G v) (hi : G.IsIndepSet ↑I) :
    (∑ x ∈ I, 2 * localDeg G (residual G v) x) +
      (∑ a ∈ G.neighborFinset v, (2 * (G.neighborFinset a ∩ I).card - G.degree a)) ≤
      (∑ x ∈ I, G.degree x) + k := by
  let J := (G.neighborFinset v).filter fun a => G.degree a < 2 * localDeg G I a
  have hj : J ⊆ G.neighborFinset v := filter_subset _ _
  have he : (∑ a ∈ J, gain G I a) = ∑ a ∈ G.neighborFinset v, gain G I a := by
    apply sum_subset hj
    intro a ha haj
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun hp => haj (mem_filter.mpr ⟨ha, hp⟩))
  have hg : (∑ a ∈ J, gain G I a) + (∑ a ∈ J, G.degree a) = 2 * ∑ a ∈ J, localDeg G I a := by
    rw [← sum_add_distrib, Finset.mul_sum]
    exact sum_congr rfl fun a ha => Nat.sub_add_cancel (le_of_lt (mem_filter.mp ha).2)
  rw [he] at hg
  have h := exchange_bound G ht v b k hbad hh hI hi hj
  rw [← hg, ← add_assoc] at h
  exact Nat.le_of_add_le_add_right h

end Erdos23
