module

public import Erdos23.CaseN3

/-! The zero-, five- and ten-vertex cases of Erdős #23. -/

@[expose] public section

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Starting with two empty color classes costs nothing if every degree is at most one. -/
private theorem exists_degree_ge_two {b : ℕ} (hbad : ¬ HasCut G b) :
    ∃ v, 2 ≤ G.degree v := by
  by_contra! h
  have hi : G.IsIndepSet ↑(∅ : Finset V) := by simp [IsIndepSet]
  have hg := greedy_remaining_bound G (c := 0) hbad (A := ∅) (B := ∅) (by simp)
    hi hi (fun x _ => by have := h x; omega)
  omega

theorem erdos_23_n0 : Erdos23At 0 := by
  apply erdos23At_of_hasCut
  intro F _
  by_contra hbad
  obtain ⟨v, _⟩ := exists_degree_ge_two F hbad
  exact Fin.elim0 v

/-- Mantel's bound on the residual gives a cut whenever its size is at most 2n. -/
private theorem hasCut_of_small_residual (ht : G.CliqueFree 3) (v : V) {n : ℕ}
    (hr : (residual G v).card ≤ 2 * n) : HasCut G (n ^ 2) := by
  refine ⟨G.neighborFinset v, ?_⟩
  rw [costTwice_neighborFinset G ht]
  generalize residual G v = R at hr ⊢
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp [innerTwice]
  obtain ⟨u, _, hmax⟩ := R.exists_max_image (localDeg G R) hR
  let A := G.neighborFinset u ∩ R
  have ha : A ⊆ R := inter_subset_right
  have hi : G.IsIndepSet ↑A :=
    (indep_neighborFinset G ht u).mono (coe_subset.mpr inter_subset_left)
  have h₁ := sum_le_card_nsmul (R \ A) (localDeg G R) A.card
    (fun x hx => hmax x (mem_sdiff.mp hx).1)
  have h₂ : (∑ x ∈ A, localDeg G R x) ≤ A.card • (R \ A).card := by
    refine sum_le_card_nsmul _ _ _ fun x hx => card_le_card ?_
    intro y hy
    obtain ⟨hy, hyR⟩ := mem_inter.mp hy
    have hxy := (G.mem_neighborFinset x y).mp hy
    exact mem_sdiff.mpr ⟨hyR, fun hyA => hi hx hyA hxy.ne hxy⟩
  have hprod : A.card * (R \ A).card ≤ n ^ 2 := by
    have hsum : A.card + (R \ A).card ≤ 2 * n := by
      rw [card_sdiff_of_subset ha, Nat.add_sub_of_le (card_le_card ha)]
      exact hr
    have h := (four_mul_le_sq_add _ _).trans (Nat.pow_le_pow_left hsum 2)
    rw [mul_assoc, mul_pow] at h
    omega
  rw [smul_eq_mul, mul_comm] at h₁
  rw [smul_eq_mul] at h₂
  rw [innerTwice, ← sum_sdiff ha, two_mul]
  exact Nat.add_le_add (h₁.trans hprod) (h₂.trans hprod)

theorem hasCut_of_card_five (hn : Fintype.card V = 5) (ht : G.CliqueFree 3) :
    HasCut G 1 := by
  by_contra hbad
  obtain ⟨v, hv⟩ := exists_degree_ge_two G hbad
  apply hbad
  apply hasCut_of_small_residual G ht v (n := 1)
  rw [card_residual, hn]
  omega

theorem erdos_23_n1 : Erdos23At 1 :=
  erdos23At_of_hasCut 1 fun F ht => hasCut_of_card_five F (Fintype.card_fin 5) ht

/-- Two adjacent degree-four vertices would leave just two vertices to color. -/
private theorem neighbor_degree_le_three (hn : Fintype.card V = 10) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 4) (v : V) (hmax : ∀ x, G.degree x ≤ G.degree v)
    (hv : G.degree v ≤ 4) (x : V) (hx : x ∈ G.neighborFinset v) : G.degree x ≤ 3 := by
  have hvx := (G.mem_neighborFinset v x).mp hx
  have hg := greedy_remaining_bound G (c := 2) hbad (disjoint_neighborFinsets G ht hvx)
    (indep_neighborFinset G ht v) (indep_neighborFinset G ht x)
    (fun y _ => by have := hmax y; omega)
  rw [hn, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hg
  have := hmax x
  omega

theorem hasCut_of_card_ten (hn : Fintype.card V = 10) (ht : G.CliqueFree 3) :
    HasCut G 4 := by
  by_contra hbad
  obtain ⟨u, hu⟩ := exists_degree_ge_two G hbad
  obtain ⟨v, _, hm⟩ := univ.exists_max_image (fun x => G.degree x) ⟨u, mem_univ _⟩
  have hmax (x : V) := hm x (mem_univ x)
  have hv : 2 ≤ G.degree v := hu.trans (hmax u)
  have hc := card_residual G v
  rw [hn] at hc
  by_cases hd : 5 ≤ G.degree v
  · exact hbad (hasCut_of_small_residual G ht v (n := 2) (by omega))
  have hD : G.degree v ≤ 4 := by omega
  have hN := sum_le_card_nsmul (G.neighborFinset v) (fun x => G.degree x) 3
    (neighbor_degree_le_three G hn ht hbad v hmax hD)
  rw [smul_eq_mul, card_neighborFinset_eq_degree] at hN
  -- The residual has at most seven vertices. Bound the sum of flip terms
  -- from above by 7k and from below using the degree sums on both sides.
  obtain ⟨k, hh⟩ := exists_residual_k G ht hbad v
  have hf : (∑ x ∈ residual G v, flipTerm (localDeg G (residual G v) x) (G.degree x))
      ≤ 7 * k := (neighborhood_flip_bound G ht v 4 k hbad hh).trans
    (Nat.mul_le_mul_right k (by omega))
  have hs := sum_le_sum (s := residual G v) fun x _ =>
    flip_le_four _ _ (localDeg_le_degree G (residual G v) x) ((hmax x).trans hD)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const,
    smul_eq_mul, ← innerTwice] at hs
  have hr := sum_degrees_residual G ht v
  have he := twice_card_edges_neighbor G ht v
  omega

theorem erdos_23_n2 : Erdos23At 2 :=
  erdos23At_of_hasCut 2 fun F ht => hasCut_of_card_ten F (Fintype.card_fin 10) ht

theorem erdos_23_le_three : ∀ n ≤ 3, Erdos23At n := by
  intro n hn
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  · exact erdos_23_n0
  · exact erdos_23_n1
  · exact erdos_23_n2
  · exact erdos_23_n3

end Erdos23
