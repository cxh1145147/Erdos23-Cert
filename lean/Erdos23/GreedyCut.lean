module

public import Erdos23.CutBasic

/-! Greedy extension of a partial coloring and degree bounds for a counterexample. -/

@[expose] public section

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Charge each monochromatic edge when its second endpoint receives a color. -/
private theorem extend_partial (T A B : Finset V) (hd : Disjoint A B) (hT : (A ∪ B)ᶜ = T) :
    ∃ S : Finset V, costTwice G S ≤ innerTwice G A + innerTwice G B +
      2 * ∑ x ∈ T, G.degree x / 2 := by
  induction T using Finset.induction_on generalizing A B with
  | empty =>
    have he : Aᶜ = B := by
      ext x
      rw [mem_compl]
      constructor
      · intro hx
        by_contra h
        have hm : x ∈ (A ∪ B)ᶜ := by simp [hx, h]
        simp [hT] at hm
      · exact fun hx ha => disjoint_left.mp hd ha hx
    exact ⟨A, by simp [costTwice, he]⟩
  | @insert x T hx ih =>
    have hx' : x ∈ (A ∪ B)ᶜ := by rw [hT]; exact mem_insert_self _ _
    obtain ⟨ha, hb⟩ := not_or.mp (mt mem_union.mpr (mem_compl.mp hx'))
    have ht : (insert x (A ∪ B))ᶜ = T := by rw [compl_insert, hT, erase_insert hx]
    have hdeg : localDeg G A x + localDeg G B x ≤ G.degree x := by
      rw [← localDeg_union G hd]
      exact localDeg_le_degree G _ _
    rw [sum_insert hx]
    by_cases h : localDeg G A x ≤ G.degree x / 2
    · obtain ⟨S, hs⟩ := ih (insert x A) B (disjoint_insert_left.mpr ⟨hb, hd⟩)
        (by rw [insert_union, ht])
      rw [innerTwice_insert G ha] at hs
      exact ⟨S, by omega⟩
    · obtain ⟨S, hs⟩ := ih A (insert x B) (disjoint_insert_right.mpr ⟨ha, hd⟩)
        (by rw [union_insert, ht])
      rw [innerTwice_insert G hb] at hs
      exact ⟨S, by omega⟩

theorem greedy_extension (A B : Finset V) (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    HasCut G (∑ x ∈ (A ∪ B)ᶜ, G.degree x / 2) := by
  obtain ⟨S, hs⟩ := extend_partial G _ A B hdisj rfl
  exact ⟨S, by simpa [innerTwice_eq_zero G hA, innerTwice_eq_zero G hB] using hs⟩

/-- A uniform bound on the charge of each uncolored vertex gives a size constraint. -/
theorem greedy_remaining_bound {b c : ℕ} (hbad : ¬ HasCut G b)
    {A B : Finset V} (hd : Disjoint A B) (hA : G.IsIndepSet ↑A) (hB : G.IsIndepSet ↑B)
    (hc : ∀ x ∈ (A ∪ B)ᶜ, G.degree x / 2 ≤ c) :
    b + 1 ≤ (Fintype.card V - (A.card + B.card)) * c := by
  have h := greedy_extension G A B hd hA hB
  have hl : b < ∑ x ∈ (A ∪ B)ᶜ, G.degree x / 2 := by
    obtain ⟨S, hs⟩ := h
    have := costTwice_lower_bound G hbad S
    omega
  have hu := sum_le_card_nsmul (A ∪ B)ᶜ (fun x => G.degree x / 2) c hc
  rw [smul_eq_mul, card_compl, card_union_of_disjoint hd] at hu
  exact le_trans hl hu

theorem edge_degree_sum_le_eleven (hn : Fintype.card V = 15) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 9) (hD : ∀ x, G.degree x ≤ 7) {u v : V} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ 11 := by
  have h := greedy_remaining_bound G (c := 3) hbad (disjoint_neighborFinsets G ht huv)
    (indep_neighborFinset G ht u) (indep_neighborFinset G ht v)
    (fun x _ => by have := hD x; omega)
  rw [hn, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at h
  omega

theorem high_degree_independent (hn : Fintype.card V = 15) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 9) (hD : ∀ x, G.degree x ≤ 7) :
    G.IsIndepSet ↑(univ.filter fun x => 6 ≤ G.degree x) := by
  intro u hu v hv _ huv
  have h := edge_degree_sum_le_eleven G hn ht hbad hD huv
  have h₁ := (mem_filter.mp hu).2
  have h₂ := (mem_filter.mp hv).2
  omega

/-- Small Mantel bound. A maximum-degree vertex in R gives an independent
neighborhood A. The degree sum on either part is at most |A| · |R ∖ A|. -/
theorem innerTwice_le_eighteen (ht : G.CliqueFree 3) (R : Finset V) (hr : R.card ≤ 6) :
    innerTwice G R ≤ 18 := by
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp [innerTwice]
  obtain ⟨v, _, hmax⟩ := R.exists_max_image (localDeg G R) hR
  let A := G.neighborFinset v ∩ R
  have ha : A ⊆ R := inter_subset_right
  have hi : G.IsIndepSet ↑A :=
    (indep_neighborFinset G ht v).mono (coe_subset.mpr inter_subset_left)
  have h₁ := sum_le_card_nsmul (R \ A) (localDeg G R) A.card
    (fun x hx => hmax x (mem_sdiff.mp hx).1)
  have h₂ : (∑ x ∈ A, localDeg G R x) ≤ A.card • (R \ A).card := by
    apply sum_le_card_nsmul
    intro x hx
    apply card_le_card
    intro y hy
    obtain ⟨hy, hyR⟩ := mem_inter.mp hy
    have hxy := (G.mem_neighborFinset x y).mp hy
    exact mem_sdiff.mpr ⟨hyR, fun hyA => hi hx hyA hxy.ne hxy⟩
  rw [smul_eq_mul, mul_comm] at h₁
  rw [smul_eq_mul] at h₂
  have hprod : A.card * (R \ A).card ≤ 9 := by
    have h6 := (card_le_card ha).trans hr
    rw [card_sdiff_of_subset ha]
    refine (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hr A.card)).trans ?_
    have h : ∀ d : Fin 7, d.val * (6 - d.val) ≤ 9 := by decide
    exact h ⟨A.card, by omega⟩
  rw [innerTwice, ← sum_sdiff ha]
  exact Nat.add_le_add (h₁.trans hprod) (h₂.trans hprod)

theorem degree_le_seven (hn : Fintype.card V = 15) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 9) (v : V) : G.degree v ≤ 7 := by
  by_contra h
  apply hbad
  refine ⟨G.neighborFinset v, ?_⟩
  rw [costTwice_neighborFinset G ht]
  apply innerTwice_le_eighteen G ht
  rw [card_residual, hn]
  omega

end Erdos23
