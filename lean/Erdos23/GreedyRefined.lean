import Erdos23.GreedyCut

/-! Greedy extensions with refined charges and cuts anchored at an edge. -/

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Mantel's bound on the residual gives a cut whenever its size is at most 2n. -/
theorem hasCut_of_small_residual (ht : G.CliqueFree 3) (v : V) {n : ℕ}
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

/-- The same greedy extension satisfies both estimates. The initial class A₀
stays on the first side. Each edge within T is charged only at its later endpoint. -/
theorem extend_partial_charged (A₀ A B : Finset V) (hsub : A₀ ⊆ A) (hd : Disjoint A B) :
    ∃ S : Finset V, A ⊆ S ∧ B ⊆ Sᶜ ∧
      costTwice G S ≤ innerTwice G A + innerTwice G B +
        2 * (∑ x ∈ (A ∪ B)ᶜ, min (G.degree x / 2) (G.degree x - localDeg G A₀ x)) ∧
      2 * costTwice G S + innerTwice G (A ∪ B)ᶜ ≤
        2 * (innerTwice G A + innerTwice G B + ∑ x ∈ (A ∪ B)ᶜ, G.degree x) := by
  generalize hT : (A ∪ B)ᶜ = T
  induction T using Finset.induction_on generalizing A B with
  | empty =>
    have he : Aᶜ = B := by
      ext x
      rw [mem_compl]
      refine ⟨fun hx => Classical.byContradiction fun hn => ?_, fun hx ha => disjoint_left.mp hd ha hx⟩
      have hm : x ∈ (A ∪ B)ᶜ := by simp [hx, hn]
      simp [hT] at hm
    exact ⟨A, Subset.refl _, he.symm.subset, by simp [costTwice, he, innerTwice]⟩
  | @insert x T hx ih =>
    have hx' : x ∈ (A ∪ B)ᶜ := by rw [hT]; exact mem_insert_self _ _
    obtain ⟨ha, hb⟩ := not_or.mp (mt mem_union.mpr (mem_compl.mp hx'))
    have ht : (insert x (A ∪ B))ᶜ = T := by rw [compl_insert, hT, erase_insert hx]
    have hdeg := localDeg_add_compl G (insert x (A ∪ B)) x
    have hself : localDeg G (insert x (A ∪ B)) x = localDeg G (A ∪ B) x := by
      apply congrArg Finset.card
      ext y
      by_cases hy : y = x
      · simp [hy, G.notMem_neighborFinset_self]
      · simp
    rw [hself, ht, localDeg_union G hd] at hdeg
    have hmono : localDeg G A₀ x ≤ localDeg G A x :=
      card_le_card (inter_subset_inter (Subset.refl _) hsub)
    rw [innerTwice_insert G hx, sum_insert hx, sum_insert hx]
    by_cases h : localDeg G A x ≤ localDeg G B x
    · obtain ⟨S, hA, hB, hs, he⟩ := ih (insert x A) B (hsub.trans (subset_insert _ _))
        (disjoint_insert_left.mpr ⟨hb, hd⟩) (by rw [insert_union, ht])
      rw [innerTwice_insert G ha] at hs he
      exact ⟨S, (subset_insert _ _).trans hA, hB, by omega, by omega⟩
    · obtain ⟨S, hA, hB, hs, he⟩ := ih A (insert x B) hsub
        (disjoint_insert_right.mpr ⟨ha, hd⟩) (by rw [union_insert, ht])
      rw [innerTwice_insert G hb] at hs he
      exact ⟨S, hA, (subset_insert _ _).trans hB, by omega, by omega⟩

theorem greedy_half_edges (A B : Finset V) (hd : Disjoint A B)
    (hA : G.IsIndepSet ↑A) (hB : G.IsIndepSet ↑B) :
    ∃ S : Finset V, 2 * costTwice G S + innerTwice G (A ∪ B)ᶜ ≤
      2 * ∑ x ∈ (A ∪ B)ᶜ, G.degree x := by
  obtain ⟨S, _, _, _, he⟩ := extend_partial_charged G A A B (Subset.refl _) hd
  exact ⟨S, by simpa [innerTwice_eq_zero G hA, innerTwice_eq_zero G hB] using he⟩

theorem greedy_half_edges_bound {b : ℕ} (hbad : ¬ HasCut G b)
    {A B : Finset V} (hd : Disjoint A B) (hA : G.IsIndepSet ↑A) (hB : G.IsIndepSet ↑B) :
    4 * (b + 1) + innerTwice G (A ∪ B)ᶜ ≤ 2 * ∑ x ∈ (A ∪ B)ᶜ, G.degree x := by
  obtain ⟨S, hs⟩ := greedy_half_edges G A B hd hA hB
  have := costTwice_lower_bound G hbad S
  omega

theorem greedy_extension_min (A B : Finset V) (hd : Disjoint A B)
    (hA : G.IsIndepSet ↑A) (hB : G.IsIndepSet ↑B) :
    HasCut G (∑ x ∈ (A ∪ B)ᶜ, min (G.degree x / 2) (G.degree x - localDeg G A x)) := by
  obtain ⟨S, _, _, hs, _⟩ := extend_partial_charged G A A B (Subset.refl _) hd
  exact ⟨S, by simpa [innerTwice_eq_zero G hA, innerTwice_eq_zero G hB] using hs⟩

/-- An uncolored vertex outside the neighborhood is either residual or the
root itself, whose charge is zero. -/
theorem greedy_residual_min_bound (ht : G.CliqueFree 3) (v : V) {B : Finset V}
    (hd : Disjoint (G.neighborFinset v) B) (hB : G.IsIndepSet ↑B) :
    HasCut G (∑ x ∈ (G.neighborFinset v ∪ B)ᶜ,
      min (G.degree x / 2) (localDeg G (residual G v) x)) := by
  obtain ⟨S, hs⟩ := greedy_extension_min G _ B hd (indep_neighborFinset G ht v) hB
  refine ⟨S, hs.trans (Nat.mul_le_mul_left _ (sum_le_sum fun x hx => ?_))⟩
  by_cases h : x = v
  · subst x
    simp [localDeg, card_neighborFinset_eq_degree]
  have hxr : x ∈ residual G v := mem_compl.mpr fun hm =>
    mem_compl.mp hx (mem_union_left _ ((mem_insert.mp hm).resolve_left h))
  have := localDeg_residual_add G hxr
  omega

/-- A uniform half-degree bound (e.g. three on vertices of degree at most seven)
can be combined with both pointwise bounds. -/
theorem greedy_residual_min_bound_of_bad (ht : G.CliqueFree 3) (v : V)
    {b c : ℕ} (hbad : ¬ HasCut G b) {B : Finset V}
    (hd : Disjoint (G.neighborFinset v) B) (hB : G.IsIndepSet ↑B)
    (hc : ∀ x ∈ (G.neighborFinset v ∪ B)ᶜ, G.degree x / 2 ≤ c) :
    b + 1 ≤ ∑ x ∈ (G.neighborFinset v ∪ B)ᶜ,
      min c (min (localDeg G (residual G v) x) (G.degree x / 2)) := by
  obtain ⟨S, hs⟩ := greedy_residual_min_bound G ht v hd hB
  have hl := (costTwice_lower_bound G hbad S).trans hs
  refine (Nat.le_of_mul_le_mul_left hl (by decide)).trans (sum_le_sum fun x hx => ?_)
  have := hc x hx
  omega

/-- Color an independent batch H first. Its vertices can choose their cheaper
side independently, using just the initial local degrees. -/
theorem greedy_extension_min_indep_first (A B : Finset V) (hd : Disjoint A B)
    (hA : G.IsIndepSet ↑A) (hB : G.IsIndepSet ↑B)
    (H : Finset V) (hH : H ⊆ (A ∪ B)ᶜ) (hi : G.IsIndepSet ↑H) :
    HasCut G ((∑ x ∈ H, min (localDeg G A x) (localDeg G B x)) +
      ∑ x ∈ (A ∪ B)ᶜ \ H, min (G.degree x / 2) (G.degree x - localDeg G A x)) := by
  let L := H.filter fun x => localDeg G A x ≤ localDeg G B x
  let M := H \ L
  have hl : L ⊆ H := filter_subset _ _
  have hm : M ⊆ H := sdiff_subset
  have hda : Disjoint H A := disjoint_left.mpr fun _ hx ha =>
    mem_compl.mp (hH hx) (mem_union_left _ ha)
  have hdb : Disjoint H B := disjoint_left.mpr fun _ hx hb =>
    mem_compl.mp (hH hx) (mem_union_right _ hb)
  have hdisj : Disjoint (L ∪ A) (M ∪ B) := by
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨disjoint_sdiff, hdb.mono_left hl⟩,
        disjoint_union_right.mpr ⟨(hda.mono_left hm).symm, hd⟩⟩
  have ht : (L ∪ A ∪ (M ∪ B))ᶜ = (A ∪ B)ᶜ \ H := by
    rw [union_union_union_comm, union_comm L, show M ∪ L = H from sdiff_union_of_subset hl]
    ext x
    simp only [mem_compl, mem_union, mem_sdiff]
    tauto
  have he : (∑ x ∈ H, min (localDeg G A x) (localDeg G B x)) =
      (∑ x ∈ M, localDeg G B x) + ∑ x ∈ L, localDeg G A x := by
    rw [← sum_sdiff hl]
    refine congrArg₂ (· + ·) (sum_congr rfl fun x hx => ?_) (sum_congr rfl fun x hx => ?_)
    · apply min_eq_right
      exact le_of_not_ge fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)
    · exact min_eq_left (mem_filter.mp hx).2
  obtain ⟨S, _, _, hs, _⟩ := extend_partial_charged G A (L ∪ A) (M ∪ B) subset_union_right hdisj
  rw [ht, innerTwice_union G (hda.mono_left hl), innerTwice_union G (hdb.mono_left hm),
    innerTwice_eq_zero G (hi.mono (coe_subset.mpr hl)),
    innerTwice_eq_zero G (hi.mono (coe_subset.mpr hm)),
    innerTwice_eq_zero G hA, innerTwice_eq_zero G hB] at hs
  rw [he]
  exact ⟨S, by omega⟩

theorem greedy_extension_min_first (A B : Finset V) (hd : Disjoint A B)
    (hA : G.IsIndepSet ↑A) (hB : G.IsIndepSet ↑B) {u w : V}
    (hu : u ∈ (A ∪ B)ᶜ) (hw : w ∈ (A ∪ B)ᶜ) (huw : G.Adj u w) :
    HasCut G (min ((G.degree u - 1) / 2) (G.degree u - localDeg G A u) +
      ∑ x ∈ ((A ∪ B)ᶜ).erase u, min (G.degree x / 2) (G.degree x - localDeg G A x)) := by
  have hp : 0 < localDeg G (A ∪ B)ᶜ u :=
    card_pos.mpr ⟨w, mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr huw, hw⟩⟩
  have hdeg := localDeg_add_compl G (A ∪ B) u
  rw [localDeg_union G hd] at hdeg
  have h := greedy_extension_min_indep_first G A B hd hA hB {u} (singleton_subset_iff.mpr hu)
    (by simp [IsIndepSet])
  rw [sum_singleton, sdiff_singleton_eq_erase] at h
  obtain ⟨S, hs⟩ := h
  exact ⟨S, by omega⟩

theorem greedy_extension_first (A B : Finset V) (hd : Disjoint A B)
    (hA : G.IsIndepSet ↑A) (hB : G.IsIndepSet ↑B) {u w : V}
    (hu : u ∈ (A ∪ B)ᶜ) (hw : w ∈ (A ∪ B)ᶜ) (huw : G.Adj u w) :
    HasCut G ((G.degree u - 1) / 2 + ∑ x ∈ ((A ∪ B)ᶜ).erase u, G.degree x / 2) := by
  obtain ⟨S, hs⟩ := greedy_extension_min_first G A B hd hA hB hu hw huw
  exact ⟨S, hs.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (min_le_left _ _)
    (sum_le_sum fun _ _ => min_le_left _ _)))⟩

theorem greedy_remaining_bound_first {b : ℕ} (hbad : ¬ HasCut G b)
    {A B : Finset V} (hd : Disjoint A B) (hA : G.IsIndepSet ↑A) (hB : G.IsIndepSet ↑B)
    {u w : V} (hu : u ∈ (A ∪ B)ᶜ) (hw : w ∈ (A ∪ B)ᶜ) (huw : G.Adj u w) :
    b + 1 ≤ (G.degree u - 1) / 2 + ∑ x ∈ ((A ∪ B)ᶜ).erase u, G.degree x / 2 := by
  obtain ⟨S, hs⟩ := greedy_extension_first G A B hd hA hB hu hw huw
  have := costTwice_lower_bound G hbad S
  omega

/-- Moving S to A makes edges to A internal and edges to B and the rest of T
crossing. Edges inside S stay internal. -/
private theorem move_to_side {A B S : Finset V} (hd : Disjoint A B) (hS : S ⊆ (A ∪ B)ᶜ) :
    costTwice G (S ∪ A) + 2 * (∑ x ∈ S, localDeg G B x) +
        2 * (∑ x ∈ S, localDeg G ((A ∪ B)ᶜ \ S) x) =
      costTwice G A + 2 * ∑ x ∈ S, localDeg G A x := by
  let U := (A ∪ B)ᶜ \ S
  have hsa : Disjoint S A := disjoint_left.mpr fun _ hx ha =>
    mem_compl.mp (hS hx) (mem_union_left _ ha)
  have hsb : Disjoint S B := disjoint_left.mpr fun _ hx hb =>
    mem_compl.mp (hS hx) (mem_union_right _ hb)
  have hbu : Disjoint B U := disjoint_left.mpr fun _ hb hx =>
    mem_compl.mp (mem_sdiff.mp hx).1 (mem_union_right _ hb)
  have he : (S ∪ A)ᶜ = B ∪ U := by
    ext x
    have hab : x ∈ A → x ∉ B := fun hx => disjoint_left.mp hd hx
    have hsb' : x ∈ S → x ∉ B := fun hx => disjoint_left.mp hsb hx
    simp only [U, mem_compl, mem_union, mem_sdiff]
    tauto
  have hu : S ∪ (S ∪ A)ᶜ = Aᶜ := by
    ext x
    have h : x ∈ S → x ∉ A := fun hx => disjoint_left.mp hsa hx
    simp only [mem_union, mem_compl]
    tauto
  have hs : Disjoint S (S ∪ A)ᶜ := disjoint_compl_right.mono_left subset_union_left
  have hc := innerTwice_union G hs
  rw [hu, he] at hc
  simp_rw [localDeg_union G hbu, sum_add_distrib] at hc
  rw [costTwice, costTwice, innerTwice_union G hsa, he]
  unfold U at *
  omega

/-- Apply the lower bound to both orientations of an arbitrary cut of the
uncolored vertices. The charges to the two neighborhoods cancel. -/
theorem edge_maxCut_bound (ht : G.CliqueFree 3) {b : ℕ} (hbad : ¬ HasCut G b)
    {u v : V} (huv : G.Adj u v) {ku kv : ℕ}
    (hu : innerTwice G (residual G u) = 2 * (b + 1 + ku))
    (hv : innerTwice G (residual G v) = 2 * (b + 1 + kv))
    (S : Finset V) (hS : S ⊆ (G.neighborFinset u ∪ G.neighborFinset v)ᶜ) :
    2 * (∑ x ∈ S, localDeg G ((G.neighborFinset u ∪ G.neighborFinset v)ᶜ \ S) x) ≤
      ku + kv := by
  have hd := disjoint_neighborFinsets G ht huv
  have h₁ := move_to_side G hd hS
  have h₂ := move_to_side G hd.symm (S := S) (by rw [union_comm]; exact hS)
  rw [costTwice_neighborFinset G ht, hu] at h₁
  rw [union_comm (G.neighborFinset v), costTwice_neighborFinset G ht, hv] at h₂
  have hl := costTwice_lower_bound G hbad (S ∪ G.neighborFinset u)
  have hr := costTwice_lower_bound G hbad (S ∪ G.neighborFinset v)
  omega

end Erdos23
