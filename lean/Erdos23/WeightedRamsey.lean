import Erdos23.CutBasic

/-! Small triangle-free Ramsey bounds and their weighted versions for the n = 4 case. -/

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
theorem exists_indep_two (ht : G.CliqueFree 3) (S : Finset V) (hs : 3 ≤ S.card) :
    ∃ I : Finset V, I ⊆ S ∧ I.card = 2 ∧ G.IsIndepSet ↑I := by
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hs
  have hn : ¬ G.IsClique ↑T := fun h => ht T ⟨h, hc⟩
  rw [isClique_iff, Set.Pairwise] at hn
  push Not at hn
  obtain ⟨x, hx, y, hy, hxy, hnxy⟩ := hn
  refine ⟨{x, y}, insert_subset_iff.mpr ⟨hT hx, singleton_subset_iff.mpr (hT hy)⟩,
    card_pair hxy, ?_⟩
  rw [coe_insert, coe_singleton, ← isClique_compl, isClique_pair]
  exact fun h => ⟨h, hnxy⟩

private theorem indep_of_localDeg (ht : G.CliqueFree 3) {S : Finset V} {x : V} {m : ℕ}
    (h : m ≤ localDeg G S x) :
    ∃ I : Finset V, I ⊆ S ∧ I.card = m ∧ G.IsIndepSet ↑I := by
  obtain ⟨I, hi, hc⟩ := exists_subset_card_eq h
  exact ⟨I, hi.trans inter_subset_right, hc,
    (indep_neighborFinset G ht x).mono (coe_subset.mpr (hi.trans inter_subset_left))⟩

/-- An independent set outside the closed neighborhood can be extended by x. -/
private theorem extend_nonneighbors {S I : Finset V} {x : V} (hx : x ∈ S)
    (hi : I ⊆ (S \ (G.neighborFinset x ∩ S)).erase x) (hind : G.IsIndepSet ↑I) :
    insert x I ⊆ S ∧ x ∉ I ∧ G.IsIndepSet ↑(insert x I : Finset V) := by
  refine ⟨insert_subset_iff.mpr ⟨hx, hi.trans ((erase_subset _ _).trans sdiff_subset)⟩,
    fun h => notMem_erase _ _ (hi h), ?_⟩
  rw [coe_insert, ← isClique_compl, isClique_insert, isClique_compl]
  refine ⟨hind, fun y hy hxy => ⟨hxy, fun ha => ?_⟩⟩
  obtain ⟨hyS, hn⟩ := mem_sdiff.mp (mem_erase.mp (hi hy)).2
  exact hn (mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr ha, hyS⟩)

private theorem indep_of_small_localDeg {S : Finset V} {x : V} {m r : ℕ} (hx : x ∈ S)
    (hd : r + localDeg G S x + 1 ≤ S.card)
    (hr : ∀ T : Finset V, r ≤ T.card →
      ∃ I : Finset V, I ⊆ T ∧ I.card = m ∧ G.IsIndepSet ↑I) :
    ∃ I : Finset V, I ⊆ S ∧ I.card = m + 1 ∧ G.IsIndepSet ↑I := by
  have hx' : x ∈ S \ (G.neighborFinset x ∩ S) :=
    mem_sdiff.mpr ⟨hx, fun h => G.notMem_neighborFinset_self x (mem_inter.mp h).1⟩
  obtain ⟨I, hi, hc, hind⟩ := hr ((S \ (G.neighborFinset x ∩ S)).erase x) (by
    rw [card_erase_of_mem hx', card_sdiff_of_subset inter_subset_right]
    unfold localDeg at hd
    omega)
  obtain ⟨hs, hn, hi'⟩ := extend_nonneighbors G hx hi hind
  exact ⟨insert x I, hs, by rw [card_insert_of_notMem hn, hc], hi'⟩

theorem exists_indep_three_of_six (ht : G.CliqueFree 3) (S : Finset V) (hs : 6 ≤ S.card) :
    ∃ I : Finset V, I ⊆ S ∧ I.card = 3 ∧ G.IsIndepSet ↑I := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  by_cases hd : 3 ≤ localDeg G S x
  · exact indep_of_localDeg G ht hd
  exact indep_of_small_localDeg G hx (by omega) (exists_indep_two G ht)

/-- On nine vertices the only case left by the two neighborhood bounds would
be a 3-regular graph, contradicting parity of the degree sum. -/
theorem exists_indep_four_of_nine (ht : G.CliqueFree 3) (S : Finset V) (hs : 9 ≤ S.card) :
    ∃ I : Finset V, I ⊆ S ∧ I.card = 4 ∧ G.IsIndepSet ↑I := by
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hs
  have hex : ∃ x ∈ T, localDeg G T x ≠ 3 := by
    by_contra! h
    have he : innerTwice G T = 27 := by
      unfold innerTwice
      rw [sum_congr rfl h, sum_const, hc]
      decide
    obtain ⟨k, hk⟩ := even_innerTwice G T
    omega
  obtain ⟨x, hx, hd⟩ := hex
  suffices ∃ I : Finset V, I ⊆ T ∧ I.card = 4 ∧ G.IsIndepSet ↑I by
    obtain ⟨I, hi, hi'⟩ := this
    exact ⟨I, hi.trans hT, hi'⟩
  by_cases h : 4 ≤ localDeg G T x
  · exact indep_of_localDeg G ht h
  exact indep_of_small_localDeg G hx (by omega) (exists_indep_three_of_six G ht)

section Blowup

omit [Fintype V]

/-- Each vertex x of S is replaced by s x independent copies. -/
def weightedBlowup (S : Finset V) (s : V → ℕ) : SimpleGraph (Σ x : S, Fin (s x.1)) where
  Adj u v := G.Adj u.1.1 v.1.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

theorem weightedBlowup_cliqueFree (ht : G.CliqueFree 3) (S : Finset V) (s : V → ℕ) :
    (weightedBlowup G S s).CliqueFree 3 := by
  intro T hT
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hT
  exact ht {a.1.1, b.1.1, c.1.1} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

theorem card_weightedBlowup (S : Finset V) (s : V → ℕ) :
    Fintype.card (Σ x : S, Fin (s x.1)) = ∑ x ∈ S, s x := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_coe_sort]

/-- Forgetting the copy indices preserves independence. Keeping the indices
gives an injection into the full fibers over the projected set. -/
theorem weightedBlowup_indep_proj (S : Finset V) (s : V → ℕ)
    (J : Finset (Σ x : S, Fin (s x.1))) (hj : (weightedBlowup G S s).IsIndepSet ↑J) :
    let I := J.image (fun u => u.1.1)
    I ⊆ S ∧ G.IsIndepSet ↑I ∧ J.card ≤ ∑ x ∈ I, s x ∧ ∀ u ∈ J, u.1.1 ∈ I := by
  let p (u : Σ x : S, Fin (s x.1)) := u.1.1
  let I := J.image p
  have hp (u) (hu : u ∈ J) : p u ∈ I := mem_image_of_mem p hu
  refine ⟨?_, ?_, ?_, hp⟩
  · intro x hx
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact u.1.2
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact hj hu hv (fun e => hxy (congrArg p e))
  · let f (u : Σ x : S, Fin (s x.1)) : Σ x : V, Fin (s x) := ⟨u.1.1, u.2⟩
    calc
      J.card ≤ (I.sigma fun x => (univ : Finset (Fin (s x)))).card := by
        refine card_le_card_of_injOn f (fun u hu => mem_sigma.mpr ⟨hp u hu, mem_univ _⟩) ?_
        rintro ⟨⟨x, hx⟩, i⟩ _ ⟨⟨y, hy⟩, j⟩ _ h
        cases h
        rfl
      _ = ∑ x ∈ I, s x := by simp [card_sigma]

private theorem weighted_ramsey_of_indep (S : Finset V) (s : V → ℕ) {k b : ℕ}
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, s x ≤ k)
    (hr : ∀ T : Finset (Σ x : S, Fin (s x.1)), b + 1 ≤ T.card →
      ∃ J : Finset _, J ⊆ T ∧ J.card = k + 1 ∧ (weightedBlowup G S s).IsIndepSet ↑J) :
    ∑ x ∈ S, s x ≤ b := by
  by_contra! h
  obtain ⟨J, _, hc, hj⟩ := hr univ (by rw [card_univ, card_weightedBlowup]; exact h)
  obtain ⟨hi, hind, hcard, _⟩ := weightedBlowup_indep_proj G S s J hj
  have := hcard.trans (hw _ hi hind)
  omega

theorem weighted_ramsey_zero (S : Finset V) (s : V → ℕ)
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, s x ≤ 0) :
    ∑ x ∈ S, s x = 0 := by
  refine sum_eq_zero fun x hx => ?_
  simpa using hw {x} (singleton_subset_iff.mpr hx) (by simp [IsIndepSet])

theorem weighted_ramsey_one (ht : G.CliqueFree 3) (S : Finset V) (s : V → ℕ)
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, s x ≤ 1) :
    ∑ x ∈ S, s x ≤ 2 :=
  weighted_ramsey_of_indep G S s hw (exists_indep_two _ (weightedBlowup_cliqueFree G ht S s))

theorem weighted_ramsey_two (ht : G.CliqueFree 3) (S : Finset V) (s : V → ℕ)
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, s x ≤ 2) :
    ∑ x ∈ S, s x ≤ 5 :=
  weighted_ramsey_of_indep G S s hw
    (exists_indep_three_of_six _ (weightedBlowup_cliqueFree G ht S s))

theorem weighted_ramsey_three (ht : G.CliqueFree 3) (S : Finset V) (s : V → ℕ)
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, s x ≤ 3) :
    ∑ x ∈ S, s x ≤ 8 :=
  weighted_ramsey_of_indep G S s hw
    (exists_indep_four_of_nine _ (weightedBlowup_cliqueFree G ht S s))

/-- The bounds Cₖ of (27), used only for k ≤ 3. -/
abbrev weightedRamseyBound (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 2 else if k = 2 then 5 else 8

theorem weighted_ramsey_le (ht : G.CliqueFree 3) (S : Finset V) (s : V → ℕ) {k : ℕ}
    (hk : k ≤ 3) (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, s x ≤ k) :
    ∑ x ∈ S, s x ≤ weightedRamseyBound k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · exact (weighted_ramsey_zero G S s hw).le
  · exact weighted_ramsey_one G ht S s hw
  · exact weighted_ramsey_two G ht S s hw
  · exact weighted_ramsey_three G ht S s hw

/-- The heavy vertices in (29) form a clique. -/
theorem card_double_weight_gt_le_two (ht : G.CliqueFree 3) (S : Finset V) (w : V → ℕ) {k : ℕ}
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, w x ≤ k) :
    (S.filter fun x => k < 2 * w x).card ≤ 2 := by
  let T := S.filter fun x => k < 2 * w x
  have hc : G.IsClique ↑T := by
    intro x hx y hy hxy
    obtain ⟨hxS, hxw⟩ := mem_filter.mp hx
    obtain ⟨hyS, hyw⟩ := mem_filter.mp hy
    by_contra hn
    have hi : G.IsIndepSet ↑({x, y} : Finset V) := by
      rw [coe_insert, coe_singleton, ← isClique_compl, isClique_pair]
      exact fun h => ⟨h, hn⟩
    have h := hw {x, y} (insert_subset_iff.mpr ⟨hxS, singleton_subset_iff.mpr hyS⟩) hi
    rw [sum_pair hxy] at h
    omega
  by_contra! h
  exact ht.mono (show 3 ≤ T.card from h) T ⟨hc, rfl⟩

end Blowup

/-- The neighborhood is independent, and independent sets of nonneighbors
can spend at most k - w x since they extend by x. -/
theorem weighted_nonneighbor_sum_le (ht : G.CliqueFree 3) (S : Finset V) (w : V → ℕ) {k : ℕ}
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, w x ≤ k) {x : V} (hx : x ∈ S)
    (hk : k - w x ≤ 3) :
    let N := G.neighborFinset x ∩ S
    let M := (S \ N).erase x
    (∑ y ∈ N, w y) ≤ k ∧ (∑ y ∈ M, w y) ≤ weightedRamseyBound (k - w x) := by
  refine ⟨hw _ inter_subset_right ((indep_neighborFinset G ht x).mono
    (coe_subset.mpr inter_subset_left)), weighted_ramsey_le G ht _ w hk ?_⟩
  intro I hi hind
  obtain ⟨hs, hn, hi'⟩ := extend_nonneighbors G hx hi hind
  have h := hw _ hs hi'
  rw [sum_insert hn] at h
  omega

/-- Equation (28), after summing over x, its neighbors and its nonneighbors. -/
theorem weighted_sum_le_of_vertex (ht : G.CliqueFree 3) (S : Finset V) (w : V → ℕ) {k : ℕ}
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, w x ≤ k) {x : V} (hx : x ∈ S)
    (hk : k - w x ≤ 3) :
    ∑ y ∈ S, w y ≤ w x + k + weightedRamseyBound (k - w x) := by
  obtain ⟨hn, hm⟩ := weighted_nonneighbor_sum_le G ht S w hw hx hk
  have hx' : x ∈ S \ (G.neighborFinset x ∩ S) :=
    mem_sdiff.mpr ⟨hx, fun h => G.notMem_neighborFinset_self x (mem_inter.mp h).1⟩
  rw [← sum_sdiff (inter_subset_right (s₁ := G.neighborFinset x) (s₂ := S)),
    ← add_sum_erase _ w hx']
  omega

omit [Fintype V] in
private theorem weight_le_of_indep_bound {S : Finset V} {w : V → ℕ} {k : ℕ}
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, w x ≤ k) {x : V} (hx : x ∈ S) :
    w x ≤ k := by
  simpa using hw {x} (singleton_subset_iff.mpr hx) (by simp [IsIndepSet])

/-! The local bound (28) deletes all copies of x at once, so the following
multiplicity arguments do not require choosing individual copy indices. -/

theorem weighted_k4_impossible (ht : G.CliqueFree 3) (S : Finset V) (w : V → ℕ)
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, w x ≤ 4)
    (hs : 12 ≤ ∑ x ∈ S, w x) (hex : ∃ x ∈ S, 2 ≤ w x) : False := by
  obtain ⟨x, hx, h2⟩ := hex
  have h4 := weight_le_of_indep_bound G hw hx
  have h := weighted_sum_le_of_vertex G ht S w hw hx (by omega)
  unfold weightedRamseyBound at h
  split_ifs at h <;> omega

theorem weighted_k5_halfweight_le_one (ht : G.CliqueFree 3) (S : Finset V) (s : V → ℕ)
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, s x ≤ 2)
    (hs : ∑ x ∈ S, s x = 5) : ∀ x ∈ S, s x ≤ 1 := by
  intro x hx
  have h2 := weight_le_of_indep_bound G hw hx
  have h := weighted_sum_le_of_vertex G ht S s hw hx (by omega)
  unfold weightedRamseyBound at h
  split_ifs at h <;> omega

theorem halfweight_multiplicity_le_two (ht : G.CliqueFree 3) (S : Finset V) (s : V → ℕ)
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, s x ≤ 3)
    (hs : 7 ≤ ∑ x ∈ S, s x) : ∀ x ∈ S, s x ≤ 2 := by
  intro x hx
  have h3 := weight_le_of_indep_bound G hw hx
  have h := weighted_sum_le_of_vertex G ht S s hw hx (by omega)
  unfold weightedRamseyBound at h
  split_ifs at h <;> omega

theorem halfweight_multiplicity_le_one (ht : G.CliqueFree 3) (S : Finset V) (s : V → ℕ)
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, s x ≤ 3)
    (hs : 8 ≤ ∑ x ∈ S, s x) : ∀ x ∈ S, s x ≤ 1 := by
  intro x hx
  have h3 := weight_le_of_indep_bound G hw hx
  have h := weighted_sum_le_of_vertex G ht S s hw hx (by omega)
  unfold weightedRamseyBound at h
  split_ifs at h <;> omega

section Augmentation

omit [Fintype V]

/-- When y has no copies yet, adding its first copy increases the order by one. -/
theorem card_weightedBlowup_add (S : Finset V) (s : V → ℕ) {y : V} (hy : y ∈ S)
    (hz : s y = 0) :
    Fintype.card (Σ x : S, Fin (if x.1 = y then 1 else s x.1)) = (∑ x ∈ S, s x) + 1 := by
  rw [card_weightedBlowup S (fun x => if x = y then 1 else s x)]
  have he (x : V) : (if x = y then 1 else s x) = s x + if x = y then 1 else 0 := by
    by_cases h : x = y <;> simp [h, hz]
  simp_rw [he]
  simp [sum_add_distrib, hy]

/-- One unit of slack at y allows one extra copy: every independent set
containing y had halfweight at most two before the augmentation. -/
private theorem augment_halfweight (S : Finset V) (w s : V → ℕ)
    (hle : ∀ x ∈ S, 2 * s x ≤ w x)
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, w x ≤ 6)
    {y : V} (hy : y ∈ S) (hlt : 2 * s y < w y) :
    ∃ t : V → ℕ, (∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, t x ≤ 3) ∧
      (∑ x ∈ S, t x) = (∑ x ∈ S, s x) + 1 ∧ t y = s y + 1 := by
  refine ⟨fun x => s x + if x = y then 1 else 0, ?_, by simp [sum_add_distrib, hy], by simp⟩
  intro I hi hind
  have h : ∑ x ∈ I, (2 * s x + if x = y then 1 else 0) ≤ 6 := by
    refine le_trans (sum_le_sum ?_) (hw I hi hind)
    intro x hx
    by_cases hxy : x = y
    · subst x
      simpa using hlt
    · simpa [hxy] using hle x (hi hx)
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq'] at h
  rw [sum_add_distrib, sum_ite_eq']
  split_ifs at h ⊢ <;> omega

end Augmentation

theorem positive_halfweight_even (ht : G.CliqueFree 3) (S : Finset V) (w s : V → ℕ)
    (hle : ∀ x ∈ S, 2 * s x ≤ w x)
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, w x ≤ 6)
    (hs : 7 ≤ ∑ x ∈ S, s x) : ∀ x ∈ S, 0 < s x → w x = 2 * s x := by
  intro x hx hp
  refine le_antisymm (le_of_not_gt fun h => ?_) (hle x hx)
  obtain ⟨t, htind, hsum, he⟩ := augment_halfweight G S w s hle hw hx h
  have := halfweight_multiplicity_le_one G ht S t htind (by omega) x hx
  omega

omit [Fintype V] in
theorem even_weight_of_eight (ht : G.CliqueFree 3) (S : Finset V) (w s : V → ℕ)
    (hle : ∀ x ∈ S, 2 * s x ≤ w x)
    (hw : ∀ I ⊆ S, G.IsIndepSet ↑I → ∑ x ∈ I, w x ≤ 6)
    (hs : ∑ x ∈ S, s x = 8) : ∀ x ∈ S, w x = 2 * s x := by
  intro x hx
  refine le_antisymm (le_of_not_gt fun h => ?_) (hle x hx)
  obtain ⟨t, htind, hsum, _⟩ := augment_halfweight G S w s hle hw hx h
  have := weighted_ramsey_three G ht S t htind
  omega

end Erdos23
