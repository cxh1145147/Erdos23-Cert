module

public import Erdos23.GreedyCut
public import Erdos23.NeighborhoodFlip
public import Erdos23.FlipArithmetic

/-! The fifteen-vertex case of Erdős #23, by the maximum degree of a counterexample. -/

@[expose] public section

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Among five other vertices, either three are neighbors, or three are
nonneighbors. In the latter case two of the three must be nonadjacent. -/
theorem exists_indep_three (ht : G.CliqueFree 3) (S : Finset V) (hs : 6 ≤ S.card) :
    ∃ I : Finset V, I ⊆ S ∧ I.card = 3 ∧ G.IsIndepSet ↑I := by
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by omega)
  by_cases ha : 3 ≤ (S.erase v ∩ G.neighborFinset v).card
  · obtain ⟨I, hi, hc⟩ := exists_subset_card_eq ha
    exact ⟨I, hi.trans (inter_subset_left.trans (erase_subset _ _)), hc,
      (indep_neighborFinset G ht v).mono (coe_subset.mpr (hi.trans inter_subset_right))⟩
  have hb : 3 ≤ (S.erase v \ G.neighborFinset v).card := by
    have h := card_sdiff_add_card_inter (S.erase v) (G.neighborFinset v)
    rw [card_erase_of_mem hv] at h
    omega
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hb
  have hn : ¬ G.IsClique ↑T := fun h => ht T ⟨h, hc⟩
  rw [isClique_iff, Set.Pairwise] at hn
  push Not at hn
  obtain ⟨x, hx, y, hy, hxy, hnxy⟩ := hn
  have hmem (z : V) (hz : z ∈ T) : z ∈ S ∧ Gᶜ.Adj v z := by
    obtain ⟨hzv, hzN⟩ := mem_sdiff.mp (hT hz)
    obtain ⟨hne, hzS⟩ := mem_erase.mp hzv
    exact ⟨hzS, hne.symm, fun h => hzN ((G.mem_neighborFinset v z).mpr h)⟩
  obtain ⟨hxS, hvx⟩ := hmem x hx
  obtain ⟨hyS, hvy⟩ := hmem y hy
  have hi : G.IsNIndepSet 3 {v, x, y} :=
    (G.isNClique_compl).mp (is3Clique_triple_iff.mpr ⟨hvx, hvy, hxy, hnxy⟩)
  exact ⟨{v, x, y}, insert_subset_iff.mpr ⟨hv, insert_subset_iff.mpr
    ⟨hxS, singleton_subset_iff.mpr hyS⟩⟩, hi.card_eq, hi.isIndepSet⟩

private theorem flip_sum_le (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 9) (v : V) {k : ℕ}
    (hh : innerTwice G (residual G v) = 2 * (10 + k)) :
    (∑ x ∈ residual G v, flipTerm (localDeg G (residual G v) x) (G.degree x)) ≤
      (residual G v).card * k :=
  neighborhood_flip_bound G ht v 9 k hbad hh

/-- Greedily extend from the high-degree vertices and the neighbors of v.
At least five vertices remain uncolored, and v itself is outside the residual. -/
private theorem high_residual_bound (hn : Fintype.card V = 15) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 9) (v : V) {d : ℕ} (hd : d ≤ 6) (hv : d ≤ G.degree v)
    (hi : G.IsIndepSet ↑(univ.filter fun x => d ≤ G.degree x)) :
    ((residual G v).filter fun x => d ≤ G.degree x).card ≤ 9 - G.degree v := by
  let P := univ.filter fun x => d ≤ G.degree x
  have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ _, hv⟩
  have hdis : Disjoint P (G.neighborFinset v) := by
    refine disjoint_left.mpr fun x hx hxN => ?_
    have h := (G.mem_neighborFinset v x).mp hxN
    exact hi hvP hx h.ne h
  have hg := greedy_remaining_bound G (c := 2) hbad hdis hi (indep_neighborFinset G ht v)
    (fun x hx => by
      have hxP : ¬ d ≤ G.degree x := fun h =>
        mem_compl.mp hx (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
      omega)
  rw [hn, card_neighborFinset_eq_degree] at hg
  have hsub : ((residual G v).filter fun x => d ≤ G.degree x) ⊆ P.erase v := by
    intro x hx
    obtain ⟨hxR, hxD⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨fun he => mem_compl.mp hxR (mem_insert.mpr (.inl he)),
      mem_filter.mpr ⟨mem_univ _, hxD⟩⟩
  have hp := card_le_card hsub
  rw [card_erase_of_mem hvP] at hp
  omega

private theorem high_sum (R : Finset V) (d : ℕ) :
    (∑ x ∈ R, if d ≤ G.degree x then 3 else 0) =
      (R.filter fun x => d ≤ G.degree x).card * 3 := by
  rw [← sum_filter, sum_const, smul_eq_mul]

private theorem no_counterexample_max_le_four (hn : Fintype.card V = 15)
    (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 9) (v : V)
    (hmax : ∀ x, G.degree x ≤ G.degree v) (hv : G.degree v ≤ 4) : False := by
  obtain ⟨k, hh⟩ := exists_residual_k G ht hbad v
  have hf := flip_sum_le G ht hbad v hh
  have hs := sum_le_sum (s := residual G v) fun x _ =>
    flip_le_four _ _ (localDeg_le_degree G (residual G v) x) ((hmax x).trans hv)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul,
    ← innerTwice, hh] at hs
  have hm := sum_le_card_nsmul univ (fun x => G.degree x) (G.degree v) (fun x _ => hmax x)
  rw [sum_degrees_eq_twice_card_edges, smul_eq_mul, card_univ, hn] at hm
  have hr := sum_degrees_residual G ht v
  have he := twice_card_edges_neighbor G ht v
  have hc := card_residual G v
  rw [hn] at hc
  have hcases : G.degree v = 0 ∨ G.degree v = 1 ∨ G.degree v = 2 ∨
      G.degree v = 3 ∨ G.degree v = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [hc, h] at hf <;> omega

/-- When k = 2, flipping three independent vertices with residual degree
three and total degree at most five would save at least three edges. -/
private theorem no_profitable_triple (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 9)
    (v : V) (hh : innerTwice G (residual G v) = 24)
    (I : Finset V) (hI : I ⊆ residual G v) (hc : I.card = 3) (hi : G.IsIndepSet ↑I)
    (hr : ∀ x ∈ I, localDeg G (residual G v) x = 3) (hd : ∀ x ∈ I, G.degree x ≤ 5) :
    False := by
  have hu := independent_gain_le G ht v 9 2 hbad hh I hI hi
  have hl := card_nsmul_le_sum I (fun x => gain G (residual G v) x) 1 (fun x hx => by
    change 1 ≤ 2 * localDeg G (residual G v) x - G.degree x
    rw [hr x hx]
    have := hd x hx
    omega)
  rw [smul_eq_mul, hc] at hl
  omega

private theorem two_le_of_degree_five (hn : Fintype.card V = 15) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 9) (hD : ∀ x, G.degree x ≤ 5) (v : V) (hv : G.degree v = 5)
    {k : ℕ} (hh : innerTwice G (residual G v) = 2 * (10 + k)) : 2 ≤ k := by
  have hc : (residual G v).card = 9 := by rw [card_residual, hn, hv]
  have hf := flip_sum_le G ht hbad v hh
  have hs := sum_le_sum (s := residual G v) fun x _ =>
    flip_le_five _ _ (localDeg_le_degree G (residual G v) x) (hD x)
  rw [← mul_sum, ← innerTwice, hh, sum_add_distrib, sum_const, smul_eq_mul, hc] at hs
  rw [hc] at hf
  omega

/-- Equality forces at least six of the nine residual degrees to equal three. -/
private theorem exclude_five_equality (hn : Fintype.card V = 15) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 9) (hD : ∀ x, G.degree x ≤ 5) (v : V) (hv : G.degree v = 5)
    (hh : innerTwice G (residual G v) = 24) : False := by
  let R := residual G v
  have hc : R.card = 9 := by unfold R; rw [card_residual, hn, hv]
  have hs : (∑ x ∈ R, localDeg G R x) ≤
      ∑ x ∈ R, (2 + if localDeg G R x = 3 then 1 else 0) := by
    refine sum_le_sum fun x hx => ?_
    have hg : gain G R x ≤ 2 := gain_le_of_mem_residual G ht v 9 2 hbad hh hx
    have := hD x
    unfold gain at hg
    split <;> omega
  rw [← innerTwice, sum_add_distrib, sum_const, smul_eq_mul, hc, ← card_filter] at hs
  have he : innerTwice G R = 24 := hh
  obtain ⟨I, hI, hcard, hi⟩ := exists_indep_three G ht
    (R.filter fun x => localDeg G R x = 3) (by omega)
  exact no_profitable_triple G ht hbad v hh I (hI.trans (filter_subset _ _)) hcard hi
    (fun _ hx => (mem_filter.mp (hI hx)).2) (fun x _ => hD x)

private theorem no_counterexample_max_five (hn : Fintype.card V = 15) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 9) (hD : ∀ x, G.degree x ≤ 5) (v : V) (hv : G.degree v = 5) :
    False := by
  by_cases hedge : ∃ a b, G.Adj a b ∧ G.degree a = 5 ∧ G.degree b = 5
  · -- The two disjoint neighborhoods leave five vertices of total degree at most 25.
    obtain ⟨a, b, hab, ha, hb⟩ := hedge
    have hu := sum_le_card_nsmul (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
      (fun x => G.degree x) 5 (fun x _ => hD x)
    rw [smul_eq_mul, card_compl, card_union_of_disjoint (disjoint_neighborFinsets G ht hab),
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, ha, hb, hn] at hu
    have he := innerTwice_residual_add_of_adj G ht hab
    obtain ⟨i, hi⟩ := exists_residual_k G ht hbad a
    obtain ⟨j, hj⟩ := exists_residual_k G ht hbad b
    have h₁ := two_le_of_degree_five G hn ht hbad hD a ha hi
    have h₂ := two_le_of_degree_five G hn ht hbad hD b hb hj
    rcases (show i = 2 ∨ j = 2 by omega) with h | h
    · exact exclude_five_equality G hn ht hbad hD a ha (by omega)
    · exact exclude_five_equality G hn ht hbad hD b hb (by omega)
  · have hi : G.IsIndepSet ↑(univ.filter fun x => 5 ≤ G.degree x) := by
      intro a ha b hb _ hab
      exact hedge ⟨a, b, hab, le_antisymm (hD a) (mem_filter.mp ha).2,
        le_antisymm (hD b) (mem_filter.mp hb).2⟩
    have hp := high_residual_bound G hn ht hbad v (d := 5) (by decide) hv.ge hi
    obtain ⟨k, hh⟩ := exists_residual_k G ht hbad v
    have hk := two_le_of_degree_five G hn ht hbad hD v hv hh
    have hc : (residual G v).card = 9 := by rw [card_residual, hn, hv]
    have hf := flip_sum_le G ht hbad v hh
    have hs := sum_le_sum (s := residual G v) fun x _ =>
      flip_le_five_indep _ _ (localDeg_le_degree G (residual G v) x) (hD x)
    rw [← mul_sum, ← innerTwice, hh, sum_add_distrib, sum_add_distrib,
      sum_const, smul_eq_mul, high_sum, hc] at hs
    rw [hc] at hf
    omega

private theorem no_counterexample_max_six (hn : Fintype.card V = 15) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 9) (hD : ∀ x, G.degree x ≤ 6) (v : V) (hv : G.degree v = 6) :
    False := by
  have hi := high_degree_independent G hn ht hbad (fun x => (hD x).trans (by decide))
  have hp := high_residual_bound G hn ht hbad v le_rfl hv.ge hi
  obtain ⟨k, hh⟩ := exists_residual_k G ht hbad v
  have hc : (residual G v).card = 8 := by rw [card_residual, hn, hv]
  have hf := flip_sum_le G ht hbad v hh
  have hs := sum_le_sum (s := residual G v) fun x _ =>
    flip_le_six_sharp _ _ (localDeg_le_degree G (residual G v) x) (hD x)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← innerTwice, hh,
    sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, high_sum, hc] at hs
  rw [hc] at hf
  -- The three possible high-degree vertices leave at most one unit of deviation.
  have hcount : ((residual G v).filter fun x => 6 ≤ G.degree x).card = 3 := by omega
  obtain ⟨hk, hr⟩ := all_eq_three_of_sum_dev_le_one (residual G v)
    (localDeg G (residual G v)) k hc
    (by change innerTwice G (residual G v) = _; omega)
    (by rw [sum_add_distrib]; omega)
  -- A high-degree vertex now has three low-degree neighbors in the residual.
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 <
    ((residual G v).filter fun x => 6 ≤ G.degree x).card by omega)
  obtain ⟨hyR, hyD⟩ := mem_filter.mp hy
  have hyP : y ∈ (univ.filter fun x => 6 ≤ G.degree x) := mem_filter.mpr ⟨mem_univ y, hyD⟩
  refine no_profitable_triple G ht hbad v (by omega) (G.neighborFinset y ∩ residual G v)
    inter_subset_right (hr y hyR)
    ((indep_neighborFinset G ht y).mono (coe_subset.mpr inter_subset_left))
    (fun x hx => hr x (mem_inter.mp hx).2) ?_
  intro x hx
  have hyx := (G.mem_neighborFinset y x).mp (mem_inter.mp hx).1
  have hl : ¬ 6 ≤ G.degree x := fun h =>
    hi hyP (mem_filter.mpr ⟨mem_univ x, h⟩) hyx.ne hyx
  omega

private theorem no_counterexample_max_seven (hn : Fintype.card V = 15) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 9) (hD : ∀ x, G.degree x ≤ 7) (v : V) (hv : G.degree v = 7) :
    False := by
  have hi := high_degree_independent G hn ht hbad hD
  have hp := high_residual_bound G hn ht hbad v (d := 6) le_rfl (by omega) hi
  obtain ⟨k, hh⟩ := exists_residual_k G ht hbad v
  have hc : (residual G v).card = 7 := by rw [card_residual, hn, hv]
  have hf := flip_sum_le G ht hbad v hh
  have hs := sum_le_sum (s := residual G v) fun x _ =>
    flip_le_seven _ _ (localDeg_le_degree G (residual G v) x) (hD x)
  rw [← mul_sum, ← innerTwice, hh, sum_add_distrib, sum_add_distrib,
    sum_const, smul_eq_mul, high_sum, hc] at hs
  rw [hc] at hf
  omega

theorem hasCut_of_card_fifteen (hn : Fintype.card V = 15) (ht : G.CliqueFree 3) :
    HasCut G 9 := by
  by_contra hbad
  have hne : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ, hn]; decide)
  obtain ⟨v, _, hm⟩ := univ.exists_max_image (fun x => G.degree x) hne
  have hmax (x : V) := hm x (mem_univ x)
  have hD := degree_le_seven G hn ht hbad
  have hv := hD v
  rcases (show G.degree v ≤ 4 ∨ G.degree v = 5 ∨ G.degree v = 6 ∨ G.degree v = 7
      by omega) with h | h | h | h
  · exact no_counterexample_max_le_four G hn ht hbad v hmax h
  · exact no_counterexample_max_five G hn ht hbad (fun x => (hmax x).trans h.le) v h
  · exact no_counterexample_max_six G hn ht hbad (fun x => (hmax x).trans h.le) v h
  · exact no_counterexample_max_seven G hn ht hbad hD v h

theorem hasCut_fifteen (F : SimpleGraph (Fin 15)) (ht : F.CliqueFree 3) : HasCut F 9 :=
  hasCut_of_card_fifteen F (Fintype.card_fin 15) ht

theorem erdos_23_n3 : Erdos23At 3 :=
  erdos23At_of_hasCut 3 hasCut_fifteen

end Erdos23
