import Erdos23.TwoStepFlip
import Erdos23.GreedyRefined
import Erdos23.FlipArithmeticN4

/-!
# `n = 4` regular and near-regular degree branches

Two exclusions on twenty vertices:
* a 7-regular triangle-free graph admits a bipartition with at most 16 monochromatic edges;
* a triangle-free graph with degrees in `{7, 8}` containing a degree-8 vertex
  admits a bipartition with at most 16 monochromatic edges.
-/

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- A 7-regular triangle-free graph on twenty vertices admits a bipartition with
at most 16 monochromatic edges. -/
theorem no_counterexample_n4_seven_regular (hn : Fintype.card V = 20)
    (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16) (v : V)
    (hreg : ∀ x, G.degree x = 7) : False := by
  let R := residual G v
  have hRcard : R.card = 12 := by
    change (residual G v).card = 12
    rw [card_residual, hn, hreg v]
  have hm : 2 * G.edgeFinset.card = 140 := by
    calc 2 * G.edgeFinset.card = ∑ x : V, G.degree x :=
          G.sum_degrees_eq_twice_card_edges.symm
      _ = ∑ _x : V, (7 : ℕ) := sum_congr rfl fun x _ => hreg x
      _ = 140 := by rw [sum_const, smul_eq_mul, card_univ, hn]
  have hNsum : (∑ x ∈ G.neighborFinset v, G.degree x) = 49 := by
    calc (∑ x ∈ G.neighborFinset v, G.degree x)
        = ∑ _x ∈ G.neighborFinset v, (7 : ℕ) := sum_congr rfl fun x _ => hreg x
      _ = (G.neighborFinset v).card * 7 := by rw [sum_const, smul_eq_mul]
      _ = 49 := by rw [card_neighborFinset_eq_degree, hreg v]
  have htw := twice_card_edges_neighbor G ht v
  have hRinner : innerTwice G R = 2 * (16 + 1 + 4) := by
    change innerTwice G (residual G v) = _
    rw [hNsum, hm] at htw
    omega
  have hadd : ∀ x ∈ R, localDeg G R x + localDeg G (G.neighborFinset v) x = 7 := by
    intro x hx
    have := localDeg_residual_add G hx
    rw [hreg x] at this
    omega
  have hA_sum : ∀ {a b : V}, G.Adj a b →
      localDeg G (G.neighborFinset v) a + localDeg G (G.neighborFinset v) b ≤ 7 := by
    intro a b hab
    have hd := disjoint_neighborFinsets G ht hab
    have hd' : Disjoint (G.neighborFinset a ∩ G.neighborFinset v)
        (G.neighborFinset b ∩ G.neighborFinset v) :=
      hd.mono inter_subset_left inter_subset_left
    have hle : localDeg G (G.neighborFinset v) a + localDeg G (G.neighborFinset v) b ≤
        (G.neighborFinset v).card := by
      unfold localDeg
      rw [← card_union_of_disjoint hd']
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    rwa [card_neighborFinset_eq_degree, hreg v] at hle
  have hr5 : ∀ x ∈ R, localDeg G R x ≤ 5 := by
    intro x hx
    have hg := gain_le_of_mem_residual G ht v 16 4 hbad hRinner hx
    change gain G R x ≤ 4 at hg
    have hgx : gain G R x = 2 * localDeg G R x - 7 := by
      unfold gain
      rw [hreg x]
    by_contra h
    have h6 : 6 ≤ localDeg G R x := by omega
    omega
  let B5 := R.filter fun x => localDeg G R x = 5
  have hB5gain : ∀ x ∈ B5, gain G R x = 3 := by
    intro x hx
    have hxr : localDeg G R x = 5 := (mem_filter.mp hx).2
    unfold gain
    rw [hxr, hreg x]
  have hB5clique : G.IsClique ↑B5 := by
    intro x hx y hy hxy
    by_contra hnadj
    have hxR : x ∈ R := (mem_filter.mp hx).1
    have hyR : y ∈ R := (mem_filter.mp hy).1
    have hi : G.IsIndepSet ↑({x, y} : Finset V) := by
      rw [coe_insert, coe_singleton, ← isClique_compl, isClique_pair]
      exact fun h => ⟨h, hnadj⟩
    have h := independent_gain_le G ht v 16 4 hbad hRinner {x, y}
      (insert_subset_iff.mpr ⟨hxR, singleton_subset_iff.mpr hyR⟩) hi
    change (∑ z ∈ ({x, y} : Finset V), gain G R z) ≤ 4 at h
    rw [sum_pair hxy, hB5gain x hx, hB5gain y hy] at h
    omega
  have hB5card : B5.card ≤ 2 := by
    by_contra! h
    exact ht.mono (show 3 ≤ B5.card from h) B5 ⟨hB5clique, rfl⟩
  have hr_ne_one : ∀ x ∈ R, localDeg G R x ≠ 1 := by
    intro x hx hrx
    have hcard : (G.neighborFinset x ∩ R).card = 1 := by
      have h' := hrx
      unfold localDeg at h'
      exact h'
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (G.neighborFinset x ∩ R).card by rw [hcard]; decide)
    obtain ⟨hyN, hyR⟩ := mem_inter.mp hy
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hyN
    have hcx : localDeg G (G.neighborFinset v) x = 6 := by
      have := hadd x hx
      omega
    have hcy : localDeg G (G.neighborFinset v) y ≤ 1 := by
      have := hA_sum hxy
      omega
    have hy_add := hadd y hyR
    have hy5 := hr5 y hyR
    omega
  have hr_ne_two : ∀ x ∈ R, localDeg G R x ≠ 2 := by
    intro x hx hrx
    have hcard : (G.neighborFinset x ∩ R).card = 2 := by
      have h' := hrx
      unfold localDeg at h'
      exact h'
    obtain ⟨y1, y2, hy12, hpair⟩ := Finset.card_eq_two.mp hcard
    have hy1S : y1 ∈ G.neighborFinset x ∩ R := by rw [hpair]; simp
    have hy2S : y2 ∈ G.neighborFinset x ∩ R := by rw [hpair]; simp
    obtain ⟨hy1N, hy1R⟩ := mem_inter.mp hy1S
    obtain ⟨hy2N, hy2R⟩ := mem_inter.mp hy2S
    have hxy1 : G.Adj x y1 := (G.mem_neighborFinset x y1).mp hy1N
    have hxy2 : G.Adj x y2 := (G.mem_neighborFinset x y2).mp hy2N
    have hnadj12 : ¬ G.Adj y1 y2 := by
      intro h12
      exact ht {x, y1, y2} (is3Clique_triple_iff.mpr ⟨hxy1, hxy2, h12⟩)
    have hcx : localDeg G (G.neighborFinset v) x = 5 := by
      have := hadd x hx
      omega
    have hcy1 : localDeg G (G.neighborFinset v) y1 ≤ 2 := by
      have := hA_sum hxy1
      omega
    have hcy2 : localDeg G (G.neighborFinset v) y2 ≤ 2 := by
      have := hA_sum hxy2
      omega
    have hry1 : localDeg G R y1 = 5 := by
      have h1 := hadd y1 hy1R
      have h2 := hr5 y1 hy1R
      omega
    have hry2 : localDeg G R y2 = 5 := by
      have h1 := hadd y2 hy2R
      have h2 := hr5 y2 hy2R
      omega
    have hmem1 : y1 ∈ B5 := mem_filter.mpr ⟨hy1R, hry1⟩
    have hmem2 : y2 ∈ B5 := mem_filter.mpr ⟨hy2R, hry2⟩
    exact hnadj12 (hB5clique hmem1 hmem2 hy12)
  have hr_mem : ∀ x ∈ R, localDeg G R x = 0 ∨ localDeg G R x = 3 ∨
      localDeg G R x = 4 ∨ localDeg G R x = 5 := by
    intro x hx
    have h5 := hr5 x hx
    have h1 := hr_ne_one x hx
    have h2 := hr_ne_two x hx
    by_cases h0 : localDeg G R x = 0
    · exact Or.inl h0
    by_cases h3 : localDeg G R x = 3
    · exact Or.inr (Or.inl h3)
    by_cases h4 : localDeg G R x = 4
    · exact Or.inr (Or.inr (Or.inl h4))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  let n0 := (R.filter fun x => localDeg G R x = 0).card
  let n3 := (R.filter fun x => localDeg G R x = 3).card
  let n4 := (R.filter fun x => localDeg G R x = 4).card
  let n5 := (R.filter fun x => localDeg G R x = 5).card
  have hcard_sum : n0 + n3 + n4 + n5 = 12 := by
    have hpt : ∀ x ∈ R,
        (if localDeg G R x = 0 then (1 : ℕ) else 0) +
        (if localDeg G R x = 3 then (1 : ℕ) else 0) +
        (if localDeg G R x = 4 then (1 : ℕ) else 0) +
        (if localDeg G R x = 5 then (1 : ℕ) else 0) = 1 := by
      intro x hx
      rcases hr_mem x hx with h | h | h | h <;> simp [h]
    have hs := sum_congr rfl hpt
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hs
    rw [hRcard] at hs
    exact hs
  have hsum_r : 3 * n3 + 4 * n4 + 5 * n5 = 42 := by
    have hpt : ∀ x ∈ R, localDeg G R x =
        (if localDeg G R x = 3 then (3 : ℕ) else 0) +
        (if localDeg G R x = 4 then (4 : ℕ) else 0) +
        (if localDeg G R x = 5 then (5 : ℕ) else 0) := by
      intro x hx
      rcases hr_mem x hx with h | h | h | h <;> simp [h]
    have hleft : (∑ x ∈ R, localDeg G R x) = 42 := by
      change innerTwice G R = 42
      rw [hRinner]
    have hs := sum_congr rfl hpt
    rw [hleft] at hs
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at hs
    omega
  have hflip : 4 * n4 + 15 * n5 ≤ 48 := by
    have hpt : ∀ x ∈ R, localDeg G R x * gain G R x =
        (if localDeg G R x = 4 then (4 : ℕ) else 0) +
        (if localDeg G R x = 5 then (15 : ℕ) else 0) := by
      intro x hx
      have hrx := hr_mem x hx
      rcases hrx with h | h | h | h <;>
        (unfold gain; simp only [h, hreg x]; decide)
    have hnb := neighborhood_flip_bound G ht v 16 4 hbad hRinner
    change (∑ x ∈ R, localDeg G R x * gain G R x) ≤ R.card * 4 at hnb
    rw [hRcard] at hnb
    have hval : (∑ x ∈ R, localDeg G R x * gain G R x) = n4 * 4 + n5 * 15 := by
      calc (∑ x ∈ R, localDeg G R x * gain G R x)
          = ∑ x ∈ R, ((if localDeg G R x = 4 then (4 : ℕ) else 0) +
              (if localDeg G R x = 5 then (15 : ℕ) else 0)) := sum_congr rfl hpt
        _ = n4 * 4 + n5 * 15 := by
            simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]; rfl
    rw [hval] at hnb
    omega
  have hcodeg : 4 * n3 + 9 * n4 + 10 * n5 ≤ 77 := by
    have hpt : ∀ x ∈ R,
        localDeg G (G.neighborFinset v) x * twoStepGain G R x =
        (if localDeg G R x = 3 then (4 : ℕ) else 0) +
        (if localDeg G R x = 4 then (9 : ℕ) else 0) +
        (if localDeg G R x = 5 then (10 : ℕ) else 0) := by
      intro x hx
      have hrx := hr_mem x hx
      rw [localDeg_neighborFinset_eq_sub G hx, hreg x]
      dsimp only [R] at hrx ⊢
      rcases hrx with h | h | h | h <;>
        (unfold twoStepGain; simp only [h, hreg x]; decide)
    have hcg := codegree_shift_flip_bound_sum G ht v 16 4 hbad hRinner
    change (∑ x ∈ R, localDeg G (G.neighborFinset v) x * twoStepGain G R x) ≤
        G.degree v * 4 + ∑ a ∈ G.neighborFinset v, G.degree a at hcg
    rw [hreg v, hNsum] at hcg
    have hval : (∑ x ∈ R, localDeg G (G.neighborFinset v) x * twoStepGain G R x) =
        n3 * 4 + n4 * 9 + n5 * 10 := by
      calc (∑ x ∈ R, localDeg G (G.neighborFinset v) x * twoStepGain G R x)
          = ∑ x ∈ R, ((if localDeg G R x = 3 then (4 : ℕ) else 0) +
              (if localDeg G R x = 4 then (9 : ℕ) else 0) +
              (if localDeg G R x = 5 then (10 : ℕ) else 0)) := sum_congr rfl hpt
        _ = n3 * 4 + n4 * 9 + n5 * 10 := by
            simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]; rfl
    rw [hval] at hcg
    omega
  let H := R.filter fun x => localDeg G R x = 3
  have hHind : G.IsIndepSet ↑H := by
    intro x hx y hy _ hxy
    have hxR : x ∈ R := (mem_filter.mp hx).1
    have hx3 : localDeg G R x = 3 := (mem_filter.mp hx).2
    have hyR : y ∈ R := (mem_filter.mp hy).1
    have hy3 : localDeg G R y = 3 := (mem_filter.mp hy).2
    have hcx : localDeg G (G.neighborFinset v) x = 4 := by
      have := hadd x hxR
      omega
    have hcy : localDeg G (G.neighborFinset v) y = 4 := by
      have := hadd y hyR
      omega
    have := hA_sum hxy
    omega
  let J := R \ H
  have hJsub : J ⊆ R := sdiff_subset
  have hdisj : Disjoint H J := disjoint_sdiff
  have hunion : H ∪ J = R := by
    rw [union_comm H J]
    exact sdiff_union_of_subset (filter_subset _ _)
  have hlocH : ∀ x ∈ H, localDeg G H x = 0 := by
    intro x hx
    unfold localDeg
    refine card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr ?_))
    intro y hyN hyH
    have hadj := (G.mem_neighborFinset x y).mp hyN
    exact hHind hx hyH hadj.ne hadj
  have hlocJ : ∀ x ∈ H, localDeg G J x = 3 := by
    intro x hx
    have hxR : x ∈ R := (mem_filter.mp hx).1
    have hx3 : localDeg G R x = 3 := (mem_filter.mp hx).2
    have hu := localDeg_union G hdisj x
    rw [hunion] at hu
    have h0 := hlocH x hx
    omega
  have hiU : innerTwice G R =
      innerTwice G H + innerTwice G J + 2 * ∑ x ∈ H, localDeg G J x := by
    have := innerTwice_union G hdisj
    rwa [hunion] at this
  have hH0 : innerTwice G H = 0 := innerTwice_eq_zero G hHind
  have hsumH : (∑ x ∈ H, localDeg G J x) = n3 * 3 := by
    calc (∑ x ∈ H, localDeg G J x) = ∑ _x ∈ H, (3 : ℕ) :=
          sum_congr rfl fun x hx => hlocJ x hx
      _ = H.card * 3 := by rw [sum_const, smul_eq_mul]
      _ = n3 * 3 := rfl
  have hn3_le : 6 * n3 ≤ 42 := by
    rw [hH0, hsumH, hRinner] at hiU
    omega
  have h05 : n5 ≤ 2 := hB5card
  have hn0 : n0 = 0 := by omega
  have hn3 : n3 = 7 := by omega
  have hn4 : n4 = 4 := by omega
  have hn5 : n5 = 1 := by omega
  have hJzero : innerTwice G J = 0 := by
    rw [hH0, hsumH, hRinner, hn3] at hiU
    omega
  have hJind : G.IsIndepSet ↑J := by
    intro x hx y hy _ hxy
    have hle : localDeg G J x ≤ innerTwice G J :=
      single_le_sum (f := fun z => localDeg G J z)
        (fun z _ => Nat.zero_le (localDeg G J z)) hx
    have hpos : 0 < localDeg G J x := by
      unfold localDeg
      exact card_pos.mpr ⟨y, mem_inter.mpr
        ⟨(G.mem_neighborFinset x y).mpr hxy, hy⟩⟩
    omega
  have hr_ne0 : ∀ x ∈ R, localDeg G R x ≠ 0 := by
    intro x hx h0
    have hmem : x ∈ R.filter fun x => localDeg G R x = 0 := mem_filter.mpr ⟨hx, h0⟩
    have hpos : 0 < (R.filter fun x => localDeg G R x = 0).card := card_pos.mpr ⟨x, hmem⟩
    change 0 < n0 at hpos
    omega
  have hgain_r : ∀ x ∈ R, gain G R x =
      (if localDeg G R x = 4 then (1 : ℕ) else 0) +
      (if localDeg G R x = 5 then (3 : ℕ) else 0) := by
    intro x hx
    have hrx := hr_mem x hx
    rcases hrx with h | h | h | h <;>
      (unfold gain; simp only [h, hreg x]; decide)
  have hsumRgain : (∑ x ∈ R, gain G R x) = 7 := by
    have hval : (∑ x ∈ R, gain G R x) = n4 + 3 * n5 := by
      calc (∑ x ∈ R, gain G R x)
          = ∑ x ∈ R, ((if localDeg G R x = 4 then (1 : ℕ) else 0) +
              (if localDeg G R x = 5 then (3 : ℕ) else 0)) := sum_congr rfl hgain_r
        _ = n4 * 1 + n5 * 3 := by
            simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]; rfl
        _ = n4 + 3 * n5 := by omega
    omega
  have hsumHgain : (∑ x ∈ H, gain G R x) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have hx3 : localDeg G R x = 3 := (mem_filter.mp hx).2
    unfold gain
    rw [hx3, hreg x]
    decide
  have hsd : (∑ x ∈ R \ H, gain G R x) + (∑ x ∈ H, gain G R x) =
      ∑ x ∈ R, gain G R x :=
    sum_sdiff (s₁ := H) (s₂ := R) (f := fun x => gain G R x) (filter_subset _ _)
  change (∑ x ∈ J, gain G R x) + (∑ x ∈ H, gain G R x) =
      ∑ x ∈ R, gain G R x at hsd
  rw [hsumHgain, hsumRgain] at hsd
  have hJgain := independent_gain_le G ht v 16 4 hbad hRinner J hJsub hJind
  change (∑ x ∈ J, gain G R x) ≤ 4 at hJgain
  omega

/-- A triangle-free graph with degrees in `{7, 8}` containing a degree-8 vertex
admits a bipartition with at most 16 monochromatic edges. -/
theorem no_counterexample_n4_eight_min_ge_seven (hn : Fintype.card V = 20)
    (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16)
    (hD : ∀ x, G.degree x ≤ 8) (hmin : ∀ x, 7 ≤ G.degree x)
    (hex : ∃ v, G.degree v = 8) : False := by
  let P := univ.filter fun x => G.degree x = 8
  have hadj : ∀ {u w : V}, G.Adj u w → G.degree u + G.degree w ≤ 15 := by
    intro u w huw
    have h := greedy_remaining_bound G (b := 16) (c := 4) hbad
      (disjoint_neighborFinsets G ht huw)
      (indep_neighborFinset G ht u) (indep_neighborFinset G ht w)
      (fun x _ => by have := hD x; omega)
    rw [hn, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at h
    have hle : G.degree u + G.degree w ≤ 16 := by
      have := hD u
      have := hD w
      omega
    omega
  have hPind : G.IsIndepSet ↑P := by
    intro u hu w hw _ huw
    have hu8 : G.degree u = 8 := (mem_filter.mp hu).2
    have hw8 : G.degree w = 8 := (mem_filter.mp hw).2
    have := hadj huw
    omega
  obtain ⟨v, hv⟩ := hex
  have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ _, hv⟩
  have hdisj : Disjoint (G.neighborFinset v) P := by
    refine disjoint_left.mpr fun x hxN hxP => ?_
    have hadjvx := (G.mem_neighborFinset v x).mp hxN
    exact hPind hvP hxP hadjvx.ne hadjvx
  have hpre := greedy_remaining_bound G (b := 16) (c := 3) hbad hdisj
    (indep_neighborFinset G ht v) hPind
    (fun x hx => by
      have hnotP : x ∉ P := fun h => by
        have hmem : x ∈ G.neighborFinset v ∪ P := mem_union_right _ h
        exact (mem_compl.mp hx) hmem
      have hxdeg : G.degree x ≤ 7 := by
        have hd := hD x
        have hlo := hmin x
        by_contra h
        have h8 : G.degree x = 8 := by omega
        exact hnotP (mem_filter.mpr ⟨mem_univ _, h8⟩)
      omega)
  rw [hn, card_neighborFinset_eq_degree, hv] at hpre
  have hPcard20 : P.card ≤ 20 := by
    have h := card_le_card (subset_univ P)
    rw [card_univ, hn] at h
    exact h
  have hPcard : P.card ≤ 6 := by
    by_contra h
    have h7 : 7 ≤ P.card := by omega
    have h15 : 15 ≤ 8 + P.card := by omega
    have hle : 20 - (8 + P.card) ≤ 5 := by omega
    have hmul : (20 - (8 + P.card)) * 3 ≤ 15 := by
      simpa using Nat.mul_le_mul_right 3 hle
    omega
  have hPc_deg : ∀ x ∉ P, G.degree x = 7 := by
    intro x hx
    have hd := hD x
    have hlo := hmin x
    have hne : G.degree x ≠ 8 := fun h8 => hx (mem_filter.mpr ⟨mem_univ _, h8⟩)
    omega
  have hPdeg : (∑ x ∈ P, G.degree x) = 8 * P.card := by
    calc (∑ x ∈ P, G.degree x) = ∑ _x ∈ P, (8 : ℕ) :=
          sum_congr rfl fun x hx => (mem_filter.mp hx).2
      _ = P.card * 8 := by rw [sum_const, smul_eq_mul]
      _ = 8 * P.card := by rw [mul_comm]
  have hPcdeg : (∑ x ∈ Pᶜ, G.degree x) = 7 * Pᶜ.card := by
    calc (∑ x ∈ Pᶜ, G.degree x) = ∑ _x ∈ Pᶜ, (7 : ℕ) :=
          sum_congr rfl fun x hx => hPc_deg x (mem_compl.mp hx)
      _ = Pᶜ.card * 7 := by rw [sum_const, smul_eq_mul]
      _ = 7 * Pᶜ.card := by rw [mul_comm]
  have hcardsum : Pᶜ.card + P.card = 20 := by
    rw [card_compl, hn]
    omega
  have hsum_deg : 2 * G.edgeFinset.card = 140 + P.card := by
    have hsplit := sum_add_sum_compl P (fun x => G.degree x)
    rw [hPdeg, hPcdeg] at hsplit
    rw [← G.sum_degrees_eq_twice_card_edges]
    omega
  have hNsum_ge : ∀ u ∈ P, 56 ≤ ∑ a ∈ G.neighborFinset u, G.degree a := by
    intro u hu
    have hu8 : G.degree u = 8 := (mem_filter.mp hu).2
    have h7 : (∑ _a ∈ G.neighborFinset u, (7 : ℕ)) ≤
        ∑ a ∈ G.neighborFinset u, G.degree a := sum_le_sum fun a _ => hmin a
    rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hu8] at h7
    omega
  have hm_ge : ∀ u ∈ P, 73 ≤ G.edgeFinset.card := by
    intro u hu
    obtain ⟨k, hk⟩ := exists_residual_k G ht hbad u
    have htw := twice_card_edges_neighbor G ht u
    have hsum := hNsum_ge u hu
    omega
  have hm_le : G.edgeFinset.card ≤ 73 := by
    omega
  have hm_eq : G.edgeFinset.card = 73 := by
    have := hm_ge v hvP
    omega
  have hPcard6 : P.card = 6 := by omega
  have hk_zero : ∀ u ∈ P, innerTwice G (residual G u) = 2 * (16 + 1 + 0) := by
    intro u hu
    obtain ⟨k, hk⟩ := exists_residual_k G ht hbad u
    have htw := twice_card_edges_neighbor G ht u
    have hsum := hNsum_ge u hu
    omega
  have hcase6 : ∀ x ∈ Pᶜ, (G.neighborFinset x ∩ P).card = 6 → False := by
    intro x hxPc hcard6
    have hx7 : G.degree x = 7 := hPc_deg x (mem_compl.mp hxPc)
    have heq : G.neighborFinset x ∩ P = P :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    have hPsub : P ⊆ G.neighborFinset x := by
      intro y hy
      have hy' : y ∈ G.neighborFinset x ∩ P := by rw [heq]; exact hy
      exact (mem_inter.mp hy').1
    obtain ⟨y, hyP⟩ := card_pos.mp (show 0 < P.card by omega)
    have hyN : y ∈ G.neighborFinset x := hPsub hyP
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hyN
    have hy8 : G.degree y = 8 := (mem_filter.mp hyP).2
    have hg := greedy_remaining_bound G (b := 16) (c := 3) hbad
      (disjoint_neighborFinsets G ht hxy)
      (indep_neighborFinset G ht x) (indep_neighborFinset G ht y)
      (fun z hz => by
        have hnotUnion : z ∉ G.neighborFinset x ∪ G.neighborFinset y := mem_compl.mp hz
        have hnotNx : z ∉ G.neighborFinset x := fun h =>
          hnotUnion (mem_union_left _ h)
        have hnotP : z ∉ P := fun h => hnotNx (hPsub h)
        have hz7 : G.degree z = 7 := hPc_deg z hnotP
        omega)
    rw [hn, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hx7, hy8] at hg
    omega
  have hPneighbor : ∀ x ∈ Pᶜ, (G.neighborFinset x ∩ P).card ≤ 3 := by
    intro x hxPc
    by_contra h
    have h4 : 4 ≤ (G.neighborFinset x ∩ P).card := by omega
    by_cases h6 : (G.neighborFinset x ∩ P).card = 6
    · exact hcase6 x hxPc h6
    have hle6 : (G.neighborFinset x ∩ P).card ≤ 6 := by
      have := card_le_card (inter_subset_right : G.neighborFinset x ∩ P ⊆ P)
      omega
    have hdiffcard : 0 < (P \ (G.neighborFinset x ∩ P)).card := by
      rw [card_sdiff_of_subset (inter_subset_right : G.neighborFinset x ∩ P ⊆ P)]
      omega
    obtain ⟨u, huDiff⟩ := card_pos.mp hdiffcard
    obtain ⟨huP, huNotInter⟩ := mem_sdiff.mp huDiff
    have huNotNx : u ∉ G.neighborFinset x := fun h =>
      huNotInter (mem_inter.mpr ⟨h, huP⟩)
    have hux : u ≠ x := fun h => (mem_compl.mp hxPc) (h ▸ huP)
    have hxu : ¬ G.Adj u x := fun h =>
      huNotNx ((G.mem_neighborFinset x u).mpr h.symm)
    have hxR : x ∈ residual G u := by
      simp only [residual, mem_compl, mem_insert, not_or]
      exact ⟨hux.symm, fun h => hxu ((G.mem_neighborFinset u x).mp h)⟩
    have hh0 := hk_zero u huP
    have hgle := gain_le_of_mem_residual G ht u 16 0 hbad hh0 hxR
    have hx7 : G.degree x = 7 := hPc_deg x (mem_compl.mp hxPc)
    have hrle : localDeg G (residual G u) x ≤ 3 := by
      have hgx : gain G (residual G u) x = 2 * localDeg G (residual G u) x - 7 := by
        unfold gain
        rw [hx7]
      omega
    have hsub : G.neighborFinset x ∩ P ⊆ G.neighborFinset x ∩ residual G u := by
      intro y hy
      obtain ⟨hyN, hyP⟩ := mem_inter.mp hy
      have hyu : y ≠ u := fun h => huNotNx (h ▸ hyN)
      have hnotNuy : y ∉ G.neighborFinset u := by
        intro hyNu
        have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hyNu
        exact hPind huP hyP hyu.symm hadj
      refine mem_inter.mpr ⟨hyN, ?_⟩
      simp only [residual, mem_compl, mem_insert, not_or]
      exact ⟨hyu, hnotNuy⟩
    have hcardle : (G.neighborFinset x ∩ P).card ≤
        localDeg G (residual G u) x := by
      simpa [localDeg] using card_le_card hsub
    omega
  have hlocalPc : ∀ u ∈ P, localDeg G Pᶜ u = 8 := by
    intro u hu
    have hu8 : G.degree u = 8 := (mem_filter.mp hu).2
    have hloc0 : localDeg G P u = 0 := by
      unfold localDeg
      refine card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr ?_))
      intro y hyN hyP
      have hadj := (G.mem_neighborFinset u y).mp hyN
      exact hPind hu hyP hadj.ne hadj
    have hc := localDeg_add_compl G P u
    omega
  have hdbl : (∑ y ∈ P, localDeg G Pᶜ y) =
      ∑ x ∈ Pᶜ, (G.neighborFinset x ∩ P).card := by
    have h := sum_neighbor_inter G P Pᶜ (fun _ => 1)
    simpa [localDeg, mul_one] using h
  have hleft : (∑ y ∈ P, localDeg G Pᶜ y) = 48 := by
    calc (∑ y ∈ P, localDeg G Pᶜ y) = ∑ _y ∈ P, (8 : ℕ) :=
          sum_congr rfl fun y hy => hlocalPc y hy
      _ = P.card * 8 := by rw [sum_const, smul_eq_mul]
      _ = 48 := by rw [hPcard6]
  have hPcCard : Pᶜ.card = 14 := by
    rw [card_compl, hn, hPcard6]
  have hright : (∑ x ∈ Pᶜ, (G.neighborFinset x ∩ P).card) ≤ 42 := by
    calc (∑ x ∈ Pᶜ, (G.neighborFinset x ∩ P).card)
        ≤ ∑ _x ∈ Pᶜ, (3 : ℕ) := sum_le_sum fun x hx => hPneighbor x hx
      _ = Pᶜ.card * 3 := by rw [sum_const, smul_eq_mul]
      _ = 42 := by rw [hPcCard]
  omega

end Erdos23
