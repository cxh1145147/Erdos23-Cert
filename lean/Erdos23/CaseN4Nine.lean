import Erdos23.TwoStepFlip
import Erdos23.GreedyRefined
import Erdos23.FlipArithmeticN4

/-! The maximum-degree nine branch on twenty vertices. -/

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

namespace Nine

variable {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} {R H L : Finset V} {k : ℕ}

private structure Setup (G : SimpleGraph V) (v : V) (R H L : Finset V) (k : ℕ) : Prop where
  hn : Fintype.card V = 20
  ht : G.CliqueFree 3
  bad : ¬ HasCut G 16
  hv : G.degree v = 9
  max : ∀ x, G.degree x ≤ 9
  res : R = residual G v
  high : H = R.filter fun x => 8 ≤ G.degree x
  low : L = R \ H
  edges : innerTwice G R = 2 * (17 + k)

namespace Setup

variable (c : Setup G v R H L k)
include c

private theorem cardR : R.card = 10 := by rw [c.res, card_residual, c.hn, c.hv]

private theorem sub : H ⊆ R := by rw [c.high]; exact filter_subset _ _

private theorem part : H ∪ L = R := by rw [c.low, union_comm, sdiff_union_of_subset c.sub]

private theorem disj : Disjoint H L := by rw [c.low]; exact disjoint_sdiff

private theorem cardL : H.card + L.card = 10 := by
  rw [← card_union_of_disjoint c.disj, c.part, c.cardR]

private theorem degH {x : V} (hx : x ∈ H) : 8 ≤ G.degree x := by
  rw [c.high] at hx
  exact (mem_filter.mp hx).2

private theorem degL {x : V} (hx : x ∈ L) : G.degree x ≤ 7 := by
  rw [c.low, c.high, mem_sdiff, mem_filter] at hx
  exact Nat.le_of_not_gt fun h => hx.2 ⟨hx.1, h⟩

private theorem edge {x y : V} (h : G.Adj x y) : G.degree x + G.degree y ≤ 15 := by
  have hg := greedy_remaining_bound G (c := 4) c.bad (disjoint_neighborFinsets G c.ht h)
    (indep_neighborFinset G c.ht x) (indep_neighborFinset G c.ht y)
    (fun z _ => by have := c.max z; omega)
  rw [c.hn, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hg
  omega

private theorem degA {x : V} (hx : x ∈ G.neighborFinset v) : G.degree x ≤ 6 := by
  have := c.edge ((G.mem_neighborFinset v x).mp hx)
  rw [c.hv] at this
  omega

private theorem indepP : G.IsIndepSet ↑(univ.filter fun x => 8 ≤ G.degree x) := by
  intro x hx y hy _ h
  have := c.edge h
  have := (mem_filter.mp hx).2
  have := (mem_filter.mp hy).2
  omega

private theorem indep : G.IsIndepSet ↑H :=
  c.indepP.mono (coe_subset.mpr fun _ hx => mem_filter.mpr ⟨mem_univ _, c.degH hx⟩)

private theorem outside {x : V} (hx : x ∈ R) : x ≠ v ∧ ¬ G.Adj v x := by
  rw [c.res, residual, mem_compl, mem_insert, mem_neighborFinset] at hx
  exact not_or.mp hx

private theorem cover {x : V} (hx : 8 ≤ G.degree x) : x ∈ insert v H := by
  by_cases he : x = v
  · exact mem_insert.mpr (.inl he)
  rw [c.high]
  refine mem_insert_of_mem (mem_filter.mpr ⟨?_, hx⟩)
  rw [c.res, residual, mem_compl, mem_insert]
  exact not_or.mpr ⟨he, fun ha => by have := c.degA ha; omega⟩

private theorem neighH {x : V} (hx : x ∈ H) : G.neighborFinset x ∩ R ⊆ L := by
  rw [c.low]
  intro y hy
  obtain ⟨hy, hyR⟩ := mem_inter.mp hy
  have h := (G.mem_neighborFinset x y).mp hy
  exact mem_sdiff.mpr ⟨hyR, fun hyH => c.indep hx hyH h.ne h⟩

private theorem splitDeg (y : V) :
    localDeg G H y + localDeg G L y = localDeg G R y := by
  rw [← localDeg_union G c.disj, c.part]

private theorem gains (I : Finset V) (hs : I ⊆ R) (hi : G.IsIndepSet ↑I) :
    ∑ x ∈ I, gain G R x ≤ k := by
  have hh := c.edges
  rw [c.res] at hs hh ⊢
  exact independent_gain_le G c.ht v 16 k c.bad hh I hs hi

private theorem flips :
    (∑ x ∈ R, flipTerm (localDeg G R x) (G.degree x)) ≤ 10 * k := by
  have hh := c.edges
  rw [← c.cardR, c.res]
  rw [c.res] at hh
  exact neighborhood_flip_bound G c.ht v 16 k c.bad hh

/-- Precolor the root together with any independent residual set I. -/
private theorem precolor {I : Finset V} (hs : I ⊆ R) (hi : G.IsIndepSet ↑I) :
    Disjoint (G.neighborFinset v) (insert v I) ∧ G.IsIndepSet ↑(insert v I : Finset V) ∧
    v ∉ I := by
  refine ⟨disjoint_insert_right.mpr ⟨G.notMem_neighborFinset_self v, ?_⟩, ?_,
    fun h => (c.outside (hs h)).1 rfl⟩
  · exact disjoint_left.mpr fun x hx hxI =>
      (c.outside (hs hxI)).2 ((G.mem_neighborFinset v x).mp hx)
  rw [coe_insert, ← isClique_compl, isClique_insert, isClique_compl]
  exact ⟨hi, fun _ hx hne => ⟨hne, (c.outside (hs hx)).2⟩⟩

private theorem large_indep {I : Finset V} (hs : I ⊆ R) (hi : G.IsIndepSet ↑I)
    (hH : H ⊆ I) : I.card ≤ 4 := by
  obtain ⟨hd, hb, hv⟩ := c.precolor hs hi
  have hg := greedy_remaining_bound G (c := 3) c.bad hd (indep_neighborFinset G c.ht v) hb
    (fun x hx => by
      have hn : ¬ 8 ≤ G.degree x := fun h => mem_compl.mp hx
        (mem_union_right _ (insert_subset_insert v hH (c.cover h)))
      omega)
  rw [c.hn, card_neighborFinset_eq_degree, c.hv, card_insert_of_notMem hv] at hg
  omega

private theorem rle (x : V) : localDeg G R x ≤ 5 := by
  obtain ⟨hd, hb, hv⟩ := c.precolor (I := G.neighborFinset x ∩ R) inter_subset_right
    ((indep_neighborFinset G c.ht x).mono (coe_subset.mpr inter_subset_left))
  have hg := greedy_remaining_bound G (c := 4) c.bad hd (indep_neighborFinset G c.ht v) hb
    (fun y _ => by have := c.max y; omega)
  rw [c.hn, card_neighborFinset_eq_degree, c.hv, card_insert_of_notMem hv] at hg
  unfold localDeg
  omega

private theorem p_range : 3 ≤ H.card ∧ H.card ≤ 4 := by
  refine ⟨?_, c.large_indep c.sub c.indep (Subset.refl _)⟩
  have hs := sum_le_sum (s := R) fun x _ =>
    flip_n4_nine _ _ (localDeg_le_degree G R x) (c.max x) (c.rle x)
  rw [← mul_sum, ← innerTwice, c.edges, sum_add_distrib, sum_add_distrib,
    sum_const, smul_eq_mul, c.cardR, ← sum_filter, sum_const, smul_eq_mul, ← c.high] at hs
  have := c.flips
  omega

/-- Each uncolored vertex costs at most three, with a surcharge of one
for high vertices. J is a set of already colored high vertices. -/
private theorem charge (T J : Finset V) (hj : J ⊆ insert v H) (hd : Disjoint T J) :
    (∑ x ∈ T, G.degree x / 2) + J.card ≤ 3 * T.card + (H.card + 1) := by
  have h : (∑ x ∈ T, G.degree x / 2) ≤ ∑ x ∈ T, (3 + if 8 ≤ G.degree x then 1 else 0) := by
    refine sum_le_sum fun x _ => ?_
    have := c.max x
    split <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at h
  have hs : (T.filter fun x => 8 ≤ G.degree x) ∪ J ⊆ insert v H :=
    union_subset (fun _ hx => c.cover (mem_filter.mp hx).2) hj
  have hc := card_le_card hs
  rw [card_union_of_disjoint (hd.mono_left (filter_subset _ _)),
    card_insert_of_notMem (show v ∉ H from fun hv => (c.outside (c.sub hv)).1 rfl)] at hc
  omega

/-- With four high vertices of residual degree at least four, a low
vertex of residual degree five has neither few nor many high neighbors. -/
private theorem no_low_five (hp : H.card = 4) (hr : ∀ x ∈ H, 4 ≤ localDeg G R x)
    (y : V) (hy : y ∈ R) (hd7 : G.degree y = 7) (hy5 : localDeg G R y = 5) : False := by
  have hn : y ∉ H := fun h => by have := c.degH h; omega
  let J := G.neighborFinset y ∩ H
  have hj : J ⊆ H := inter_subset_right
  have h3 : 3 ≤ J.card := by
    rcases J.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · have hi : G.IsIndepSet ↑(insert y H : Finset V) := by
        rw [coe_insert, ← isClique_compl, isClique_insert, isClique_compl]
        refine ⟨c.indep, fun x hx hne => ⟨hne, fun ha => ?_⟩⟩
        have hm : x ∈ J := mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr ha, hx⟩
        rw [he] at hm
        exact notMem_empty _ hm
      have h := c.large_indep (insert_subset_iff.mpr ⟨hy, c.sub⟩) hi (subset_insert _ _)
      rw [card_insert_of_notMem hn] at h
      omega
    have hxy := (G.mem_neighborFinset y x).mp (mem_inter.mp hx).1
    have hd := disjoint_neighborFinsets G c.ht hxy
    have h := card_le_card (union_subset (show G.neighborFinset y ∩ L ⊆ L from inter_subset_right)
      (c.neighH (hj hx)))
    rw [card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)] at h
    change localDeg G L y + localDeg G R x ≤ L.card at h
    have := c.cardL
    have := hr x (hj hx)
    have := c.splitDeg y
    change 3 ≤ localDeg G H y
    omega
  let I := G.neighborFinset y ∩ R
  obtain ⟨hd, hi, hv⟩ := c.precolor (I := I) inter_subset_right
    ((indep_neighborFinset G c.ht y).mono (coe_subset.mpr inter_subset_left))
  let T := (G.neighborFinset v ∪ insert v I)ᶜ
  have ht : T.card = 5 := by
    unfold T
    rw [card_compl, c.hn, card_union_of_disjoint hd,
      card_neighborFinset_eq_degree, c.hv, card_insert_of_notMem hv, show I.card = 5 from hy5]
  obtain ⟨S, hs⟩ := greedy_extension G _ _ hd (indep_neighborFinset G c.ht v) hi
  have hl : 2 * 17 ≤ 2 * ∑ x ∈ T, G.degree x / 2 :=
    (costTwice_lower_bound G c.bad S).trans hs
  have hJI : J ⊆ I := inter_subset_inter (Subset.refl _) c.sub
  have h := c.charge T (insert v J) (insert_subset_insert v hj)
    (disjoint_compl_left.mono_right ((insert_subset_insert v hJI).trans subset_union_right))
  rw [card_insert_of_notMem (fun h => hv (hJI h)), ht] at h
  omega

private theorem sumR :
    (∑ x ∈ H, localDeg G R x) + (∑ x ∈ L, localDeg G R x) = 34 + 2 * k := by
  rw [← sum_union c.disj, c.part, ← innerTwice, c.edges]
  omega

private theorem sumF :
    (∑ x ∈ H, flipTerm (localDeg G R x) (G.degree x)) +
    (∑ x ∈ L, flipTerm (localDeg G R x) (G.degree x)) ≤ 10 * k := by
  rw [← sum_union c.disj, c.part]
  exact c.flips

private theorem high_sum {z a : ℕ}
    (hz : z = (H.filter fun x => localDeg G R x = 5).card)
    (ha : a = ∑ x ∈ H, (4 - localDeg G R x)) :
    (∑ x ∈ H, localDeg G R x) + a = 4 * H.card + z := by
  have h (x : V) (_ : x ∈ H) : localDeg G R x + (4 - localDeg G R x) =
      4 + (if localDeg G R x = 5 then 1 else 0) := by
    have := c.rle x
    split <;> omega
  have he := sum_congr rfl h
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at he
  omega

private theorem high_flip :
    5 * (H.filter fun x => localDeg G R x = 5).card ≤
      ∑ x ∈ H, flipTerm (localDeg G R x) (G.degree x) := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (filter_subset _ _))
  exact fun x hx => flip_n4_nine_high_five _ _ (localDeg_le_degree G R x)
    (c.max x) (mem_filter.mp hx).2

omit c in
private theorem high_min {a : ℕ} (ha : a = ∑ x ∈ H, (4 - localDeg G R x)) (ha0 : a = 0) :
    ∀ x ∈ H, 4 ≤ localDeg G R x := by
  intro x hx
  have he := sum_eq_zero_iff.mp (ha.symm.trans ha0) x hx
  omega

/-- The two bounds on 2k leave at most three units of slack when b is
positive. In that case a low vertex with r = 5 would have degree seven. -/
private theorem low_bound {z a : ℕ}
    (hz : z = (H.filter fun x => localDeg G R x = 5).card)
    (ha : a = ∑ x ∈ H, (4 - localDeg G R x)) :
    (∀ x ∈ L, localDeg G R x ≤ 4) ∧ 4 * (4 - H.card) + 4 * a + z ≤ 2 * k ∧ k ≤ 5 := by
  let b := (L.filter fun x => localDeg G R x = 5).card
  have h1 := c.high_sum hz ha
  have h2 := c.high_flip
  rw [← hz] at h2
  have h3 := c.sumR
  have h4 := c.sumF
  obtain ⟨hp, hp'⟩ := c.p_range
  have hc := c.cardL
  have hzp : z ≤ H.card := hz.trans_le (card_filter_le _ _)
  have hle (x : V) (hx : x ∈ L) := flip_n4_nine_low _ _ (localDeg_le_degree G R x)
    (c.degL hx) (c.rle x)
  have hb : 4 * (4 - H.card) + 4 * a + z + 7 * b ≤ 2 * k := by
    have h := sum_le_sum hle
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul,
      sum_add_distrib, sum_const, smul_eq_mul] at h
    unfold b
    omega
  have hk : 2 * k ≤ 6 + z + b := by
    have h : (∑ x ∈ L, localDeg G R x) ≤
        ∑ x ∈ L, (4 + if localDeg G R x = 5 then 1 else 0) := by
      refine sum_le_sum fun x _ => ?_
      have := c.rle x
      split <;> omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at h
    unfold b
    omega
  have hb1 : b ≤ 1 := by omega
  have hk5 : k ≤ 5 := by omega
  refine ⟨?_, by omega, hk5⟩
  intro y hy
  by_contra! hy4
  have hy5 : localDeg G R y = 5 := by have := c.rle y; omega
  have hbpos : 0 < b := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hy5⟩⟩
  have hcase : H.card = 4 ∧ b = 1 ∧ a = 0 ∧ (k = 4 ∨ k = 5) := by omega
  have hd7 : G.degree y = 7 := by
    have h := sum_le_sum (s := L.erase y) fun x hx => hle x (mem_erase.mp hx).2
    have h' : (∑ x ∈ L, (4 * localDeg G R x + if localDeg G R x = 5 then 7 else 0)) +
        flipTerm (localDeg G R y) (G.degree y) + 12 ≤
        (∑ x ∈ L, (flipTerm (localDeg G R x) (G.degree x) + 12)) +
          (4 * localDeg G R y + if localDeg G R y = 5 then 7 else 0) := by
      rw [← add_sum_erase _ _ hy, ← add_sum_erase L
        (fun x => flipTerm (localDeg G R x) (G.degree x) + 12) hy]
      omega
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul,
      sum_add_distrib, sum_const, smul_eq_mul, hy5, ite_eq_left rfl, flipTerm] at h'
    have := c.degL hy
    unfold b at hcase
    omega
  have hyR : y ∈ R := by rw [c.low] at hy; exact (mem_sdiff.mp hy).1
  exact c.no_low_five hcase.1 (high_min ha hcase.2.2.1) y hyR hd7 hy5

/-- The first vertex u is chosen in the uncovered part of N(v). Its edge
to v saves one more unit even when two high vertices remain. -/
private theorem seven_neighbors (hr : ∀ x ∈ H, 4 ≤ localDeg G R x)
    (y : V) (hy : y ∈ L) (hd : G.degree y = 7) (hy3 : 3 ≤ localDeg G R y) :
    localDeg G H y + 2 ≤ H.card := by
  let J := G.neighborFinset y ∩ H
  have hj : J ⊆ H := inter_subset_right
  change J.card + 2 ≤ H.card
  rcases J.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he, card_empty]
    have := c.p_range
    omega
  have hxH := hj hx
  have hyx := (G.mem_neighborFinset y x).mp (mem_inter.mp hx).1
  have hdx : G.degree x = 8 := by have := c.edge hyx; have := c.degH hxH; omega
  have hdis := disjoint_neighborFinsets G c.ht hyx
  let T := (G.neighborFinset y ∪ G.neighborFinset x)ᶜ
  have ht : T.card = 5 := by
    unfold T
    rw [card_compl, c.hn, card_union_of_disjoint hdis,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hd, hdx]
  have hyR : y ∈ R := by rw [c.low] at hy; exact (mem_sdiff.mp hy).1
  have hvT : v ∈ T := by
    unfold T
    rw [mem_compl, mem_union, mem_neighborFinset, mem_neighborFinset]
    exact not_or.mpr ⟨fun h => (c.outside hyR).2 h.symm,
      fun h => (c.outside (c.sub hxH)).2 h.symm⟩
  have ha : ∃ u ∈ G.neighborFinset v, u ∈ T := by
    by_contra! hn
    have hs : G.neighborFinset v ⊆ (G.neighborFinset y ∩ G.neighborFinset v) ∪
        (G.neighborFinset x ∩ G.neighborFinset v) := by
      intro u hu
      have hm : u ∈ G.neighborFinset y ∪ G.neighborFinset x :=
        by_contra fun h => hn u hu (mem_compl.mpr h)
      exact mem_union.mpr ((mem_union.mp hm).imp (fun h => mem_inter.mpr ⟨h, hu⟩)
        fun h => mem_inter.mpr ⟨h, hu⟩)
    have h := (card_le_card hs).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree, c.hv] at h
    change 9 ≤ localDeg G (G.neighborFinset v) y + localDeg G (G.neighborFinset v) x at h
    have hres (z : V) (hz : z ∈ R) :
        localDeg G R z + localDeg G (G.neighborFinset v) z = G.degree z := by
      rw [c.res] at hz ⊢
      exact localDeg_residual_add G hz
    have := hres x (c.sub hxH)
    have := hres y hyR
    have := hr x hxH
    omega
  obtain ⟨u, hu, huT⟩ := ha
  have hg : 17 ≤ (G.degree u - 1) / 2 + ∑ z ∈ T.erase u, G.degree z / 2 :=
    greedy_remaining_bound_first G c.bad hdis (indep_neighborFinset G c.ht y)
      (indep_neighborFinset G c.ht x) huT hvT ((G.mem_neighborFinset v u).mp hu).symm
  have hc := c.charge (T.erase u) J (hj.trans (subset_insert _ _))
    (disjoint_compl_left.mono (erase_subset _ _) (inter_subset_left.trans subset_union_left))
  rw [card_erase_of_mem huT, ht] at hc
  have := c.degA hu
  omega

variable {Q U : Finset V} {z a : ℕ}

private theorem q_upper (hQ : Q = L.filter fun x => localDeg G R x = 4)
    {x : V} (hx : x ∈ H) :
    Q.card + localDeg G R x ≤ L.card + k := by
  let I := G.neighborFinset x ∩ R
  have hs : Q ⊆ L := by rw [hQ]; exact filter_subset _ _
  have h := card_union_add_card_inter Q I
  have hu := card_le_card (union_subset hs (c.neighH hx))
  have hg := c.gains (Q ∩ I) (inter_subset_right.trans inter_subset_right)
    ((indep_neighborFinset G c.ht x).mono (coe_subset.mpr
      (inter_subset_right.trans inter_subset_left)))
  have hl := card_nsmul_le_sum (Q ∩ I) (fun y => gain G R y) 1 (fun y hy => by
    have hyQ := (mem_inter.mp hy).1
    have := c.degL (hs hyQ)
    rw [hQ] at hyQ
    rw [gain, (mem_filter.mp hyQ).2]
    omega)
  rw [smul_eq_mul] at hl
  change (Q ∪ I).card ≤ L.card at hu
  change Q.card + I.card ≤ L.card + k
  omega

/-- The four-unit surcharge on Q outside U is useful twice. A degree-nine
high vertex cannot meet U, so it forces many such surcharges at once. -/
private theorem budget (hz : z = (H.filter fun x => localDeg G R x = 5).card)
    (hQ : Q = L.filter fun x => localDeg G R x = 4)
    (hU : U = Q.filter fun x => G.degree x = 7) :
    5 * z + 4 * Q.card + 4 * (Q.card - U.card) ≤ 10 * k ∧
    min (5 * z) (4 * (Q.card + H.card - 5)) ≤ 10 * k - 5 * z - 4 * Q.card := by
  have hq : Q ⊆ L := by rw [hQ]; exact filter_subset _ _
  have hu : U ⊆ Q := by rw [hU]; exact filter_subset _ _
  have hlow : 4 * Q.card + 4 * (Q.card - U.card) ≤
      ∑ x ∈ L, flipTerm (localDeg G R x) (G.degree x) := by
    refine le_trans ?_ (sum_le_sum_of_subset hq)
    have h (x : V) (hx : x ∈ Q) :
        4 + (if G.degree x = 7 then 0 else 4) ≤ flipTerm (localDeg G R x) (G.degree x) := by
      have hd := c.degL (hq hx)
      rw [hQ] at hx
      have h4 := (mem_filter.mp hx).2
      split
      · exact flip_n4_nine_low_four _ _ (localDeg_le_degree G R x) hd h4
      · exact flip_n4_nine_six_four _ _ (localDeg_le_degree G R x) (by omega) h4
    have hs := sum_le_sum h
    have he : (∑ x ∈ Q, if G.degree x = 7 then 0 else 4) + U.card * 4 = Q.card * 4 := by
      rw [hU, ← smul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
      have hi (x : V) : (if G.degree x = 7 then 0 else 4) +
          (if G.degree x = 7 then 4 else 0) = 4 := by split <;> decide
      simp_rw [hi, sum_const, smul_eq_mul]
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hs
    have := card_le_card hu
    omega
  have hhi := c.high_flip
  rw [← hz] at hhi
  have hf := c.sumF
  have hb : 5 * z + 4 * Q.card + 4 * (Q.card - U.card) ≤ 10 * k := by omega
  refine ⟨hb, ?_⟩
  by_cases hex : ∃ x ∈ H, localDeg G R x = 5 ∧ G.degree x = 9
  · obtain ⟨x, hx, hx5, hx9⟩ := hex
    have hd : Disjoint U (G.neighborFinset x ∩ R) := by
      refine disjoint_left.mpr fun y hy hy' => ?_
      have := c.edge ((G.mem_neighborFinset x y).mp (mem_inter.mp hy').1)
      rw [hU] at hy
      have := (mem_filter.mp hy).2
      omega
    have hc := card_le_card (union_subset (hu.trans hq) (c.neighH hx))
    rw [card_union_of_disjoint hd] at hc
    change U.card + localDeg G R x ≤ L.card at hc
    have := c.cardL
    exact (min_le_right _ _).trans (by omega)
  · have h10 : 10 * z ≤ ∑ x ∈ H, flipTerm (localDeg G R x) (G.degree x) := by
      rw [hz, mul_comm, ← smul_eq_mul, ← sum_const]
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (filter_subset _ _))
      intro x hx
      obtain ⟨hxH, hx5⟩ := mem_filter.mp hx
      have hn : G.degree x ≠ 9 := fun e => hex ⟨x, hxH, hx5, e⟩
      exact flip_n4_nine_eight_five _ _ (localDeg_le_degree G R x)
        (by have := c.max x; omega) hx5
    exact (min_le_left _ _).trans (by omega)

omit c in
private theorem candidates {p q k a z : ℕ} (hp : 3 ≤ p ∧ p ≤ 4) (hk : k ≤ 5)
    (ha : 4 * (4 - p) + 4 * a + z ≤ 2 * k) (hz : z ≤ p) (hzk : z ≤ k)
    (hl : 4 + 2 * k + a ≤ q + p + z) (hu : q + p ≤ k + if 0 < z then 5 else 6)
    (hf : 5 * z + 4 * q ≤ 10 * k)
    (he : min (5 * z) (4 * (q + p - 5)) ≤ 10 * k - 5 * z - 4 * q) :
    a = 0 ∧ ((p = 3 ∧ k = 2 ∧ z = 0 ∧ q = 5) ∨
      (p = 4 ∧ k = 0 ∧ z = 0 ∧ q = 0) ∨ (p = 4 ∧ k = 1 ∧ z = 0 ∧ q = 2) ∨
      (p = 4 ∧ k = 1 ∧ z = 1 ∧ q = 1) ∨ (p = 4 ∧ k = 2 ∧ z = 0 ∧ q = 4)) := by
  have ha2 : a ≤ 2 := by omega
  split at hu
  · have hk1 : k ≤ 1 := by omega
    omega
  · have hka : k + a ≤ 2 := by omega
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> omega

private theorem reduce (hz : z = (H.filter fun x => localDeg G R x = 5).card)
    (ha : a = ∑ x ∈ H, (4 - localDeg G R x))
    (hQ : Q = L.filter fun x => localDeg G R x = 4)
    (hU : U = Q.filter fun x => G.degree x = 7) :
    a = 0 ∧ ((H.card = 3 ∧ k = 2 ∧ z = 0 ∧ Q.card = 5) ∨
      (H.card = 4 ∧ k = 0 ∧ z = 0 ∧ Q.card = 0) ∨
      (H.card = 4 ∧ k = 1 ∧ z = 0 ∧ Q.card = 2) ∨
      (H.card = 4 ∧ k = 1 ∧ z = 1 ∧ Q.card = 1) ∨
      (H.card = 4 ∧ k = 2 ∧ z = 0 ∧ Q.card = 4)) := by
  obtain ⟨hlow, hmain, hk⟩ := c.low_bound hz ha
  obtain ⟨hb, he⟩ := c.budget hz hQ hU
  have hp := c.p_range
  have hc := c.cardL
  have hr := c.high_sum hz ha
  refine candidates hp hk hmain (hz.trans_le (card_filter_le _ _)) ?_ ?_ ?_ (by omega) he
  · have h := c.gains H c.sub c.indep
    rw [hz, card_filter]
    refine le_trans (sum_le_sum ?_) h
    intro x _
    have := c.max x
    unfold gain
    split <;> omega
  · have hs : (∑ x ∈ L, localDeg G R x) ≤
        ∑ x ∈ L, (3 + if localDeg G R x = 4 then 1 else 0) := by
      refine sum_le_sum fun x hx => ?_
      have := hlow x hx
      split <;> omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter, ← hQ] at hs
    have := c.sumR
    omega
  · split
    · rename_i h
      rw [hz] at h
      obtain ⟨x, hx⟩ := card_pos.mp h
      obtain ⟨hx, hx5⟩ := mem_filter.mp hx
      have := c.q_upper hQ hx
      omega
    · have hex : ∃ x ∈ H, 4 ≤ localDeg G R x := by
        by_contra! h
        have h3 := sum_le_card_nsmul H (fun x => localDeg G R x) 3
          (fun x hx => Nat.le_of_lt_succ (h x hx))
        rw [smul_eq_mul] at h3
        omega
      obtain ⟨x, hx, hx4⟩ := hex
      have := c.q_upper hQ hx
      omega

private theorem inner_low :
    innerTwice G L + 2 * (∑ x ∈ H, localDeg G R x) = 34 + 2 * k := by
  have h := innerTwice_union G c.disj
  rw [c.part, c.edges, innerTwice_eq_zero G c.indep] at h
  have he : (∑ x ∈ H, localDeg G R x) = ∑ x ∈ H, localDeg G L x := by
    simp_rw [← c.splitDeg, sum_add_distrib]
    rw [← innerTwice, innerTwice_eq_zero G c.indep, zero_add]
  omega

omit c in
/-- If U uses the entire degree sum, all low edges lie inside U. The two
endpoints of one edge then have disjoint neighborhoods of size at least two. -/
private theorem small_support (ht : G.CliqueFree 3) (hs : U ⊆ L)
    (hpos : 0 < U.card) (hsmall : U.card ≤ 3)
    (hdeg : ∀ x ∈ U, 2 ≤ localDeg G L x) (htotal : innerTwice G L ≤ 2 * U.card) :
    False := by
  have h := sum_le_sum hdeg
  rw [sum_const, smul_eq_mul] at h
  rw [innerTwice, ← sum_sdiff hs] at htotal
  have hz : (∑ x ∈ L \ U, localDeg G L x) = 0 := by omega
  have hn (x : V) (hx : x ∈ U) : G.neighborFinset x ∩ L ⊆ U := by
    intro y hy
    obtain ⟨hyx, hyL⟩ := mem_inter.mp hy
    by_contra hyU
    have he := sum_eq_zero_iff.mp hz y (mem_sdiff.mpr ⟨hyL, hyU⟩)
    have ha := (G.mem_neighborFinset x y).mp hyx
    have hp : 0 < localDeg G L y := card_pos.mpr
      ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr ha.symm, hs hx⟩⟩
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  have hx2 := hdeg x hx
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < localDeg G L x by omega)
  have hyU := hn x hx hy
  have hy2 := hdeg y hyU
  have ha := (G.mem_neighborFinset x y).mp (mem_inter.mp hy).1
  have hd := disjoint_neighborFinsets G ht ha
  have hc := card_le_card (union_subset (hn x hx) (hn y hyU))
  rw [card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)] at hc
  change localDeg G L x + localDeg G L y ≤ U.card at hc
  omega

private theorem zero_case (hr : ∀ x ∈ H, 4 ≤ localDeg G R x)
    (hp : H.card = 4) (hk : k = 0) (he : innerTwice G L = 2)
    (hs : (∑ x ∈ L, localDeg G R x) = 18)
    (hl : ∀ x ∈ L, localDeg G R x ≤ 3) : False := by
  have hc : L.card = 6 := by have := c.cardL; omega
  have h3 := (sum_eq_sum_iff_of_le hl).mp (by rw [hs, sum_const, smul_eq_mul, hc])
  have h6 (x : V) (hx : x ∈ L) : 6 ≤ G.degree x := by
    have hxR : x ∈ R := by rw [c.low] at hx; exact (mem_sdiff.mp hx).1
    have h := c.gains {x} (singleton_subset_iff.mpr hxR) (by simp [IsIndepSet])
    rw [sum_singleton, gain, h3 x hx, hk] at h
    omega
  let Z := L.filter fun x => G.degree x = 6
  have hZ : 4 ≤ Z.card := by
    have h : (∑ x ∈ L, 1) ≤
        ∑ x ∈ L, (localDeg G L x + if G.degree x = 6 then 1 else 0) := by
      refine sum_le_sum fun x hx => ?_
      split
      · omega
      · have hd : G.degree x = 7 := by have := c.degL hx; have := h6 x hx; omega
        have hx3 := h3 x hx
        have := c.seven_neighbors hr x hx hd (by omega)
        have := c.splitDeg x
        omega
    rw [sum_const, smul_eq_mul, hc, sum_add_distrib, ← innerTwice, ← card_filter] at h
    unfold Z
    omega
  obtain ⟨Z₄, hsub, hfour⟩ := exists_subset_card_eq hZ
  -- Each shifted gain pays at least one, and the four chosen vertices pay two.
  have hpoint (x : V) (hx : x ∈ R) :
      localDeg G (G.neighborFinset v) x + (if x ∈ Z₄ then 3 else 0) ≤
        localDeg G (G.neighborFinset v) x * twoStepGain G R x := by
    have hres : localDeg G R x + localDeg G (G.neighborFinset v) x = G.degree x := by
      rw [c.res] at hx ⊢
      exact localDeg_residual_add G hx
    split
    · rename_i hz
      obtain ⟨hxL, hx6⟩ := mem_filter.mp (hsub hz)
      have hx3 := h3 x hxL
      rw [twoStepGain, hx3, hx6, show localDeg G (G.neighborFinset v) x = 3 by omega]
    · rw [add_zero]
      apply Nat.le_mul_of_pos_right
      unfold twoStepGain
      rw [← c.part, mem_union] at hx
      rcases hx with hx | hx
      · have := hr x hx
        have := c.max x
        omega
      · have := h3 x hx
        have := c.degL hx
        omega
  have hsum := sum_le_sum hpoint
  have hZR : Z₄ ⊆ R := by
    have hL : L ⊆ R := by rw [c.low]; exact sdiff_subset
    exact hsub.trans ((filter_subset _ _).trans hL)
  rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hZR, sum_const, smul_eq_mul] at hsum
  have hh := c.edges
  rw [c.res, hk] at hh
  have hshift := sum_le_sum fun x hx =>
    neighbor_shift_gain_le G c.ht v 16 0 c.bad hh (a := x) hx
  rw [sum_neighbor_inter, ← c.res] at hshift
  simp only [zero_add] at hshift
  have hdegs : (∑ x ∈ R, localDeg G R x) + (∑ x ∈ R, localDeg G (G.neighborFinset v) x) =
      ∑ x ∈ R, G.degree x := by
    rw [← sum_add_distrib, c.res]
    exact sum_congr rfl fun _ hx => localDeg_residual_add G hx
  rw [← innerTwice] at hdegs
  have hd := sum_degrees_residual G c.ht v
  have hm := twice_card_edges_neighbor G c.ht v
  rw [← c.res, c.hv] at hd
  rw [← c.res] at hm
  have h9 : Z₄.card * 3 ≤ 9 := by omega
  omega

private theorem finish : False := by
  let z := (H.filter fun x => localDeg G R x = 5).card
  let a := ∑ x ∈ H, (4 - localDeg G R x)
  let Q := L.filter fun x => localDeg G R x = 4
  let U := Q.filter fun x => G.degree x = 7
  obtain ⟨ha, cases⟩ := c.reduce (z := z) (a := a) (Q := Q) (U := U) rfl rfl rfl rfl
  have hr := high_min (H := H) (R := R) (G := G) rfl ha
  have hsum := c.high_sum (z := z) (a := a) rfl rfl
  have he := c.inner_low
  have hf := (c.budget (z := z) (Q := Q) (U := U) rfl rfl rfl).1
  have hs : U ⊆ L := (filter_subset _ _).trans (filter_subset _ _)
  have hu (y : V) (hy : y ∈ U) : 6 ≤ localDeg G L y + H.card := by
    obtain ⟨hyQ, hd⟩ := mem_filter.mp hy
    obtain ⟨hyL, hy4⟩ := mem_filter.mp hyQ
    have := c.seven_neighbors hr y hyL hd (by omega)
    have := c.splitDeg y
    omega
  have h2 (y : V) (hy : y ∈ U) : 2 ≤ localDeg G L y := by
    have := hu y hy
    have := c.p_range
    omega
  have htot := (sum_le_sum h2).trans (sum_le_sum_of_subset hs)
  rw [sum_const, smul_eq_mul, ← innerTwice] at htot
  rcases cases with h | h | h | h | h
  · have h3 (y : V) (hy : y ∈ U) : 3 ≤ localDeg G L y := by have := hu y hy; omega
    have htot' := (sum_le_sum h3).trans (sum_le_sum_of_subset hs)
    rw [sum_const, smul_eq_mul, ← innerTwice] at htot'
    omega
  · have := c.sumR
    refine c.zero_case hr h.1 h.2.1 (by omega) (by omega) ?_
    intro x hx
    have hl := (c.low_bound (z := z) (a := a) rfl rfl).1 x hx
    have hn : localDeg G R x ≠ 4 := fun h4 => by
      have hp : 0 < Q.card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, h4⟩⟩
      omega
    omega
  all_goals exact small_support c.ht hs (by omega) (by omega) h2 (by omega)

end Setup

end Nine

theorem no_counterexample_n4_max_nine {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 20) (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16)
    (v : V) (hmax : ∀ x, G.degree x ≤ G.degree v) (hv : G.degree v = 9) : False := by
  obtain ⟨k, hk⟩ := exists_residual_k G ht hbad v
  let R := residual G v
  let H := R.filter fun x => 8 ≤ G.degree x
  have c : Nine.Setup G v R H (R \ H) k :=
    ⟨hn, ht, hbad, hv, fun x => (hmax x).trans hv.le, rfl, rfl, rfl, hk⟩
  exact c.finish

end Erdos23
