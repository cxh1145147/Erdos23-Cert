import Erdos23.TwoStepFlip
import Erdos23.GreedyRefined
import Erdos23.FlipArithmeticN4

/-! Boundary maximum-degree exclusions for the `n = 4` case (`D ≤ 5`, `D = 10`, `D ≥ 11`). -/

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Degree at most four is excluded by the half-edges greedy bound and the
`D ≤ 4` flip inequality. -/
theorem no_counterexample_n4_max_le_four (hn : Fintype.card V = 20)
    (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16) (v : V)
    (hmax : ∀ x, G.degree x ≤ G.degree v) (hv : G.degree v ≤ 4) : False := by
  rcases (show G.degree v ≤ 3 ∨ G.degree v = 4 by omega) with hv3 | hv4
  · have hg := greedy_half_edges_bound G (b := 16) hbad (A := ∅) (B := ∅)
      (by simp) (by simp [IsIndepSet]) (by simp [IsIndepSet])
    have hg' : 4 * (16 + 1) + (∑ x : V, G.degree x) ≤ 2 * ∑ x : V, G.degree x := by
      simpa [innerTwice, localDeg] using hg
    have hs := sum_le_card_nsmul univ (fun x => G.degree x) (G.degree v)
      (fun x _ => hmax x)
    rw [card_univ, hn, smul_eq_mul] at hs
    have hs3 : (∑ x : V, G.degree x) ≤ 60 := by
      calc (∑ x : V, G.degree x) ≤ 20 * G.degree v := hs
        _ ≤ 20 * 3 := Nat.mul_le_mul_left 20 hv3
        _ = 60 := by decide
    omega
  · obtain ⟨k, hh⟩ := exists_residual_k G ht hbad v
    let R := residual G v
    have hRcard : R.card = 15 := by
      change (residual G v).card = 15
      rw [card_residual, hn, hv4]
    have hs' : 15 * (innerTwice G R) ≤
        2 * (∑ x ∈ R, flipTerm (localDeg G R x) (G.degree x)) + 33 * R.card := by
      calc 15 * innerTwice G R
          = ∑ x ∈ R, 15 * localDeg G R x := by
              rw [innerTwice, Finset.mul_sum]
        _ ≤ ∑ x ∈ R, (2 * flipTerm (localDeg G R x) (G.degree x) + 33) :=
              sum_le_sum fun x _ => flip_n4_le_four _ _
                (localDeg_le_degree G R x) ((hmax x).trans hv4.le)
        _ = 2 * (∑ x ∈ R, flipTerm (localDeg G R x) (G.degree x)) + ∑ x ∈ R, 33 := by
              rw [sum_add_distrib, Finset.mul_sum]
        _ = 2 * (∑ x ∈ R, flipTerm (localDeg G R x) (G.degree x)) + 33 * R.card := by
              rw [sum_const, smul_eq_mul, mul_comm R.card 33]
    rw [hh, hRcard] at hs'
    have hf := neighborhood_flip_bound G ht v 16 k hbad hh
    have hf' : (∑ x ∈ R, flipTerm (localDeg G R x) (G.degree x)) ≤ 15 * k := by
      simpa [R, flipTerm, gain, hRcard] using hf
    omega

/-- Degree five is excluded by three pointwise flip inequalities and the
total degree sum on the residual. -/
theorem no_counterexample_n4_max_five (hn : Fintype.card V = 20)
    (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16) (v : V)
    (hmax : ∀ x, G.degree x ≤ G.degree v) (hv : G.degree v = 5) : False := by
  obtain ⟨k, hh⟩ := exists_residual_k G ht hbad v
  let R := residual G v
  have hRcard : R.card = 14 := by
    change (residual G v).card = 14
    rw [card_residual, hn, hv]
  have hf := neighborhood_flip_bound G ht v 16 k hbad hh
  have hf' : (∑ x ∈ R, flipTerm (localDeg G R x) (G.degree x)) ≤ 14 * k := by
    simpa [R, flipTerm, gain, hRcard] using hf
  have hle : ∀ x ∈ R, localDeg G R x ≤ G.degree x :=
    fun x _ => localDeg_le_degree G R x
  have hd5 : ∀ x ∈ R, G.degree x ≤ 5 :=
    fun x _ => (hmax x).trans hv.le
  have h1 : 3 * innerTwice G R ≤
      (∑ x ∈ R, flipTerm (localDeg G R x) (G.degree x)) + 6 * R.card := by
    calc 3 * innerTwice G R
        = ∑ x ∈ R, 3 * localDeg G R x := by rw [innerTwice, Finset.mul_sum]
      _ ≤ ∑ x ∈ R, (flipTerm (localDeg G R x) (G.degree x) + 6) :=
            sum_le_sum fun x hx => flip_le_five _ _ (hle x hx) (hd5 x hx)
      _ = (∑ x ∈ R, flipTerm (localDeg G R x) (G.degree x)) + 6 * R.card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  have h2 : 9 * innerTwice G R ≤
      (∑ x ∈ R, flipTerm (localDeg G R x) (G.degree x)) + 24 * R.card := by
    calc 9 * innerTwice G R
        = ∑ x ∈ R, 9 * localDeg G R x := by rw [innerTwice, Finset.mul_sum]
      _ ≤ ∑ x ∈ R, (flipTerm (localDeg G R x) (G.degree x) + 24) :=
            sum_le_sum fun x hx => flip_n4_five_const _ _ (hle x hx) (hd5 x hx)
      _ = (∑ x ∈ R, flipTerm (localDeg G R x) (G.degree x)) + 24 * R.card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  have h3 : 9 * innerTwice G R ≤
      (∑ x ∈ R, flipTerm (localDeg G R x) (G.degree x)) +
        3 * (∑ x ∈ R, G.degree x) + 9 * R.card := by
    calc 9 * innerTwice G R
        = ∑ x ∈ R, 9 * localDeg G R x := by rw [innerTwice, Finset.mul_sum]
      _ ≤ ∑ x ∈ R, (flipTerm (localDeg G R x) (G.degree x) + 3 * G.degree x + 9) :=
            sum_le_sum fun x hx => flip_n4_five_deg _ _ (hle x hx) (hd5 x hx)
      _ = (∑ x ∈ R, flipTerm (localDeg G R x) (G.degree x)) +
            3 * (∑ x ∈ R, G.degree x) + 9 * R.card := by
            rw [sum_add_distrib, sum_add_distrib, Finset.mul_sum, sum_const, smul_eq_mul,
              mul_comm]
  have hsr := sum_degrees_residual G ht v
  have hte := twice_card_edges_neighbor G ht v
  have hA : (∑ a ∈ G.neighborFinset v, G.degree a) ≤ 25 := by
    have hsum := sum_le_card_nsmul (G.neighborFinset v) (fun a => G.degree a) 5
      (fun a _ => (hmax a).trans hv.le)
    rw [smul_eq_mul] at hsum
    have hcard : (G.neighborFinset v).card = 5 := by
      rw [card_neighborFinset_eq_degree, hv]
    rw [hcard] at hsum
    exact hsum
  have hm : G.edgeFinset.card ≤ 42 + k := by omega
  rw [hh] at h1 h2 h3
  rw [hRcard] at h1 h2 h3
  rw [hv] at hsr
  -- Normalize the residual degree sum identity.
  have hS : (∑ x ∈ R, G.degree x) = G.edgeFinset.card + 12 + k := by
    change (∑ x ∈ residual G v, G.degree x) = _
    omega
  rw [hS] at h3
  omega

/-- Degrees at least eleven are excluded by the small-residual Mantel bound. -/
theorem no_counterexample_n4_max_ge_eleven (hn : Fintype.card V = 20)
    (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16) (v : V)
    (_hmax : ∀ x, G.degree x ≤ G.degree v) (hv : 11 ≤ G.degree v) : False := by
  have hr : (residual G v).card ≤ 2 * 4 := by
    rw [card_residual, hn]
    omega
  have h := hasCut_of_small_residual G ht v (n := 4) hr
  have h16 : (4 : ℕ) ^ 2 = 16 := by decide
  rw [h16] at h
  exact hbad h

namespace Ten

/-- Adjacent vertices have disjoint neighborhoods, also after restricting to S. -/
private theorem local_sum (ht : G.CliqueFree 3) (S : Finset V) {x y : V} (h : G.Adj x y) :
    localDeg G S x + localDeg G S y ≤ S.card := by
  have hd := disjoint_neighborFinsets G ht h
  unfold localDeg
  rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

/-- In the residual, an edge with two high-degree endpoints must miss at least
two residual vertices. Otherwise too many of the uncolored vertices lie in N(v). -/
private theorem high_edge (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (v : V) (hv : G.degree v = 10) (hD : ∀ z, G.degree z ≤ 10)
    {x y : V} (hx : x ∈ residual G v) (hy : y ∈ residual G v) (h : G.Adj x y)
    (dx : 8 ≤ G.degree x) (dy : 8 ≤ G.degree y) :
    localDeg G (residual G v) x + localDeg G (residual G v) y ≤ 7 := by
  let A := G.neighborFinset v
  have ha : ∀ a ∈ A, G.degree a ≤ 6 := by
    intro a ham
    have he := (G.mem_neighborFinset v a).mp ham
    have hg := greedy_remaining_bound G (c := 5) hbad (disjoint_neighborFinsets G ht he)
      (indep_neighborFinset G ht v) (indep_neighborFinset G ht a)
      (fun z _ => by have := hD z; omega)
    rw [hn, card_neighborFinset_eq_degree, hv, card_neighborFinset_eq_degree] at hg
    omega
  let U := G.neighborFinset x ∪ G.neighborFinset y
  let T := Uᶜ
  let I := A \ U
  have hi : I ⊆ T := fun _ hz => mem_compl.mpr (mem_sdiff.mp hz).2
  have hd := disjoint_neighborFinsets G ht h
  have hc : T.card = 20 - (G.degree x + G.degree y) := by
    rw [show T = (G.neighborFinset x ∪ G.neighborFinset y)ᶜ from rfl, card_compl, hn,
      card_union_of_disjoint hd, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  obtain ⟨S, hs⟩ := greedy_extension G _ _ hd (indep_neighborFinset G ht x)
    (indep_neighborFinset G ht y)
  have hl : 2 * (16 + 1) ≤ 2 * ∑ z ∈ T, G.degree z / 2 :=
    (costTwice_lower_bound G hbad S).trans hs
  have h₁ := sum_le_card_nsmul I (fun z => G.degree z / 2) 3
    (fun z hz => by have := ha z (mem_sdiff.mp hz).1; omega)
  have h₂ := sum_le_card_nsmul (T \ I) (fun z => G.degree z / 2) 5
    (fun z _ => by have := hD z; omega)
  rw [← sum_sdiff hi] at hl
  rw [smul_eq_mul] at h₁
  rw [smul_eq_mul, card_sdiff_of_subset hi] at h₂
  have hcard := card_le_card hi
  have hI : I.card ≤ 1 ∧ G.degree x + G.degree y = 16 := by omega
  have he : I.card + (localDeg G A x + localDeg G A y) = 10 := by
    have he' := card_sdiff_add_card_inter A U
    rw [inter_comm A U, show U = G.neighborFinset x ∪ G.neighborFinset y from rfl,
      union_inter_distrib_right, card_union_of_disjoint
        (hd.mono inter_subset_left inter_subset_left)] at he'
    exact he'.trans ((G.card_neighborFinset_eq_degree v).trans hv)
  have hxr := localDeg_residual_add G hx
  have hyr := localDeg_residual_add G hy
  unfold A at he
  omega

/-- Precolor J together with v, opposite N(v). Each remaining vertex costs
at most five edges, even when J already contains edges. -/
private theorem precolor (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (v : V) (hv : G.degree v = 10) (hD : ∀ z, G.degree z ≤ 10)
    {J : Finset V} (hj : J ⊆ residual G v) :
    34 ≤ innerTwice G J + 10 * (9 - J.card) := by
  let A := G.neighborFinset v
  have hd : Disjoint A J := disjoint_left.mpr fun _ ha hz =>
    mem_compl.mp (hj hz) (mem_insert_of_mem ha)
  have hvj : v ∉ J := fun hz => mem_compl.mp (hj hz) (mem_insert_self _ _)
  have hz : localDeg G J v = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hd)
  have hd' := disjoint_insert_right.mpr ⟨G.notMem_neighborFinset_self v, hd⟩
  obtain ⟨S, _, _, hs, _⟩ := extend_partial_charged G A A (insert v J) (Subset.refl _) hd'
  have hu := sum_le_card_nsmul (A ∪ insert v J)ᶜ
    (fun z => min (G.degree z / 2) (G.degree z - localDeg G A z)) 5
    (fun z _ => (min_le_left _ _).trans (by have := hD z; omega))
  have hA : A.card = 10 := (G.card_neighborFinset_eq_degree v).trans hv
  rw [smul_eq_mul, card_compl, hn, card_union_of_disjoint hd', hA,
    card_insert_of_notMem hvj] at hu
  rw [innerTwice_eq_zero G (indep_neighborFinset G ht v), innerTwice_insert G hvj, hz] at hs
  have hl := costTwice_lower_bound G hbad S
  omega

/-- With at least seventeen of the twenty possible edges present, a vertex
cannot see two vertices on each side of the bipartition. -/
private theorem cheap_side (ht : G.CliqueFree 3) {X Y : Finset V}
    (hx : X.card = 5) (hy : Y.card = 4) (he : 17 ≤ ∑ x ∈ X, localDeg G Y x) (a : V) :
    min (localDeg G X a) (localDeg G Y a) ≤ 1 := by
  by_contra! h
  have hu := sum_le_card_nsmul X
    (fun x => localDeg G Y x + if x ∈ G.neighborFinset a then 2 else 0) 4 (by
      intro x _
      by_cases hm : x ∈ G.neighborFinset a
      · rw [ite_eq_left hm]
        have := local_sum G ht Y ((G.mem_neighborFinset a x).mp hm)
        omega
      · rw [ite_eq_right hm, add_zero, ← hy]
        exact card_le_card inter_subset_right)
  rw [sum_add_distrib, sum_ite_mem, inter_comm X, sum_const, smul_eq_mul, smul_eq_mul, hx] at hu
  unfold localDeg at *
  omega

/-- Five independent vertices force a bipartition. If the other four contained
an edge, precoloring both endpoints with the five would cost at most six edges,
leaving just two vertices to color greedily. -/
private theorem indep_bound (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (v : V) (hv : G.degree v = 10) (hD : ∀ z, G.degree z ≤ 10)
    {X : Finset V} (hx : X ⊆ residual G v) (hi : G.IsIndepSet ↑X) : X.card ≤ 4 := by
  by_contra! h
  have hpre := precolor G hn ht hbad v hv hD hx
  rw [innerTwice_eq_zero G hi] at hpre
  have hX : X.card = 5 := by omega
  let Y := residual G v \ X
  have hY : Y.card = 4 := by
    unfold Y
    rw [card_sdiff_of_subset hx, card_residual, hn, hv, hX]
  have hj : G.IsIndepSet ↑Y := by
    intro x hxY y hyY hne hxy
    obtain ⟨hxR, hxn⟩ := mem_sdiff.mp hxY
    obtain ⟨hyR, hyn⟩ := mem_sdiff.mp hyY
    have hs := insert_subset hxR (insert_subset hyR hx)
    have hxi : x ∉ insert y X := by simp [hne, hxn]
    have hu := precolor G hn ht hbad v hv hD hs
    rw [innerTwice_insert G hxi, innerTwice_insert G hyn, innerTwice_eq_zero G hi,
      card_insert_of_notMem hxi, card_insert_of_notMem hyn, hX] at hu
    have he := local_sum G ht X hxy
    have hle : localDeg G (insert y X) x ≤ localDeg G X x + 1 := by
      unfold localDeg
      refine (card_le_card (show G.neighborFinset x ∩ insert y X ⊆
        insert y (G.neighborFinset x ∩ X) from ?_)).trans (card_insert_le _ _)
      intro z hz
      simp only [mem_inter, mem_insert] at hz ⊢
      tauto
    omega
  have hd : Disjoint X Y := disjoint_sdiff
  have hp : X ∪ Y = residual G v := by rw [union_comm, sdiff_union_of_subset hx]
  have he : 17 ≤ ∑ x ∈ X, localDeg G Y x := by
    have hl := costTwice_lower_bound G hbad (G.neighborFinset v)
    rw [costTwice_neighborFinset G ht, ← hp, innerTwice_union G hd,
      innerTwice_eq_zero G hi, innerTwice_eq_zero G hj] at hl
    omega
  -- Color N(v) independently, then color v last.
  let A := G.neighborFinset v
  have hc : (X ∪ Y)ᶜ = insert v A := by rw [hp, residual, compl_compl]
  have ha : A ⊆ (X ∪ Y)ᶜ := by rw [hc]; exact subset_insert _ _
  obtain ⟨S, hs⟩ := greedy_extension_min_indep_first G X Y hd hi hj A ha
    (indep_neighborFinset G ht v)
  have hr : (X ∪ Y)ᶜ \ A = {v} := by
    rw [hc]
    ext z
    by_cases hz : z = v
    · simp [hz, A, G.notMem_neighborFinset_self]
    · simp [hz]
  have hu := sum_le_card_nsmul A (fun a => min (localDeg G X a) (localDeg G Y a)) 1
    (fun a _ => cheap_side G ht hX hY he a)
  have hA : A.card = 10 := (G.card_neighborFinset_eq_degree v).trans hv
  rw [smul_eq_mul, hA] at hu
  rw [hr, sum_singleton, hv] at hs
  have hl := costTwice_lower_bound G hbad S
  omega

/-- Every residual degree-four vertex either contributes at least four to
the weighted flip sum or has total degree at least eight. -/
private theorem flip_charge (r d : ℕ) (hr : r ≤ 4) :
    4 * r ≤ r * (2 * r - d) + (if r = 4 ∧ 8 ≤ d then 4 else 0) + 12 := by
  by_cases h : r = 4
  · subst r
    split <;> omega
  · omega

end Ten

/-- For maximum degree ten, the residual has no independent five-set.
Consequently its degrees are at most four, and the high-degree vertices
of residual degree four form an independent set too small for the flip bound. -/
theorem no_counterexample_n4_max_ten (hn : Fintype.card V = 20)
    (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16) (v : V)
    (hmax : ∀ x, G.degree x ≤ G.degree v) (hv : G.degree v = 10) : False := by
  let R := residual G v
  have hR : R.card = 9 := by unfold R; rw [card_residual, hn, hv]
  have hD : ∀ z, G.degree z ≤ 10 := fun z => (hmax z).trans hv.le
  have hr (x : V) : localDeg G R x ≤ 4 :=
    Ten.indep_bound G hn ht hbad v hv hD (X := G.neighborFinset x ∩ R)
      inter_subset_right ((indep_neighborFinset G ht x).mono (coe_subset.mpr inter_subset_left))
  let H := R.filter fun x => localDeg G R x = 4 ∧ 8 ≤ G.degree x
  have hi : G.IsIndepSet ↑H := by
    intro x hx y hy _ hxy
    obtain ⟨hxR, hrx, dx⟩ := mem_filter.mp hx
    obtain ⟨hyR, hry, dy⟩ := mem_filter.mp hy
    have he : localDeg G R x + localDeg G R y ≤ 7 :=
      Ten.high_edge G hn ht hbad v hv hD hxR hyR hxy dx dy
    omega
  have hH : H.card ≤ 4 := Ten.indep_bound G hn ht hbad v hv hD (filter_subset _ _) hi
  obtain ⟨k, hh⟩ := exists_residual_k G ht hbad v
  have hf : (∑ x ∈ R, localDeg G R x * gain G R x) ≤ R.card * k :=
    neighborhood_flip_bound G ht v 16 k hbad hh
  have hu : innerTwice G R ≤ R.card • 4 :=
    sum_le_card_nsmul R (localDeg G R) 4 (fun x _ => hr x)
  have hs := sum_le_sum (s := R) fun x _ => Ten.flip_charge _ (G.degree x) (hr x)
  rw [← mul_sum, ← innerTwice, sum_add_distrib, sum_add_distrib, ← sum_filter,
    sum_const, smul_eq_mul, sum_const, smul_eq_mul] at hs
  change 4 * innerTwice G R ≤ (∑ x ∈ R, localDeg G R x * gain G R x) +
    H.card * 4 + R.card * 12 at hs
  rw [hR] at hf hs
  rw [hR, smul_eq_mul] at hu
  change innerTwice G R = 2 * (16 + 1 + k) at hh
  omega

end Erdos23
