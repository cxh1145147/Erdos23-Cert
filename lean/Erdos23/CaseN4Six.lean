import Erdos23.TwoStepFlip
import Erdos23.WeightedRamsey
import Erdos23.FlipArithmeticN4

/-! The maximum-degree six branch on twenty vertices. -/

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

namespace Six

variable {V : Type} [Fintype V] (G : SimpleGraph V)
  (hn : Fintype.card V = 20) (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16)
  (hD : ∀ x, G.degree x ≤ 6)

include hn ht hbad hD in
private theorem edge_range (v : V) (hv : G.degree v = 6) :
    54 ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ 60 := by
  obtain ⟨k, hh⟩ := exists_residual_k G ht hbad v
  have hc : (residual G v).card = 13 := by rw [card_residual, hn, hv]
  have hf : (∑ x ∈ residual G v, flipTerm (localDeg G (residual G v) x) (G.degree x)) ≤
      (residual G v).card * k := neighborhood_flip_bound G ht v 16 k hbad hh
  rw [hc] at hf
  have hs := sum_le_sum (s := residual G v) fun x _ =>
    flip_n4_six _ _ (localDeg_le_degree G (residual G v) x) (hD x)
  rw [← mul_sum, ← innerTwice, sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_const, smul_eq_mul, hc] at hs
  have hm := sum_le_card_nsmul univ (fun x => G.degree x) 6 (fun x _ => hD x)
  rw [sum_degrees_eq_twice_card_edges, smul_eq_mul, card_univ, hn] at hm
  have := sum_degrees_residual G ht v
  omega

include hn hD in
private theorem deficit_sum :
    (∑ x, (6 - G.degree x)) + 2 * G.edgeFinset.card = 120 := by
  rw [← sum_degrees_eq_twice_card_edges, ← sum_add_distrib]
  simp_rw [Nat.sub_add_cancel (hD _)]
  rw [sum_const, smul_eq_mul, card_univ, hn]

private theorem average_bound {m q : ℕ} (hm : 54 ≤ m) (hm' : m ≤ 60)
    (hq : 2 * m ≤ 100 + q) (ha : q * (61 - m) ≤ 5 * (120 - 2 * m)) :
    m = 54 ∧ q = 8 := by
  rcases (show m = 54 ∨ m = 55 ∨ m = 56 ∨ m = 57 ∨ m = 58 ∨ m = 59 ∨ m = 60 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

include hn ht hbad hD in
/-- Count the deficits seen by all degree-six roots. At the tight endpoint
every vertex outside P has degree five. -/
private theorem choose_root (v : V) (hv : G.degree v = 6)
    (hm : 54 ≤ G.edgeFinset.card) (hm' : G.edgeFinset.card ≤ 60) :
    ∃ u k, G.degree u = 6 ∧ innerTwice G (residual G u) = 2 * (17 + k) ∧ k ≤ 7 := by
  let P := univ.filter fun x => G.degree x = 6
  let ε := fun x => 6 - G.degree x
  have hε : (∑ x, ε x) + 2 * G.edgeFinset.card = 120 := deficit_sum G hn hD
  have hle (x : V) (_ : x ∈ univ) :
      G.degree x ≤ 5 + (if G.degree x = 6 then 1 else 0) := by
    have := hD x
    split <;> omega
  have hq := sum_le_sum hle
  rw [sum_degrees_eq_twice_card_edges, sum_add_distrib, sum_const, smul_eq_mul,
    card_univ, hn, ← card_filter] at hq
  change 2 * G.edgeFinset.card ≤ 20 * 5 + P.card at hq
  by_contra! h
  have hl (u : V) (hu : u ∈ P) :
      61 - G.edgeFinset.card ≤ ∑ x ∈ G.neighborFinset u, ε x := by
    have du := (mem_filter.mp hu).2
    obtain ⟨k, hk⟩ := exists_residual_k G ht hbad u
    have := h u k du hk
    have he := twice_card_edges_neighbor G ht u
    have hd : (∑ x ∈ G.neighborFinset u, ε x) + (∑ x ∈ G.neighborFinset u, G.degree x) = 36 := by
      rw [← sum_add_distrib]
      simp_rw [ε, Nat.sub_add_cancel (hD _)]
      rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, du]
    omega
  have ha := sum_le_sum hl
  rw [sum_const, smul_eq_mul] at ha
  have he := sum_neighbor_inter G P univ ε
  simp only [inter_univ] at he
  rw [he] at ha
  have hb : (∑ x, localDeg G P x * ε x) ≤ 5 * ∑ x, ε x := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : G.degree x = 6
    · simp [ε, hx]
    exact Nat.mul_le_mul_right _ ((localDeg_le_degree G P x).trans (by have := hD x; omega))
  obtain ⟨hm54, hp⟩ := average_bound hm hm' hq (by
    rw [show 120 - 2 * G.edgeFinset.card = ∑ x, ε x by omega]
    exact ha.trans hb)
  have hall := (sum_eq_sum_iff_of_le hle).mp (by
    rw [sum_degrees_eq_twice_card_edges, sum_add_distrib, sum_const, smul_eq_mul,
      card_univ, hn, ← card_filter, hm54, show (univ.filter fun x => G.degree x = 6).card = 8 from hp])
  have hu := sum_le_card_nsmul (G.neighborFinset v) (fun x => ε x) 1 (fun x _ => by
    have := hall x (mem_univ _)
    unfold ε
    omega)
  rw [smul_eq_mul, card_neighborFinset_eq_degree, hv] at hu
  have := hl v (mem_filter.mpr ⟨mem_univ _, hv⟩)
  omega

/- A halfweight bound inherited from the independent-set flip inequality. -/
omit [Fintype V] in
private theorem half_bound {R : Finset V} {w s : V → ℕ} {k b : ℕ}
    (hw : ∀ I ⊆ R, G.IsIndepSet ↑I → ∑ x ∈ I, w x ≤ k)
    (hs : ∀ x ∈ R, 2 * s x ≤ w x) (hb : k ≤ 2 * b + 1) :
    ∀ I ⊆ R, G.IsIndepSet ↑I → ∑ x ∈ I, s x ≤ b := by
  intro I hi hind
  have h := (sum_le_sum fun x hx => hs x (hi hx)).trans (hw I hi hind)
  rw [← mul_sum] at h
  omega

include ht hbad hD in
private theorem exclude_five (u : V) (hu : G.degree u = 6) (hm : 54 ≤ G.edgeFinset.card)
    (hc : (residual G u).card = 13) (hh : innerTwice G (residual G u) = 2 * (17 + 5))
    (hw : ∀ I ⊆ residual G u, G.IsIndepSet ↑I → ∑ x ∈ I, gain G (residual G u) x ≤ 5)
    (hl : 14 ≤ ∑ x ∈ residual G u, gain G (residual G u) x) : False := by
  set R := residual G u with hR
  let s := fun x => localDeg G R x - 3
  have hs (x : V) (_ : x ∈ R) : 2 * s x ≤ gain G R x := by
    have := hD x
    unfold s gain
    omega
  have hi := half_bound G hw hs (b := 2) (by decide)
  have hsum : (∑ x ∈ R, s x) = 5 := by
    have h := weighted_ramsey_two G ht R s hi
    have hr : (∑ x ∈ R, localDeg G R x) ≤ ∑ x ∈ R, (s x + 3) :=
      sum_le_sum fun x _ => by unfold s; omega
    rw [← innerTwice, sum_add_distrib, sum_const, smul_eq_mul, hc] at hr
    omega
  have hr := (sum_eq_sum_iff_of_le (s := R) (f := localDeg G R) (g := fun x => s x + 3)
    (fun x _ => by unfold s; omega)).mp (by
      rw [← innerTwice, sum_add_distrib, sum_const, smul_eq_mul, hc, hsum, hh])
  have hp (x : V) (hx : x ∈ R) : G.degree x ≤ 2 * localDeg G R x := by
    have := hr x hx
    have := hD x
    omega
  let B := R.filter fun x => localDeg G R x = 4
  have hB : B.card = 5 := by
    rw [← hsum, card_filter]
    refine sum_congr rfl fun x hx => ?_
    have h1 := weighted_k5_halfweight_le_one G ht R s hi hsum x hx
    have := hr x hx
    split <;> omega
  have hcw (x : V) (hx : x ∈ B) :
      3 ≤ localDeg G (G.neighborFinset u) x * gain G R x := by
    obtain ⟨hxR, hx4⟩ := mem_filter.mp hx
    have hd := hD x
    have hg : gain G R x = 8 - G.degree x := by rw [gain, hx4]
    have hg5 := gain_le_of_mem_residual G ht u 16 5 hbad hh hxR
    change gain G R x ≤ 5 at hg5
    have hg3 : gain G R x ≤ 3 := by
      by_contra! hn
      have h := weighted_sum_le_of_vertex G ht R _ hw hxR (by omega)
      unfold weightedRamseyBound at h
      split_ifs at h <;> omega
    have hc' := localDeg_residual_add G hxR
    rw [← hR] at hc'
    rcases (show G.degree x = 5 ∨ G.degree x = 6 by omega) with h | h
    · rw [hg, h, show localDeg G (G.neighborFinset u) x = 1 by omega]
    · rw [hg, h, show localDeg G (G.neighborFinset u) x = 2 by omega]
      decide
  have h15 := (sum_le_sum hcw).trans (sum_le_sum_of_subset (show B ⊆ R from filter_subset _ _))
  rw [sum_const, smul_eq_mul, hB] at h15
  have h := codegree_gain_bound_of_nonneg G ht u 16 5 hbad hh hp
  rw [hu, ← hR] at h
  have he := twice_card_edges_neighbor G ht u
  rw [← hR] at he
  omega

include hn ht hbad hD in
private theorem exclude_six (u : V) (hu : G.degree u = 6)
    (hc : (residual G u).card = 13) (hh : innerTwice G (residual G u) = 2 * (17 + 6))
    (hm : G.edgeFinset.card ≤ 59)
    (hw : ∀ I ⊆ residual G u, G.IsIndepSet ↑I → ∑ x ∈ I, gain G (residual G u) x ≤ 6)
    (hl : 75 ≤ G.edgeFinset.card + ∑ x ∈ residual G u, gain G (residual G u) x) : False := by
  set R := residual G u with hR
  let s := fun x => gain G R x / 2
  have hs (x : V) (_ : x ∈ R) : 2 * s x ≤ gain G R x := by unfold s; omega
  have hi := half_bound G hw hs (b := 3) (by decide)
  have h8 := weighted_ramsey_three G ht R s hi
  have hr (x : V) (_ : x ∈ R) : localDeg G R x ≤ s x + 3 := by
    have := hD x
    unfold s gain
    omega
  have h7 : 7 ≤ ∑ x ∈ R, s x := by
    have h := sum_le_sum hr
    rw [← innerTwice, sum_add_distrib, sum_const, smul_eq_mul, hc] at h
    omega
  -- Both equalities give a pointwise statement, but for different sums.
  have hpoint : ∀ x ∈ R, G.degree x ≤ 2 * localDeg G R x ∧
      (0 < gain G R x → 1 ≤ localDeg G (G.neighborFinset u) x) := by
    rcases (show (∑ x ∈ R, s x) = 7 ∨ (∑ x ∈ R, s x) = 8 by omega) with h | h
    · have he := (sum_eq_sum_iff_of_le hr).mp (by
        rw [← innerTwice, sum_add_distrib, sum_const, smul_eq_mul, hc, h, hh])
      intro x hx
      have hx' := he x hx
      have hd := hD x
      have h2 := halfweight_multiplicity_le_two G ht R s hi h7 x hx
      have hev := positive_halfweight_even G ht R _ s hs hw h7 x hx
      have hc' := localDeg_residual_add G (v := u) hx
      rw [← hR] at hc'
      unfold s at hx' h2 hev
      unfold gain at hx' h2 hev ⊢
      omega
    · have he := even_weight_of_eight G ht R _ s hs hw h
      have h16 : (∑ x ∈ R, gain G R x) = 16 := by
        rw [sum_congr rfl he, ← mul_sum, h]
        decide
      have hm59 : G.edgeFinset.card = 59 := by omega
      have hd := sum_degrees_residual G ht u
      rw [← hR] at hd
      have hle (x : V) (_ : x ∈ R) :
          2 * localDeg G R x ≤ G.degree x + gain G R x := by unfold gain; omega
      have heq := (sum_eq_sum_iff_of_le hle).mp (by
        rw [← mul_sum, ← innerTwice, sum_add_distrib]
        omega)
      intro x hx
      have hx' := heq x hx
      have h1 := halfweight_multiplicity_le_one G ht R s hi h.ge x hx
      have hd4 := single_le_sum (f := fun y => 6 - G.degree y)
        (fun _ _ => Nat.zero_le _) (mem_univ x)
      have := deficit_sum G hn hD
      have hc' := localDeg_residual_add G (v := u) hx
      rw [← hR] at hc'
      unfold s at h1
      omega
  have hp := codegree_gain_bound_of_nonneg G ht u 16 6 hbad hh (fun x hx => (hpoint x hx).1)
  have he := twice_card_edges_neighbor G ht u
  rw [← hR, hu] at hp
  rw [← hR] at he
  have hwc : (∑ x ∈ R, gain G R x) ≤
      ∑ x ∈ R, localDeg G (G.neighborFinset u) x * gain G R x := by
    refine sum_le_sum fun x hx => ?_
    rcases Nat.eq_zero_or_pos (gain G R x) with hz | hz
    · simp [hz]
    exact Nat.le_mul_of_pos_left _ ((hpoint x hx).2 hz)
  omega

include hn ht hbad hD in
private theorem small_root (u : V) (hu : G.degree u = 6) (hm : 54 ≤ G.edgeFinset.card)
    (k : ℕ) (hh : innerTwice G (residual G u) = 2 * (17 + k)) (hk : k ≤ 7) : False := by
  have hc : (residual G u).card = 13 := by rw [card_residual, hn, hu]
  have hw := independent_gain_le G ht u 16 k hbad hh
  have he := twice_card_edges_neighbor G ht u
  have hd := sum_degrees_residual G ht u
  have ha := sum_le_card_nsmul (G.neighborFinset u) (fun x => G.degree x) 6 (fun x _ => hD x)
  rw [smul_eq_mul, card_neighborFinset_eq_degree, hu] at ha
  have hm' : G.edgeFinset.card ≤ 53 + k := by omega
  set R := residual G u
  have hl : 57 + 3 * k ≤ G.edgeFinset.card + ∑ x ∈ R, gain G R x := by
    have h : (∑ x ∈ R, 2 * localDeg G R x) ≤ ∑ x ∈ R, (G.degree x + gain G R x) :=
      sum_le_sum fun x _ => by unfold gain; omega
    rw [← mul_sum, ← innerTwice, sum_add_distrib] at h
    omega
  have hW : 4 + 2 * k ≤ ∑ x ∈ R, gain G R x := by omega
  rcases (show k ≤ 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with h | rfl | rfl | rfl | rfl
  · have h' := weighted_ramsey_le G ht R _ h hw
    unfold weightedRamseyBound at h'
    split_ifs at h' <;> omega
  · apply weighted_k4_impossible G ht R _ hw hW
    by_contra! h
    have hr := sum_le_card_nsmul R (fun x => localDeg G R x) 3 (fun x hx => by
      have hg := h x hx
      have := hD x
      unfold gain at hg
      omega)
    rw [← innerTwice, smul_eq_mul, hc] at hr
    omega
  · exact exclude_five G ht hbad hD u hu hm hc hh hw hW
  · exact exclude_six G hn ht hbad hD u hu hc hh hm' hw hl
  · let s := fun x => localDeg G R x - 3
    have hs (x : V) (_ : x ∈ R) : 2 * s x ≤ gain G R x := by
      have := hD x
      unfold s gain
      omega
    have h8 := weighted_ramsey_three G ht R s (half_bound G hw hs (by decide))
    have hr : (∑ x ∈ R, localDeg G R x) ≤ ∑ x ∈ R, (s x + 3) :=
      sum_le_sum fun x _ => by unfold s; omega
    rw [← innerTwice, sum_add_distrib, sum_const, smul_eq_mul, hc] at hr
    omega

end Six

theorem no_counterexample_n4_max_six {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 20) (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16)
    (v : V) (hmax : ∀ x, G.degree x ≤ G.degree v) (hv : G.degree v = 6) : False := by
  have hD (x : V) := (hmax x).trans hv.le
  obtain ⟨hm, hm'⟩ := Six.edge_range G hn ht hbad hD v hv
  obtain ⟨u, k, hu, hh, hk⟩ := Six.choose_root G hn ht hbad hD v hv hm hm'
  exact Six.small_root G hn ht hbad hD u hu hm k hh hk

end Erdos23
