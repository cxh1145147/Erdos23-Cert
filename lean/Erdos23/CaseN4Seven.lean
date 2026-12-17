import Erdos23.TwoStepFlip
import Erdos23.GreedyRefined
import Erdos23.WeightedRamsey
import Erdos23.FlipArithmeticN4
import Erdos23.RootProfileN4
import Erdos23.CaseN4Reg78

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

namespace Seven

/- These local notations refer to the three recursive functions in okBool.
The equations below are checked by reduction against the original definitions. -/
local elab "insW7" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Erdos23.RootProfileN4 `Erdos23.insertW)
local elab "eligible7" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Erdos23.RootProfileN4 `Erdos23.eligible)
local elab "checkJ7" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Erdos23.RootProfileN4 `Erdos23.checkJ)

private def fits (x y : ℕ × ℕ) : Bool :=
  Nat.blt 0 y.2 && Nat.ble (x.1 - x.2 + (y.1 - y.2)) 7 &&
    (Nat.blt x.1 8 || Nat.blt y.1 8)

private theorem ins_cons (w a : ℕ) (l : List ℕ) :
    insW7 w (a :: l) = (bif Nat.ble w a then w :: a :: l else a :: insW7 w l) := rfl

private theorem ins_perm (w : ℕ) (l : List ℕ) : (insW7 w l).Perm (w :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    rw [ins_cons, Bool.cond_eq_ite]
    split
    · exact List.Perm.refl _
    · exact (ih.cons a).trans (List.Perm.swap _ _ _)

private theorem ins_sorted (w : ℕ) (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    (insW7 w l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    simp only [ins_cons, Bool.cond_eq_ite, Nat.ble_eq]
    split
    · rename_i hw
      exact List.pairwise_cons.mpr ⟨by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hw
        · exact hw.trans (ha b hb), h⟩
    · rename_i hw
      refine List.pairwise_cons.mpr ⟨?_, ih hl⟩
      intro b hb
      rcases List.mem_cons.mp ((ins_perm w l).mem_iff.mp hb) with rfl | hb
      · omega
      · exact ha b hb

private theorem eligible_cons (x y : ℕ × ℕ) (l : RootProfile) :
    eligible7 7 x (y :: l) = (bif fits x y then insW7 (drWeight y) (eligible7 7 x l)
      else eligible7 7 x l) := rfl

private theorem eligible_spec (x : ℕ × ℕ) (l : RootProfile) :
    (eligible7 7 x l).Pairwise (· ≤ ·) ∧
    (eligible7 7 x l).Perm ((l.filter (fits x)).map drWeight) := by
  induction l with
  | nil => exact ⟨.nil, .nil⟩
  | cons y l ih =>
    rw [eligible_cons, List.filter_cons]
    cases fits x y
    · exact ih
    · exact ⟨ins_sorted _ _ ih.1, (ins_perm _ _).trans (ih.2.cons _)⟩

private theorem fold_spec (a b : List ℕ) (hb : b.Pairwise (· ≤ ·)) :
    (a.foldr insW7 b).Pairwise (· ≤ ·) ∧ (a.foldr insW7 b).Perm (a ++ b) := by
  induction a with
  | nil => exact ⟨hb, .refl _⟩
  | cons x a ih => exact ⟨ins_sorted _ _ ih.1, (ins_perm _ _).trans (ih.2.cons _)⟩

private theorem least_sum {l t : List ℕ} (hs : t.Sublist l) (hl : l.Pairwise (· ≤ ·)) :
    (l.take t.length).sum ≤ t.sum := by
  induction hs with
  | slnil => simp
  | @cons t l a hs ih =>
    obtain ⟨ha, h⟩ := List.pairwise_cons.mp hl
    refine le_trans ?_ (ih h)
    cases t with
    | nil => simp
    | cons b t =>
      have lt : t.length < l.length := hs.length_le
      have le := ha _ (List.getElem_mem lt)
      rw [List.length_cons, List.take_succ_cons, List.take_succ_eq_append_getElem lt,
        List.sum_cons, List.sum_append, List.sum_singleton]
      omega
  | cons_cons a _ ih =>
    rw [List.length_cons, List.take_succ_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add_left (ih (List.pairwise_cons.mp hl).2) _

private theorem map_sub {α β : Type} {a b : List α} (f : α → β) (h : a.Subperm b) :
    (a.map f).Subperm (b.map f) := by
  obtain ⟨l, hp, hs⟩ := h
  exact ⟨_, hp.map f, hs.map f⟩

private theorem c_adj (ht : G.CliqueFree 3) {v : V} (hv : G.degree v = 7)
    {x y : V} (h : G.Adj x y) :
    localDeg G (G.neighborFinset v) x + localDeg G (G.neighborFinset v) y ≤ 7 := by
  unfold localDeg
  rw [← card_union_of_disjoint ((disjoint_neighborFinsets G ht h).mono
    inter_subset_left inter_subset_left)]
  exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans
    ((G.card_neighborFinset_eq_degree v).trans hv).le

private noncomputable def pair (v x : V) := (G.degree x, localDeg G (residual G v) x)

private theorem check_neighbors (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16)
    (hd : ∀ x, G.degree x ≤ 7) {v : V} (hv : G.degree v = 7) {k : ℕ}
    (hh : innerTwice G (residual G v) = 2 * (17 + k))
    (prev l : RootProfile)
    (hp : (prev ++ l).Perm ((residual G v).toList.map (pair G v))) :
    checkJ7 7 k prev l = true := by
  induction l generalizing prev with
  | nil => rfl
  | cons a l ih =>
    have p := List.perm_middle.symm.trans hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (p.mem_iff.mp List.mem_cons_self)
    rw [mem_toList] at hx
    let N := G.neighborFinset x ∩ residual G v
    let f := pair G v
    let ws := (eligible7 7 (f x) prev).foldr insW7 (eligible7 7 (f x) l)
    have hn : (x :: N.toList).Subperm (residual G v).toList := by
      refine List.subperm_of_subset (List.nodup_cons.mpr ⟨?_, nodup_toList N⟩) ?_
      · rw [mem_toList]
        exact fun h => G.notMem_neighborFinset_self x (mem_inter.mp h).1
      · intro y hy
        rw [mem_toList]
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact (mem_inter.mp (mem_toList.mp hy)).2
    have sub : (N.toList.map f).Subperm (prev ++ l) :=
      (List.subperm_cons (f x)).mp (p.subperm_left.mpr (map_sub f hn))
    have he : (N.toList.map f).filter (fits (f x)) = N.toList.map f := by
      apply List.filter_eq_self.mpr
      intro b hb
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hyx, hyr⟩ := mem_inter.mp (mem_toList.mp hy)
      have adj := (G.mem_neighborFinset x y).mp hyx
      have pos : 0 < localDeg G (residual G v) y := card_pos.mpr
        ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr adj.symm, hx⟩⟩
      have hc := c_adj G ht hv adj
      rw [localDeg_neighborFinset_eq_sub G hx, localDeg_neighborFinset_eq_sub G hyr] at hc
      simp only [fits, f, pair, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Bool.or_eq_true]
      exact ⟨⟨pos, hc⟩, .inl (Nat.lt_succ_of_le (hd x))⟩
    obtain ⟨hs, hw⟩ := fold_spec (eligible7 7 (f x) prev) _ (eligible_spec (f x) l).1
    have pw : ws.Perm (((prev ++ l).filter (fits (f x))).map drWeight) := by
      rw [List.filter_append, List.map_append]
      exact hw.trans ((eligible_spec _ _).2.append (eligible_spec _ _).2)
    have sub' := sub.filter (fits (f x))
    rw [he] at sub'
    obtain ⟨t, pt, st⟩ := pw.subperm_left.mpr (map_sub drWeight sub')
    have len : t.length = (f x).2 := by
      rw [pt.length_eq, List.length_map, List.length_map, length_toList]
      rfl
    have sum := least_sum st hs
    rw [len, pt.sum_eq, List.map_map, sum_map_toList] at sum
    have bound := independent_gain_le G ht v 16 k hbad hh N inter_subset_right
      ((indep_neighborFinset G ht x).mono (coe_subset.mpr inter_subset_left))
    change (Nat.ble (f x).2 ws.length && Nat.ble (ws.take (f x).2).sum k &&
      checkJ7 7 k (f x :: prev) l) = true
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Nat.ble_eq.mpr (len ▸ st.length_le), Nat.ble_eq.mpr (sum.trans bound)⟩, ih _ p⟩


private theorem deg_count (hd : ∀ x, G.degree x ≤ 7) (S : Finset V) :
    (∑ x ∈ S, G.degree x) ≤ S.card * 6 + (S.filter fun x => G.degree x = 7).card ∧
    7 * (S.filter fun x => G.degree x = 7).card ≤ ∑ x ∈ S, G.degree x := by
  rw [card_filter, mul_sum]
  constructor
  · rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by have := hd x; split <;> omega
  · exact sum_le_sum fun x _ => by split <;> omega

private theorem six_bound (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 7) {v : V} (hv : G.degree v = 7)
    (x : V) : localDeg G (residual G v) x ≤ 6 := by
  let N := G.neighborFinset x ∩ residual G v
  have hN : G.IsIndepSet ↑N :=
    (indep_neighborFinset G ht x).mono (coe_subset.mpr inter_subset_left)
  have hne (y) (hy : y ∈ N) : y ∉ G.neighborFinset v :=
    fun h => mem_compl.mp (mem_inter.mp hy).2 (mem_insert_of_mem h)
  have hi : G.IsIndepSet ↑(insert v N : Finset V) := by
    rw [coe_insert, ← isClique_compl, isClique_insert, isClique_compl]
    exact ⟨hN, fun y hy h => ⟨h, fun ha => hne y hy ((G.mem_neighborFinset v y).mpr ha)⟩⟩
  have dis : Disjoint (G.neighborFinset v) (insert v N) :=
    disjoint_insert_right.mpr ⟨G.notMem_neighborFinset_self v,
      disjoint_right.mpr (fun y hy => hne y hy)⟩
  have h := greedy_remaining_bound G (c := 3) hbad dis (indep_neighborFinset G ht v) hi
    (fun y _ => by have := hd y; omega)
  have hn' : v ∉ N := fun hy => mem_compl.mp (mem_inter.mp hy).2 (mem_insert_self _ _)
  rw [hn, card_insert_of_notMem hn', card_neighborFinset_eq_degree, hv] at h
  change N.card ≤ 6
  omega

private theorem greedy_seven (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 7) {v : V} (hv : G.degree v = 7)
    {b : ℕ} (hb : b ≤ ((G.neighborFinset v).filter fun a => G.degree a = 7).card) :
    (∀ x ∈ residual G v, min b 2 ≤ localDeg G (G.neighborFinset v) x) ∧
    (∑ x ∈ residual G v, (b - localDeg G (G.neighborFinset v) x) *
      (3 - localDeg G (residual G v) x)) ≤ b := by
  obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq hb
  let A := G.neighborFinset v
  let R := residual G v
  let T (a : V) := (A ∪ G.neighborFinset a)ᶜ
  have sub : B ⊆ A := hB.trans (filter_subset _ _)
  have facts (a) (ha : a ∈ B) : Disjoint A (G.neighborFinset a) ∧ (T a).card = 6 := by
    have h := disjoint_neighborFinsets G ht ((G.mem_neighborFinset v a).mp (sub ha))
    refine ⟨h, ?_⟩
    unfold T A
    rw [card_compl, card_union_of_disjoint h, hn,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hv, (mem_filter.mp (hB ha)).2]
  have outside {x a} (hx : x ∈ R) (ha : a ∉ G.neighborFinset x) : x ∈ T a := by
    refine mem_compl.mpr fun h => ?_
    rcases mem_union.mp h with h | h
    · exact mem_compl.mp hx (mem_insert_of_mem h)
    · exact ha ((G.mem_neighborFinset x a).mpr ((G.mem_neighborFinset a x).mp h).symm)
  constructor
  · intro x hx
    by_cases h : B ⊆ G.neighborFinset x
    · rw [← hcard]
      exact (min_le_left _ _).trans (card_le_card (subset_inter h sub))
    obtain ⟨a, ha, hna⟩ := not_subset.mp h
    have hxT := outside hx hna
    obtain ⟨dis, hc⟩ := facts a ha
    obtain ⟨S, hs⟩ := greedy_extension_min_indep_first G A _ dis (indep_neighborFinset G ht v)
      (indep_neighborFinset G ht a) {x} (singleton_subset_iff.mpr hxT) (by simp [IsIndepSet])
    rw [sum_singleton, sdiff_singleton_eq_erase] at hs
    have upper := sum_le_card_nsmul ((T a).erase x)
      (fun y => min (G.degree y / 2) (G.degree y - localDeg G A y)) 3
      (fun y _ => by have := hd y; omega)
    rw [card_erase_of_mem hxT, hc, smul_eq_mul] at upper
    have := costTwice_lower_bound G hbad S
    unfold T A at *
    omega
  · let w (x : V) := 3 - localDeg G R x
    have save (a) (ha : a ∈ B) : ∑ x ∈ T a, w x ≤ 1 := by
      obtain ⟨dis, hc⟩ := facts a ha
      have low := greedy_residual_min_bound_of_bad G ht v (c := 3) hbad dis
        (indep_neighborFinset G ht a) (fun x _ => by have := hd x; omega)
      have ub : (∑ x ∈ T a, min 3 (min (localDeg G R x) (G.degree x / 2))) +
          (∑ x ∈ T a, w x) ≤ (T a).card • 3 := by
        rw [← sum_add_distrib]
        exact sum_le_card_nsmul _ _ _ fun x _ => by unfold w; omega
      rw [hc, smul_eq_mul] at ub
      exact Nat.le_of_add_le_add_left
        (show 17 + (∑ x ∈ T a, w x) ≤ 17 + 1 from (Nat.add_le_add_right low _).trans ub)
    calc
      _ ≤ ∑ x ∈ R, ∑ a ∈ B, if x ∈ T a then w x else 0 := by
        refine sum_le_sum fun x hx => ?_
        rw [← sum_filter, sum_const, smul_eq_mul]
        apply Nat.mul_le_mul_right
        have hs : B \ G.neighborFinset x ⊆ B.filter (fun a => x ∈ T a) :=
          fun a ha => mem_filter.mpr ⟨(mem_sdiff.mp ha).1, outside hx (mem_sdiff.mp ha).2⟩
        have hi : (B ∩ G.neighborFinset x).card ≤ localDeg G A x :=
          card_le_card (subset_inter inter_subset_right (inter_subset_left.trans sub))
        have := card_sdiff_add_card_inter B (G.neighborFinset x)
        have := card_le_card hs
        change b - localDeg G A x ≤ _
        omega
      _ ≤ B.card • 1 := by
        rw [sum_comm]
        refine sum_le_card_nsmul _ _ _ fun a ha => ?_
        rw [← sum_filter]
        exact le_trans (sum_le_sum_of_subset (fun x hx => (mem_filter.mp hx).2)) (save a ha)
      _ = b := by simp [hcard]


private noncomputable abbrev profile (v : V) :=
  sortedProfileOfFinset (residual G v) (fun x => G.degree x) (localDeg G (residual G v))

private theorem perm (v : V) :
    (profile G v).Perm ((residual G v).toList.map (pair G v)) :=
  (sortedProfileOfFinset_spec (residual G v) (fun x => G.degree x) (localDeg G (residual G v))).2

private theorem mem {v : V} {a : ℕ × ℕ} :
    a ∈ profile G v ↔ ∃ x ∈ residual G v, pair G v x = a := by
  rw [(perm G v).mem_iff, List.mem_map]
  simp only [mem_toList]

private theorem total (v : V) (f : ℕ × ℕ → ℕ) :
    ((profile G v).map f).sum = ∑ x ∈ residual G v, f (pair G v x) := by
  rw [((perm G v).map f).sum_eq, List.map_map, sum_map_toList]
  rfl

private theorem fold_total (v : V) (f : ℕ × ℕ → ℕ) :
    (profile G v).foldl (fun n x => n + f x) 0 = ∑ x ∈ residual G v, f (pair G v x) := by
  rw [← total G, List.sum_eq_foldl, List.foldl_map]

private theorem fold_if (l : RootProfile) (p : ℕ × ℕ → Bool) (f : ℕ × ℕ → ℕ) :
    l.foldl (fun n x => bif p x then n + f x else n) 0 =
      l.foldl (fun n x => n + (bif p x then f x else 0)) 0 := by
  congr 1
  funext n x
  cases p x <;> simp

private theorem count_profile (v : V) (p : ℕ × ℕ → Bool) :
    (profile G v).countP p = ((residual G v).filter fun x => p (pair G v x)).card := by
  have e (l : RootProfile) : l.countP p = (l.map fun x => if p x then 1 else 0).sum := by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.countP_cons, List.map_cons, List.sum_cons, ih, Nat.add_comm]
  rw [e, total, card_filter]

private theorem cap_eq {k : ℕ} (hk : k ≤ 3) : weightedRamseyBound k = flipCap k := by
  unfold weightedRamseyBound flipCap
  split_ifs <;> omega

private theorem large_c (ht : G.CliqueFree 3) {v : V} (hv : G.degree v = 7) {k : ℕ}
    (hh : innerTwice G (residual G v) = 2 * (17 + k)) :
    (∑ x ∈ (residual G v).filter (fun x => 7 < 2 * localDeg G (G.neighborFinset v) x),
      localDeg G (residual G v) x) ≤ 17 + k := by
  let R := residual G v
  let H := R.filter (fun x => 7 < 2 * localDeg G (G.neighborFinset v) x)
  have hi : G.IsIndepSet ↑H := by
    intro x hx y hy _ h
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    have := c_adj G ht hv h
    omega
  have hu : H ∪ (R \ H) = R := by
    rw [union_comm, sdiff_union_of_subset (filter_subset _ _)]
  have h := innerTwice_union G (show Disjoint H (R \ H) from disjoint_sdiff)
  have e : (∑ x ∈ H, localDeg G R x) = innerTwice G H + ∑ x ∈ H, localDeg G (R \ H) x := by
    rw [innerTwice, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [← localDeg_union G disjoint_sdiff, hu]
  rw [hu, hh] at h
  change (∑ x ∈ H, localDeg G R x) ≤ _
  have := innerTwice_eq_zero G hi
  omega

private theorem valid (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 7) {v : V} (hv : G.degree v = 7)
    {k : ℕ} (hh : innerTwice G (residual G v) = 2 * (17 + k)) :
    ValidProfile 7 0 k G.edgeFinset.card (profile G v) := by
  have hc : (residual G v).card = 12 := by rw [card_residual, hn, hv]
  have h8 (a) (ha : a ∈ profile G v) : a.1 ≠ 8 := by
    obtain ⟨x, _, rfl⟩ := (mem G).mp ha
    exact Nat.ne_of_lt (Nat.lt_succ_of_le (hd x))
  have hw := independent_gain_le G ht v 16 k hbad hh
  constructor
  · exact (sortedProfileOfFinset_spec _ _ _).1
  · rw [(perm G v).length_eq, List.length_map, length_toList, hc]
  · rw [count8, List.countP_eq_length_filter, List.filter_eq_nil_iff.mpr
      (fun a ha h => h8 a ha (Nat.beq_eq.mp h))]
    rfl
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := (mem G).mp ha
    exact ⟨hd x, le_min (six_bound G hn ht hbad hd hv x) (localDeg_le_degree G _ x),
      gain_le_of_mem_residual G ht v 16 k hbad hh hx⟩
  · rw [total]
    have := sum_degrees_residual G ht v
    simp only [pair]
    omega
  · rw [total]
    change innerTwice G (residual G v) = _
    omega
  · rw [total]
    have h := neighborhood_flip_bound G ht v 16 k hbad hh
    dsimp only at h
    rw [hc] at h
    exact h
  · rw [total]
    have h := codegree_shift_flip_bound_sum G ht v 16 k hbad hh
    have hm := twice_card_edges_neighbor G ht v
    rw [hv] at h
    refine le_trans (le_of_eq (sum_congr rfl (fun x hx =>
      (codegree_twoStepGain_eq G hx).symm))) (h.trans ?_)
    omega
  · intro hk
    rw [total, ← cap_eq hk]
    exact weighted_ramsey_le G ht _ _ hk hw
  · rw [List.filter_eq_nil_iff.mpr (fun a ha h => h8 a ha (beq_iff_eq.mp h))]
    exact Nat.zero_le _
  · rw [count_profile]
    refine le_trans (card_le_card ?_) (card_double_weight_gt_le_two G ht _ _ hw)
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, Nat.blt_eq.mp (mem_filter.mp hx).2⟩

private theorem ok (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 7) {v : V} (hv : G.degree v = 7)
    {k : ℕ} (hh : innerTwice G (residual G v) = 2 * (17 + k))
    (val : ValidProfile 7 0 k G.edgeFinset.card (profile G v)) :
    okBool 7 k G.edgeFinset.card (profile G v) = true := by
  let b := G.edgeFinset.card - 59 - k
  have hb : b ≤ ((G.neighborFinset v).filter fun a => G.degree a = 7).card := by
    have h := (deg_count G hd (G.neighborFinset v)).1
    rw [card_neighborFinset_eq_degree, hv] at h
    have := twice_card_edges_neighbor G ht v
    unfold b
    omega
  obtain ⟨hmin, hsave⟩ := greedy_seven G hn ht hbad hd hv hb
  have hj := check_neighbors G ht hbad hd hv hh [] (profile G v) (perm G v)
  simp only [okBool, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, val.heavy⟩, ?_⟩, ?_⟩, Or.inr ⟨?_, ?_⟩⟩, hj⟩
  · apply or_iff_not_imp_left.mpr
    intro h
    have ht' := val.weight (by omega)
    rwa [List.sum_eq_foldl, List.foldl_map] at ht'
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := (mem G).mp ha
    apply or_iff_not_imp_left.mpr
    intro h
    rw [fold_total G v drWeight]
    change ¬ 3 < k - gain G (residual G v) x at h
    have he := weighted_sum_le_of_vertex G ht _ _ (independent_gain_le G ht v 16 k hbad hh)
      hx (le_of_not_gt h)
    rw [cap_eq (le_of_not_gt h)] at he
    change (∑ y ∈ residual G v, gain G (residual G v) y) - gain G (residual G v) x - k ≤
      flipCap (k - gain G (residual G v) x)
    omega
  · rw [fold_if, fold_total]
    refine le_trans (le_of_eq (sum_eq_zero (fun x _ => ?_))) (Nat.zero_le _)
    simp only [pair, Bool.cond_eq_ite, Nat.beq_eq, ite_eq_right (show G.degree x ≠ 8 by
      have := hd x; omega)]
  · rw [fold_if, fold_total]
    have h := large_c G ht hv hh
    rw [sum_filter] at h
    refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_)) h
    simp only [pair, Bool.cond_eq_ite, Nat.blt_eq, localDeg_neighborFinset_eq_sub G hx]
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := (mem G).mp ha
    have h := hmin x hx
    rw [localDeg_neighborFinset_eq_sub G hx] at h
    simp only [pair, Bool.cond_eq_ite, Nat.ble_eq]
    unfold b at h
    split <;> omega
  · rw [fold_total G v (fun x => (b - (x.1 - x.2)) * (3 - x.2))]
    refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_)) hsave
    rw [localDeg_neighborFinset_eq_sub G hx]
    rfl


private theorem nonreg (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (v : V) :
    (univ.filter fun x => G.degree x = 7).card ≤ 19 := by
  by_contra! h
  have e : (univ.filter fun x => G.degree x = 7) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hn]; omega)
  exact no_counterexample_n4_seven_regular G hn ht hbad v fun x =>
    (mem_filter.mp (show x ∈ univ.filter fun y => G.degree y = 7 by rw [e]; exact mem_univ _)).2

private theorem arithmetic {k m : ℕ} {z : RootProfile}
    (h : ValidProfile 7 0 k m z) (hu : m + k ≤ 74) (hm : m ≥ 17) :
    58 ≤ m ∧ k ≤ 10 := by
  have hj := h.joint (by decide)
  rw [h.len, h.degrees, h.residual] at hj
  have hf := h.flip
  have hg := h.twoStep
  simp only [show 19 - 7 = 12 by decide, show 7 - 1 = 6 by decide] at hj hf hg
  omega

end Seven

open Seven

/-- The local tests apply to every degree-seven root, including after re-rooting. -/
theorem seven_valid_profile_and_ok (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 7) (v : V) (hv : G.degree v = 7)
    (k : ℕ) (hh : innerTwice G (residual G v) = 2 * (17 + k)) :
    let R := residual G v
    let z := sortedProfileOfFinset R (fun x => G.degree x) (localDeg G R)
    58 ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ 69 ∧ k ≤ 10 ∧
    (∀ x ∈ R, localDeg G R x ≤ 6) ∧
    ValidProfile 7 0 k G.edgeFinset.card z ∧ okBool 7 k G.edgeFinset.card z = true := by
  have val := Seven.valid G hn ht hbad hd hv hh
  have hq := Seven.nonreg G hn ht hbad v
  have hi := (Seven.deg_count G hd univ).1
  rw [card_univ, hn, G.sum_degrees_eq_twice_card_edges] at hi
  have hu := sum_le_card_nsmul (residual G v) (fun x => G.degree x) 7 (fun x _ => hd x)
  rw [card_residual, hn, hv, smul_eq_mul] at hu
  have hs := sum_degrees_residual G ht v
  have he := twice_card_edges_neighbor G ht v
  obtain ⟨lo, hk⟩ := Seven.arithmetic val (by omega) (by omega)
  exact ⟨lo, by omega, hk, fun x _ => Seven.six_bound G hn ht hbad hd hv x, val,
    Seven.ok G hn ht hbad hd hv hh val⟩

namespace Seven

private noncomputable abbrev high := univ.filter fun x => G.degree x = 7
private noncomputable def loss (x : V) := 7 - G.degree x
private noncomputable def charge (v : V) := ∑ x ∈ G.neighborFinset v, loss G x

private theorem count_as (v : V) (p : ℕ × ℕ → Bool) (P : V → Prop) [DecidablePred P]
    (he : ∀ x ∈ residual G v, p (pair G v x) = true ↔ P x) :
    (profile G v).countP p = ((residual G v).filter P).card := by
  rw [count_profile]
  exact congrArg Finset.card (filter_congr he)

private theorem root_counts (ht : G.CliqueFree 3) (hd : ∀ x, G.degree x ≤ 7)
    {v : V} (hv : G.degree v = 7) {k : ℕ}
    (hh : innerTwice G (residual G v) = 2 * (17 + k)) :
    let c := 8 + count7 (profile G v)
    let q := (high G).card
    let t := 66 + k - G.edgeFinset.card
    q ≤ c ∧ c - q ≤ 7 ∧ c - q ≤ t ∧ t ≤ 7 * (c - q) ∧ charge G v = t := by
  have hq := sum_add_sum_compl (G.neighborFinset v)
    (fun x => if G.degree x = 7 then 1 else (0 : ℕ))
  rw [compl_neighborFinset, sum_insert (show v ∉ residual G v by simp [residual]), hv] at hq
  simp only [ite_true, ← card_filter] at hq
  have e : count7 (profile G v) = ((residual G v).filter fun x => G.degree x = 7).card :=
    count_as G v _ _ (fun _ _ => Nat.beq_eq.to_iff)
  have hsum : charge G v + (∑ x ∈ G.neighborFinset v, G.degree x) =
      (G.neighborFinset v).card • 7 := by
    rw [charge, ← sum_add_distrib, ← sum_const]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (hd x)
  have he := twice_card_edges_neighbor G ht v
  have h := deg_count G hd (G.neighborFinset v)
  have hc := card_filter_le (G.neighborFinset v) (fun x => G.degree x = 7)
  rw [card_neighborFinset_eq_degree, hv, smul_eq_mul] at hsum
  rw [card_neighborFinset_eq_degree, hv] at h hc
  dsimp only [high]
  omega

private theorem average (hn : Fintype.card V = 20) (hd : ∀ x, G.degree x ≤ 7)
    {v : V} (hmin : ∀ y ∈ high G, charge G v ≤ charge G y) :
    (high G).card * charge G v ≤
      6 * (140 - 2 * G.edgeFinset.card) - 2 * (120 + (high G).card - 2 * G.edgeFinset.card) := by
  have lower : (high G).card * charge G v ≤ ∑ x, localDeg G (high G) x * loss G x := by
    rw [← sum_neighbor_inter, ← smul_eq_mul, ← sum_const]
    simp only [inter_univ]
    exact sum_le_sum hmin
  have h (x : V) :
      localDeg G (high G) x * loss G x + 2 * (loss G x - 1) ≤ 6 * loss G x := by
    have e : G.degree x = 7 - loss G x := by unfold loss; have := hd x; omega
    rw [mul_comm]
    refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      ((localDeg_le_degree G (high G) x).trans e.le)) _) (deficit_sq_seven _ ?_)
    unfold loss
    omega
  have hsum := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have s₁ : (∑ x, loss G x) + (∑ x, G.degree x) = (univ : Finset V).card • 7 := by
    rw [← sum_add_distrib, ← sum_const]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (hd x)
  have s₂ : (∑ x, (loss G x - 1)) + (univ : Finset V).card • 1 =
      (∑ x, loss G x) + (high G).card := by
    rw [high, card_filter, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold loss; have := hd x; split <;> omega
  rw [G.sum_degrees_eq_twice_card_edges, card_univ, hn, smul_eq_mul] at s₁
  rw [card_univ, hn, smul_eq_mul] at s₂
  omega

end Seven

/-- Minimize the sum of degree deficits on the neighborhood, then classify the root. -/
theorem seven_optimal_root_exists (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 7) (hex : ∃ v, G.degree v = 7) :
    let q := (univ.filter fun x => G.degree x = 7).card
    ∃ v, G.degree v = 7 ∧ innerTwice G (residual G v) = 2 * (17 + 3) ∧
      (G.edgeFinset.card, q, sortedProfileOfFinset (residual G v) (fun x => G.degree x)
        (localDeg G (residual G v))) ∈ opt7Profiles := by
  obtain ⟨u, hu⟩ := hex
  have hp : (high G).Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  obtain ⟨v, hv', hmin⟩ := (high G).exists_min_image (charge G) hp
  have hv := (mem_filter.mp hv').2
  obtain ⟨k, hh⟩ := exists_residual_k G ht hbad v
  obtain ⟨lo, hi, hk, _, val, ok⟩ := seven_valid_profile_and_ok G hn ht hbad hd v hv k hh
  obtain ⟨hc, ha, hl, hu', he⟩ := Seven.root_counts G ht hd hv hh
  have hmq := (Seven.deg_count G hd univ).1
  rw [G.sum_degrees_eq_twice_card_edges, card_univ, hn] at hmq
  have hav := Seven.average G hn hd hmin
  rw [he] at hav
  obtain ⟨rfl, hopt⟩ := d7_opt_root_classified hk lo hi (card_pos.mpr hp)
    (Seven.nonreg G hn ht hbad v) hmq val ok hc ha hl hu' hav
  exact ⟨v, hv, hh, hopt⟩


namespace Seven

private def capacity (m : ℕ) := if m = 67 then 1 else if m = 68 then 2 else 0

private noncomputable def layer (v : V) (i : ℕ) :=
  (residual G v).filter fun x => localDeg G (G.neighborFinset v) x = i

private noncomputable def group (v : V) (i : ℕ) :=
  (residual G v).filter fun x => G.degree x = 7 ∧ localDeg G (residual G v) x = i

private theorem group_count (v : V) (i : ℕ) :
    (profile G v).count (7,i) = (group G v i).card := by
  rw [List.count_eq_countP]
  exact count_as G v _ _ (fun x _ => by simp [pair])

private theorem layer_count (v : V) (i : ℕ) :
    (profile G v).countP (fun a => a.1 - a.2 == i) = (layer G v i).card := by
  exact count_as G v _ _ (fun x hx => by simp [pair, localDeg_neighborFinset_eq_sub G hx])

private theorem reroot (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 7)
    (hp : sevenParams G.edgeFinset.card (high G).card) {y : V} (hy : G.degree y = 7) :
    (∀ z ∈ residual G y, G.degree z = 7 → 2 ≤ localDeg G (residual G y) z) ∧
    (group G y 2).card ≤ capacity G.edgeFinset.card := by
  obtain ⟨k, hh⟩ := exists_residual_k G ht hbad y
  obtain ⟨_, _, hk, _, val, ok⟩ := seven_valid_profile_and_ok G hn ht hbad hd y hy k hh
  obtain ⟨hc, ha, hl, hu, _⟩ := root_counts G ht hd hy hh
  obtain ⟨h, cnt⟩ := d7_arb_root_bounds hk hp val ok hc ha hl hu
  rw [← group_count]
  exact ⟨fun z hz he => (h (pair G y z) ((mem G).mpr ⟨z, hz, rfl⟩) he).1, cnt⟩

private theorem complement (ht : G.CliqueFree 3) {v : V} (hv : G.degree v = 7)
    {x y : V} (hx : x ∈ layer G v 3) (hy : y ∈ group G v 3) (ha : G.Adj x y) :
    G.neighborFinset y ∩ G.neighborFinset v =
      G.neighborFinset v \ (G.neighborFinset x ∩ G.neighborFinset v) := by
  have h := disjoint_neighborFinsets G ht ha
  refine eq_of_subset_of_card_le (fun z hz => mem_sdiff.mpr
    ⟨(mem_inter.mp hz).2, fun hz' => disjoint_left.mp h (mem_inter.mp hz').1
      (mem_inter.mp hz).1⟩) ?_
  rw [card_sdiff_of_subset inter_subset_right, card_neighborFinset_eq_degree, hv]
  obtain ⟨hr, hd, hs⟩ := mem_filter.mp hy
  have hc := localDeg_residual_add G hr
  have := (mem_filter.mp hx).2
  change 7 - localDeg G (G.neighborFinset v) x ≤ localDeg G (G.neighborFinset v) y
  omega

/- A nonempty fiber uses four common neighbors inside A. Its entire
remaining capacity is one vertex, and it consumes one (7,2) entry at y. -/
private theorem fiber (ht : G.CliqueFree 3) {v : V} (hv : G.degree v = 7)
    {y z : V} (hy : y ∈ group G v 3) (hz : z ∈ group G v 3) (hne : z ≠ y)
    (hr : ∀ u ∈ residual G y, G.degree u = 7 → 2 ≤ localDeg G (residual G y) u) :
    ((layer G v 3).filter (fun x => G.Adj x y ∧ G.Adj x z)).card ≤
      if z ∈ group G y 2 then 1 else 0 := by
  let S := (layer G v 3).filter (fun x => G.Adj x y ∧ G.Adj x z)
  rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · change S.card ≤ _
    rw [he, card_empty]
    omega
  obtain ⟨h3, hxy, hxz⟩ := mem_filter.mp hx
  have hzy : z ∈ residual G y := by
    rw [residual, mem_compl, mem_insert, not_or, mem_neighborFinset]
    exact ⟨hne, fun h => ht {x,y,z} (is3Clique_triple_iff.mpr ⟨hxy, hxz, h⟩)⟩
  let B := G.neighborFinset y ∩ G.neighborFinset v
  have eqB : B = G.neighborFinset z ∩ G.neighborFinset v :=
    (complement G ht hv h3 hy hxy).trans (complement G ht hv h3 hz hxz).symm
  have hd : Disjoint B S := by
    refine disjoint_left.mpr fun u hu hs => ?_
    have huR := (mem_filter.mp (mem_filter.mp hs).1).1
    exact mem_compl.mp huR (mem_insert_of_mem (mem_inter.mp hu).2)
  have hs : B ∪ S ⊆ G.neighborFinset z ∩ G.neighborFinset y := by
    apply union_subset
    · exact subset_inter (eqB.subset.trans inter_subset_left) inter_subset_left
    · intro u hu
      obtain ⟨_, huy, huz⟩ := mem_filter.mp hu
      exact mem_inter.mpr ⟨(G.mem_neighborFinset z u).mpr huz.symm,
        (G.mem_neighborFinset y u).mpr huy.symm⟩
  have hle := card_le_card hs
  rw [card_union_of_disjoint hd] at hle
  have hc : B.card = 4 := by
    obtain ⟨hyR, hy7, hy3⟩ := mem_filter.mp hy
    have := localDeg_residual_add G hyR
    change localDeg G (G.neighborFinset v) y = 4
    omega
  change B.card + S.card ≤ localDeg G (G.neighborFinset y) z at hle
  have hz7 := (mem_filter.mp hz).2.1
  have := hr z hzy hz7
  have add := localDeg_residual_add G hzy
  have pos : 0 < S.card := card_pos.mpr ⟨x, hx⟩
  have hm : z ∈ group G y 2 := mem_filter.mpr ⟨hzy, hz7, by omega⟩
  change S.card ≤ _
  rw [ite_eq_left hm]
  omega

private theorem ordered_pairs (x : V) (H : Finset V) :
    localDeg G H x * (localDeg G H x - 1) =
      ∑ y ∈ H, ∑ z ∈ H, if z ≠ y ∧ G.Adj x y ∧ G.Adj x z then 1 else 0 := by
  let S := G.neighborFinset x ∩ H
  calc
    _ = ∑ y ∈ H, if y ∈ G.neighborFinset x then S.card - 1 else 0 := by
      rw [sum_ite_mem, inter_comm, sum_const, smul_eq_mul]
      rfl
    _ = _ := by
      refine sum_congr rfl fun y hy => ?_
      by_cases h : G.Adj x y
      · rw [ite_eq_left ((G.mem_neighborFinset x y).mpr h), ← card_filter]
        have e : H.filter (fun z => z ≠ y ∧ G.Adj x y ∧ G.Adj x z) = S.erase y := by
          ext z
          simp only [S, mem_filter, mem_erase, mem_inter, mem_neighborFinset, h]
          tauto
        rw [e, card_erase_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr h, hy⟩)]
      · simp [mem_neighborFinset, h]

private theorem edges_comm (S T : Finset V) :
    (∑ x ∈ S, localDeg G T x) = ∑ y ∈ T, localDeg G S y := by
  simpa [localDeg] using sum_neighbor_inter G S T (fun _ => 1)

private theorem three_bound (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 7)
    (hp : sevenParams G.edgeFinset.card (high G).card) {v : V} (hv : G.degree v = 7) :
    let H := group G v 3
    let U := layer G v 3
    2 * (∑ y ∈ H, localDeg G U y) ≤ 2 * U.card + H.card * capacity G.edgeFinset.card := by
  intro H U
  have bound : (∑ x ∈ U, localDeg G H x * (localDeg G H x - 1)) ≤
      H.card * capacity G.edgeFinset.card := by
    simp_rw [ordered_pairs]
    rw [sum_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun y hy => ?_
    obtain ⟨hr, hc⟩ := reroot G hn ht hbad hd hp (mem_filter.mp hy).2.1
    rw [sum_comm]
    refine le_trans (b := ∑ z ∈ H, if z ∈ group G y 2 then 1 else 0) ?_ ?_
    · refine sum_le_sum fun z hz => ?_
      by_cases e : z = y
      · simp [e]
      · simp only [e, ne_eq, not_false_eq_true, true_and, ← card_filter]
        exact fiber G ht hv hy hz e hr
    · rw [sum_ite_mem, sum_const, smul_eq_mul, mul_one]
      exact le_trans (card_le_card inter_subset_right) hc
  have h := sum_le_sum (s := U) (fun x _ => choose2_add_one_ge (localDeg G H x))
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at h
  rw [edges_comm]
  omega


/- If x has c = 2, the nonneighbors of x of type (7,4) each cost
one unit of the Ramsey bound. All others of that type occupy slots at x. -/
private def slots (t : ℕ) (a : ℕ × ℕ) : ℕ :=
  if a.1 - a.2 = 2 then min a.2 (a.2 + flipCap (3 - drWeight a) - t) else 0

private theorem slots_bound (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16)
    {v : V} (hh : innerTwice G (residual G v) = 2 * (17 + 3))
    {x : V} (hx : x ∈ layer G v 2) :
    localDeg G (group G v 3) x ≤ slots (group G v 4).card (pair G v x) := by
  let R := residual G v
  let H := group G v 3
  let T := group G v 4
  let N := G.neighborFinset x
  obtain ⟨hxR, h2⟩ := mem_filter.mp hx
  rw [localDeg_neighborFinset_eq_sub G hxR] at h2
  have hxt : x ∉ T := by
    intro h
    obtain ⟨_, h7, h4⟩ := mem_filter.mp h
    omega
  have sub : T \ N ⊆ (R \ (N ∩ R)).erase x := by
    intro y hy
    obtain ⟨hyt, hyn⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨fun e => hxt (e ▸ hyt), mem_sdiff.mpr
      ⟨(mem_filter.mp hyt).1, fun h => hyn (mem_inter.mp h).1⟩⟩
  have hk : 3 - gain G R x ≤ 3 := Nat.sub_le _ _
  have hn := (weighted_nonneighbor_sum_le G ht _ _
    (independent_gain_le G ht v 16 3 hbad hh) hxR hk).2
  have non : (T \ N).card ≤ flipCap (3 - gain G R x) := by
    rw [← cap_eq hk]
    refine le_trans (b := ∑ y ∈ T \ N, gain G R y) ?_
      ((sum_le_sum_of_subset sub).trans hn)
    have e (y) (hy : y ∈ T \ N) : gain G R y = 1 := by
      obtain ⟨_, h7, h4⟩ := mem_filter.mp (mem_sdiff.mp hy).1
      rw [gain, h7, h4]
    rw [sum_congr rfl e, sum_const, smul_eq_mul, mul_one]
  have dis : Disjoint H T := by
    refine disjoint_left.mpr fun y hy ht' => ?_
    have := (mem_filter.mp hy).2.2
    have := (mem_filter.mp ht').2.2
    omega
  have hle : localDeg G H x + localDeg G T x ≤ localDeg G R x := by
    rw [← localDeg_union G dis]
    exact card_le_card (inter_subset_inter (Subset.refl _)
      (union_subset (filter_subset _ _) (filter_subset _ _)))
  have he := card_sdiff_add_card_inter T N
  rw [inter_comm T] at he
  change (T \ N).card + localDeg G T x = T.card at he
  rw [slots, ite_eq_left (show (pair G v x).1 - (pair G v x).2 = 2 from h2)]
  change localDeg G H x ≤ min (localDeg G R x)
    (localDeg G R x + flipCap (3 - gain G R x) - T.card)
  omega

private theorem two_bound (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16)
    {v : V} (hh : innerTwice G (residual G v) = 2 * (17 + 3))
    (hw : ∀ a ∈ profile G v, a.1 - a.2 = 2 → 2 ≤ drWeight a) :
    let H := group G v 3
    (∑ y ∈ H, localDeg G (layer G v 2) y) ≤
      min H.card (((profile G v).map (slots (group G v 4).card)).sum) := by
  intro H
  apply le_min
  · have h (y : V) : localDeg G (layer G v 2) y ≤ 1 := by
      let S := G.neighborFinset y ∩ layer G v 2
      have hi : G.IsIndepSet ↑S :=
        (indep_neighborFinset G ht y).mono (coe_subset.mpr inter_subset_left)
      have low : S.card • 2 ≤ ∑ x ∈ S, gain G (residual G v) x := by
        rw [← sum_const]
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hr, he⟩ := mem_filter.mp (mem_inter.mp hx).2
        rw [localDeg_neighborFinset_eq_sub G hr] at he
        exact hw _ ((mem G).mpr ⟨x, hr, rfl⟩) he
      have h' := low.trans (independent_gain_le G ht v 16 3 hbad hh S
        (inter_subset_right.trans (filter_subset _ _)) hi)
      rw [smul_eq_mul] at h'
      change S.card ≤ 1
      omega
    simpa using sum_le_card_nsmul H _ 1 (fun y _ => h y)
  · rw [edges_comm, total]
    exact le_trans (sum_le_sum fun _ hx => slots_bound G ht hbad hh hx)
      (sum_le_sum_of_subset (filter_subset _ _))

private theorem partition (ht : G.CliqueFree 3) {v : V} (hv : G.degree v = 7)
    (hlo : ∀ a ∈ profile G v, 2 ≤ a.1 - a.2) :
    let H := group G v 3
    3 * H.card = (∑ y ∈ H, localDeg G (layer G v 2) y) +
      ∑ y ∈ H, localDeg G (layer G v 3) y := by
  intro H
  have dis : Disjoint (layer G v 2) (layer G v 3) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hyR, hy7, hy3⟩ := mem_filter.mp hy
  rw [← localDeg_union G dis, ← hy3]
  apply congrArg Finset.card
  refine Subset.antisymm ?_ (inter_subset_inter (Subset.refl _)
    (union_subset (filter_subset _ _) (filter_subset _ _)))
  intro x hx
  obtain ⟨hn, hr⟩ := mem_inter.mp hx
  have h := c_adj G ht hv ((G.mem_neighborFinset y x).mp hn)
  have := localDeg_residual_add G hyR
  have lo : 2 ≤ G.degree x - localDeg G (residual G v) x :=
    hlo _ ((mem G).mpr ⟨x, hr, rfl⟩)
  rw [← localDeg_neighborFinset_eq_sub G hr] at lo
  refine mem_inter.mpr ⟨hn, ?_⟩
  simp only [layer, mem_union, mem_filter, hr, true_and]
  omega

/- Check both q-values for shape A and the six other shapes. The strict
inequality compares twice the demand with twice the two capacity bounds. -/
private def rowTest (row : ℕ × ℕ × RootProfile) : Bool :=
  let z := row.2.2
  let h := z.count (7,3)
  let u := z.countP (fun a => a.1 - a.2 == 3)
  let e := min h (z.map (slots (z.count (7,4)))).sum
  (z.all fun a => decide (2 ≤ a.1 - a.2 ∧ a.1 - a.2 ≤ 4 ∧
    (a.1 - a.2 = 2 → 2 ≤ drWeight a))) &&
    decide (2 * e + 2 * u + h * capacity row.1 < 6 * h)

private theorem rows : opt7Profiles.all rowTest = true := by decide +kernel

private theorem params {m q : ℕ} {z : RootProfile} (h : (m,q,z) ∈ opt7Profiles) :
    sevenParams m q := by
  have cert : opt7Profiles.all (fun r => decide
      ((r.1 = 67 ∧ (r.2.1 = 14 ∨ r.2.1 = 15)) ∨ (r.1 = 68 ∧ r.2.1 = 16) ∨
        (r.1 = 69 ∧ r.2.1 = 18))) = true := by decide +kernel
  unfold sevenParams
  exact of_decide_eq_true (List.all_eq_true.mp cert _ h)

end Seven

/-- The ordered-pair capacity and the gain bound exclude every optimal row. -/
theorem seven_codegree_capacity (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 7) (v : V) (hv : G.degree v = 7)
    (hh : innerTwice G (residual G v) = 2 * (17 + 3))
    (hopt : (G.edgeFinset.card, (univ.filter fun x => G.degree x = 7).card,
      sortedProfileOfFinset (residual G v) (fun x => G.degree x) (localDeg G (residual G v)))
      ∈ opt7Profiles) : False := by
  have h := List.all_eq_true.mp Seven.rows
    (G.edgeFinset.card, (high G).card, profile G v) hopt
  simp only [Seven.rowTest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨htypes, hlt⟩ := h
  rw [Seven.group_count, Seven.group_count, Seven.layer_count] at hlt
  have he := Seven.partition G ht hv (fun a ha => (htypes a ha).1)
  have h₂ := Seven.two_bound G ht hbad hh (fun a ha => (htypes a ha).2.2)
  have h₃ := Seven.three_bound G hn ht hbad hd (Seven.params hopt) hv
  dsimp only at he h₂ h₃
  omega

theorem no_counterexample_n4_max_seven (hn : Fintype.card V = 20)
    (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16) (v : V)
    (hmax : ∀ x, G.degree x ≤ G.degree v) (hv : G.degree v = 7) : False := by
  have hd (x) := (hmax x).trans hv.le
  obtain ⟨u, hu, hh, hopt⟩ := seven_optimal_root_exists G hn ht hbad hd ⟨v, hv⟩
  exact seven_codegree_capacity G hn ht hbad hd u hu hh hopt

end Erdos23

