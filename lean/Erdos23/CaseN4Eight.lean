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

namespace Eight

private noncomputable def P := univ.filter fun x => G.degree x = 8
private noncomputable def Q := univ.filter fun x => G.degree x = 7
private noncomputable def H (v : V) := residual G v ∩ P G
private noncomputable def L (v : V) := residual G v \ P G
private noncomputable def u := localDeg G (Q G)

@[simp] private theorem mp8 {x : V} : x ∈ P G ↔ G.degree x = 8 := by simp [P]
@[simp] private theorem mq7 {x : V} : x ∈ Q G ↔ G.degree x = 7 := by simp [Q]

private theorem apart {S : Finset V} (hi : G.IsIndepSet ↑S) {x : V} (hx : x ∈ S) :
    Disjoint (G.neighborFinset x) S := by
  refine disjoint_left.mpr fun y hy hy' => ?_
  have h := (G.mem_neighborFinset x y).mp hy
  exact hi hx hy' h.ne h

private theorem high_eq (hi : G.IsIndepSet ↑(P G)) {v : V} (hv : v ∈ P G) :
    H G v = (P G).erase v := by
  ext x
  simp only [H, residual, mem_inter, mem_compl, mem_insert, mem_erase]
  exact ⟨fun h => ⟨fun e => h.1 (.inl e), h.2⟩, fun h =>
    ⟨not_or.mpr ⟨h.1, disjoint_right.mp (apart G hi hv) h.2⟩, h.2⟩⟩

private theorem low_eq {v : V} (hv : v ∈ P G) :
    L G v = (G.neighborFinset v ∪ P G)ᶜ := by
  ext x
  simp only [L, residual, mem_sdiff, mem_compl, mem_insert, mem_union]
  grind

private theorem edges_comm (S T : Finset V) :
    (∑ x ∈ S, localDeg G T x) = ∑ y ∈ T, localDeg G S y := by
  simpa [localDeg] using sum_neighbor_inter G S T (fun _ => 1)

omit [Fintype V] in
private theorem rows_filter {α : Type} {z : List α} {S : Finset V} {f : V → α}
    (h : z.Perm (S.toList.map f)) (b : α → Bool) {T : Finset V}
    (e : ∀ x, x ∈ T ↔ x ∈ S ∧ b (f x) = true) :
    (z.filter b).Perm (T.toList.map f) := by
  refine (h.filter b).trans ?_
  rw [List.filter_map]
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup ((nodup_toList S).filter _) (nodup_toList T)).mpr
  simp only [List.mem_filter, mem_toList, Function.comp_apply, e, implies_true]

omit [Fintype V] in
private theorem rows_sum {α : Type} {z : List α} {S : Finset V} {f : V → α}
    (h : z.Perm (S.toList.map f)) (g : α → ℕ) :
    (z.map g).sum = ∑ x ∈ S, g (f x) := by
  rw [(h.map g).sum_eq, List.map_map, sum_map_toList]
  rfl

omit [Fintype V] in
private theorem rows_count {α : Type} {z : List α} {S : Finset V} {f : V → α}
    (h : z.Perm (S.toList.map f)) (b : α → Bool) :
    z.countP b = (S.filter fun x => b (f x)).card := by
  rw [List.countP_eq_length_filter, (rows_filter h b (T := S.filter fun x => b (f x))
    (fun _ => mem_filter)).length_eq, List.length_map, length_toList]

/-! ### Root profiles and the eligible-neighbor test (Lemma 3.2) -/

/- These local notations refer to the three recursive functions in okBool.
The equations below are checked by reduction against the original definitions. -/
local elab "insW8" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Erdos23.RootProfileN4 `Erdos23.insertW)
local elab "eligible8" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Erdos23.RootProfileN4 `Erdos23.eligible)
local elab "checkJ8" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Erdos23.RootProfileN4 `Erdos23.checkJ)

private def fits (x y : ℕ × ℕ) : Bool :=
  Nat.blt 0 y.2 && Nat.ble (x.1 - x.2 + (y.1 - y.2)) 8 &&
    (Nat.blt x.1 8 || Nat.blt y.1 8)

private theorem ins_cons (w a : ℕ) (l : List ℕ) :
    insW8 w (a :: l) = (bif Nat.ble w a then w :: a :: l else a :: insW8 w l) := rfl

private theorem ins_perm (w : ℕ) (l : List ℕ) : (insW8 w l).Perm (w :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    rw [ins_cons, Bool.cond_eq_ite]
    split
    · exact List.Perm.refl _
    · exact (ih.cons a).trans (List.Perm.swap _ _ _)

private theorem ins_sorted (w : ℕ) (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    (insW8 w l).Pairwise (· ≤ ·) := by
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
    eligible8 8 x (y :: l) = (bif fits x y then insW8 (drWeight y) (eligible8 8 x l)
      else eligible8 8 x l) := rfl

private theorem eligible_spec (x : ℕ × ℕ) (l : RootProfile) :
    (eligible8 8 x l).Pairwise (· ≤ ·) ∧
    (eligible8 8 x l).Perm ((l.filter (fits x)).map drWeight) := by
  induction l with
  | nil => exact ⟨.nil, .nil⟩
  | cons y l ih =>
    rw [eligible_cons, List.filter_cons]
    cases fits x y
    · exact ih
    · exact ⟨ins_sorted _ _ ih.1, (ins_perm _ _).trans (ih.2.cons _)⟩

private theorem fold_spec (a b : List ℕ) (hb : b.Pairwise (· ≤ ·)) :
    (a.foldr insW8 b).Pairwise (· ≤ ·) ∧ (a.foldr insW8 b).Perm (a ++ b) := by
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

private theorem c_adj (ht : G.CliqueFree 3) {v : V} (hv : G.degree v = 8)
    {x y : V} (h : G.Adj x y) :
    localDeg G (G.neighborFinset v) x + localDeg G (G.neighborFinset v) y ≤ 8 := by
  unfold localDeg
  rw [← card_union_of_disjoint ((disjoint_neighborFinsets G ht h).mono
    inter_subset_left inter_subset_left)]
  exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans
    ((G.card_neighborFinset_eq_degree v).trans hv).le

private noncomputable def pair (v x : V) := (G.degree x, localDeg G (residual G v) x)

private theorem check_neighbors (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16)
    (hd : ∀ x, G.degree x ≤ 8) (hi : G.IsIndepSet ↑(P G)) {v : V} (hv : G.degree v = 8) {k : ℕ}
    (hh : innerTwice G (residual G v) = 2 * (17 + k))
    (prev l : RootProfile)
    (hp : (prev ++ l).Perm ((residual G v).toList.map (pair G v))) :
    checkJ8 8 k prev l = true := by
  induction l generalizing prev with
  | nil => rfl
  | cons a l ih =>
    have p := List.perm_middle.symm.trans hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (p.mem_iff.mp List.mem_cons_self)
    rw [mem_toList] at hx
    let N := G.neighborFinset x ∩ residual G v
    let f := pair G v
    let ws := (eligible8 8 (f x) prev).foldr insW8 (eligible8 8 (f x) l)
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
      exact ⟨⟨pos, hc⟩, by
        by_contra! h
        exact hi ((mp8 G).mpr (le_antisymm (hd x) h.1))
          ((mp8 G).mpr (le_antisymm (hd y) h.2)) adj.ne adj⟩
    obtain ⟨hs, hw⟩ := fold_spec (eligible8 8 (f x) prev) _ (eligible_spec (f x) l).1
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
      checkJ8 8 k (f x :: prev) l) = true
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Nat.ble_eq.mpr (len ▸ st.length_le), Nat.ble_eq.mpr (sum.trans bound)⟩, ih _ p⟩


private theorem six_bound (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 8) {v : V} (hv : G.degree v = 8)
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
  have h := greedy_remaining_bound G (c := 4) hbad dis (indep_neighborFinset G ht v) hi
    (fun y _ => by have := hd y; omega)
  have hn' : v ∉ N := fun hy => mem_compl.mp (mem_inter.mp hy).2 (mem_insert_self _ _)
  rw [hn, card_insert_of_notMem hn', card_neighborFinset_eq_degree, hv] at h
  change N.card ≤ 6
  omega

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

private theorem high_rows (v : V) :
    (high8 (profile G v)).Perm ((H G v).toList.map (localDeg G (residual G v))) := by
  have e := rows_filter (perm G v) (fun a => Nat.beq a.1 8) (T := H G v)
    (by simp [H, pair, Nat.beq_eq])
  unfold high8
  refine (e.map Prod.snd).trans ?_
  rw [List.map_map]
  exact .refl _

private theorem low_rows (hd : ∀ x, G.degree x ≤ 8) (v : V) :
    (low8 (profile G v)).Perm ((L G v).toList.map (pair G v)) := by
  apply rows_filter (perm G v)
  intro x
  simp only [L, mem_sdiff, mp8, pair, Nat.blt_eq]
  have := hd x
  exact and_congr_right fun _ => by omega

private theorem cap_eq {k : ℕ} (hk : k ≤ 3) : weightedRamseyBound k = flipCap k := by
  unfold weightedRamseyBound flipCap
  split_ifs <;> omega
private theorem large_c (ht : G.CliqueFree 3) {v : V} (hv : G.degree v = 8) {k : ℕ}
    (hh : innerTwice G (residual G v) = 2 * (17 + k)) :
    (∑ x ∈ (residual G v).filter (fun x => 8 < 2 * localDeg G (G.neighborFinset v) x),
      localDeg G (residual G v) x) ≤ 17 + k := by
  let R := residual G v
  let H := R.filter (fun x => 8 < 2 * localDeg G (G.neighborFinset v) x)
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
    (hbad : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 8) (hi : G.IsIndepSet ↑(P G))
    {v : V} (hv : G.degree v = 8)
    {k : ℕ} (hh : innerTwice G (residual G v) = 2 * (17 + k)) :
    ValidProfile 8 ((H G v).card) k G.edgeFinset.card (profile G v) := by
  have hc : (residual G v).card = 11 := by rw [card_residual, hn, hv]
  have hw := independent_gain_le G ht v 16 k hbad hh
  constructor
  · exact (sortedProfileOfFinset_spec _ _ _).1
  · rw [(perm G v).length_eq, List.length_map, length_toList, hc]
  · rw [count8, ← show (high8 (profile G v)).length = (profile G v).countP
        (fun a => Nat.beq a.1 8) by rw [high8, List.length_map, List.countP_eq_length_filter],
        (high_rows G v).length_eq, List.length_map, length_toList]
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
  · have e := rows_filter (perm G v) (fun a => a.1 == 8) (T := H G v) (by simp [H, pair])
    rw [rows_sum e]
    exact hw _ inter_subset_left (hi.mono (coe_subset.mpr inter_subset_right))
  · rw [rows_count (perm G v)]
    refine le_trans (card_le_card ?_) (card_double_weight_gt_le_two G ht _ _ hw)
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, Nat.blt_eq.mp (mem_filter.mp hx).2⟩

private theorem ok (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 8) (hi : G.IsIndepSet ↑(P G))
    {v : V} (hv : G.degree v = 8)
    {k : ℕ} (hh : innerTwice G (residual G v) = 2 * (17 + k))
    (val : ValidProfile 8 ((H G v).card) k G.edgeFinset.card (profile G v)) :
    okBool 8 k G.edgeFinset.card (profile G v) = true := by
  have hj := check_neighbors G ht hbad hd hi hv hh [] (profile G v) (perm G v)
  simp only [okBool, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, val.heavy⟩, ?_⟩, ?_⟩, Or.inl rfl⟩, hj⟩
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
    have h := val.eightWeight
    have e := rows_filter (perm G v) (fun a => a.1 == 8) (T := H G v) (by simp [H, pair])
    rw [rows_sum e] at h
    unfold H at h
    rw [show residual G v ∩ P G = (residual G v).filter (fun x => G.degree x = 8)
      by ext; simp, sum_filter] at h
    simpa only [pair, Bool.cond_eq_ite, Nat.beq_eq] using h
  · rw [fold_if, fold_total]
    have h := large_c G ht hv hh
    rw [sum_filter] at h
    refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_)) h
    simp only [pair, Bool.cond_eq_ite, Nat.blt_eq, localDeg_neighborFinset_eq_sub G hx]


/-! ### Corollary 2.3 -/

private structure Data (p : ℕ) : Prop where
  size : Fintype.card V = 20
  tri : G.CliqueFree 3
  bad : ¬ HasCut G 16
  deg : ∀ x, G.degree x ≤ 8
  ind : G.IsIndepSet ↑(P G)
  card : (P G).card = p+1
  small : p ≤ 5
  upper : G.edgeFinset.card ≤ 72
  lower : 17 + 8*(p+1) ≤ G.edgeFinset.card
  qlo : 2*G.edgeFinset.card-120-2*(p+1) ≤ (Q G).card
  qhi : (Q G).card ≤ 20-(p+1)

private theorem cut_bound (hb : ¬ HasCut G 16) (S : Finset V) :
    17 + (∑ x ∈ S, G.degree x) ≤ G.edgeFinset.card + innerTwice G S := by
  have h := twice_card_edges G S
  have := costTwice_lower_bound G hb S
  simp_rw [← localDeg_add_compl G S, sum_add_distrib, innerTwice]
  omega

private theorem prepare (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hb : ¬ HasCut G 16) (hd : ∀ x, G.degree x ≤ 8) {v : V} (hv : G.degree v = 8)
    {w : V} (hw : G.degree w < 7) : ∃ p, Data G p := by
  have hi : G.IsIndepSet ↑(P G) := by
    intro x hx y hy _ hxy
    have h := greedy_remaining_bound G (c := 4) hb (disjoint_neighborFinsets G ht hxy)
      (indep_neighborFinset G ht x) (indep_neighborFinset G ht y)
      (fun z _ => by have := hd z; omega)
    rw [hn, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      (mp8 G).mp hx, (mp8 G).mp hy] at h
    omega
  have hV := (mp8 G).mpr hv
  have hg := greedy_remaining_bound G (c := 3) hb (apart G hi hV)
    (indep_neighborFinset G ht v) hi (fun x hx => by
      have h : G.degree x ≠ 8 := fun e => mem_compl.mp hx (mem_union_right _ ((mp8 G).mpr e))
      have := hd x
      omega)
  rw [hn, card_neighborFinset_eq_degree, hv] at hg
  have hp := card_pos.mpr (show (P G).Nonempty from ⟨v,hV⟩)
  have hdis : Disjoint (P G) (Q G) := disjoint_left.mpr fun x hx hy => by
    have := (mp8 G).mp hx
    have := (mq7 G).mp hy
    omega
  have hs : P G ∪ Q G ⊆ univ.erase w := by
    intro x hx
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    simp only [mem_union, mp8, mq7] at hx
    omega
  have hq := card_le_card hs
  rw [card_union_of_disjoint hdis, card_erase_of_mem (mem_univ w), card_univ, hn] at hq
  have hu : 2 * G.edgeFinset.card ≤ 20 * 6 + 2 * (P G).card + (Q G).card := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← hn, ← card_univ, P, Q, card_filter,
      card_filter, mul_sum, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by have := hd x; split_ifs <;> omega
  have hl := cut_bound G hb (P G)
  rw [innerTwice_eq_zero G hi, sum_congr rfl (fun x hx => (mp8 G).mp hx), sum_const,
    smul_eq_mul] at hl
  exact ⟨(P G).card - 1, hn, ht, hb, hd, hi, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

variable {p k : ℕ} {v a : V}

private theorem hcard (d : Data G p) (hv : v ∈ P G) : (H G v).card = p := by
  rw [high_eq G d.ind hv, card_erase_of_mem hv, d.card, Nat.add_sub_cancel]

private theorem root (d : Data G p) (hv : v ∈ P G)
    (hh : innerTwice G (residual G v) = 2 * (17+k)) :
    1 ≤ p ∧ 58 ≤ G.edgeFinset.card ∧ k ≤ 8 ∧ G.edgeFinset.card ≤ 68+p-k ∧
    ValidProfile 8 p k G.edgeFinset.card (profile G v) ∧
    okBool 8 k G.edgeFinset.card (profile G v) = true := by
  have e := (mp8 G).mp hv
  have val := valid G d.size d.tri d.bad d.deg d.ind e hh
  have pass := ok G d.tri d.bad d.deg d.ind e hh val
  rw [hcard G d hv] at val
  have h := val.joint (by decide)
  rw [val.len, val.degrees, val.residual] at h
  have hf := val.flip
  have hg := val.twoStep
  simp only [show 19-8 = 11 by decide, show 8-1 = 7 by decide] at h hf hg
  have hs : (∑ x ∈ residual G v, G.degree x) ≤ (residual G v).card * 7 + (H G v).card := by
    rw [show H G v = (residual G v).filter (fun x => G.degree x = 8) by ext; simp [H],
      card_filter, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by have := d.deg x; split <;> omega
  rw [sum_degrees_residual_eq G d.tri v hh, hcard G d hv, card_residual, d.size, e] at hs
  have := d.small
  have := d.lower
  exact ⟨by omega, by omega, by omega, by omega, val, pass⟩

private theorem other (d : Data G p) (hv : v ∈ P G) {x : V} (hx : x ∈ P G)
    (hne : x ≠ v) : x ∈ residual G v := by
  exact mem_compl.mpr fun h => (disjoint_right.mp (apart G d.ind hv) hx)
    ((mem_insert.mp h).resolve_left hne)

private theorem common (d : Data G p) (hv : v ∈ P G) {x : V} (hx : x ∈ P G)
    (hne : x ≠ v) : localDeg G (G.neighborFinset v) x ≤ 5 := by
  obtain ⟨k, hh⟩ := exists_residual_k G d.tri d.bad v
  obtain ⟨hp, _, hk, hm, val, pass⟩ := root G d hv hh
  have hr := other G d hv hx hne
  have h := d8_min_r8_ge_three hp d.small hk d.upper hm val pass (pair G v x)
    ((mem G).mpr ⟨x,hr,rfl⟩) ((mp8 G).mp hx)
  change 3 ≤ localDeg G (residual G v) x at h
  rw [localDeg_neighborFinset_eq_sub G hr, (mp8 G).mp hx]
  omega


/-! ### Balanced vertices (Lemmas 5.1–5.3) -/

private noncomputable def bal (v a : V) :=
  ((G.neighborFinset v ∪ G.neighborFinset a)ᶜ).filter fun y =>
    y ∈ P G ∧ localDeg G (G.neighborFinset v) y = 4 ∧ localDeg G (G.neighborFinset a) y = 4

private theorem eight_seven_edge_balanced (d : Data G p) (hv : v ∈ P G)
    (ha : a ∈ G.neighborFinset v) (ha7 : G.degree a = 7) :
    (G.neighborFinset v ∪ G.neighborFinset a)ᶜ.card = 5 ∧ 2 ≤ (bal G v a).card := by
  let A := G.neighborFinset v
  let B := G.neighborFinset a
  let T := (A ∪ B)ᶜ
  let W := T ∩ P G
  have dis := disjoint_neighborFinsets G d.tri ((G.mem_neighborFinset v a).mp ha)
  have hc : T.card = 5 := by
    unfold T A B
    rw [ card_compl, card_union_of_disjoint dis, d.size,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, (mp8 G).mp hv, ha7]
  refine ⟨hc, ?_⟩
  have sub : W ⊆ T := inter_subset_left
  obtain ⟨S, hs⟩ := greedy_extension_min_indep_first G A B dis (indep_neighborFinset G d.tri v)
    (indep_neighborFinset G d.tri a) W sub (d.ind.mono (coe_subset.mpr inter_subset_right))
  have h1 : (∑ x ∈ W, min (localDeg G A x) (localDeg G B x)) ≤
      W.card * 3 + (bal G v a).card := by
    have eq : bal G v a = W.filter fun y => localDeg G A y = 4 ∧ localDeg G B y = 4 := by
      ext; simp [bal, W, T, A, B, and_assoc]
    rw [eq, card_filter, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have h := localDeg_le_degree G (A ∪ B) x
    rw [localDeg_union G dis] at h
    have := d.deg x
    unfold A B
    split <;> omega
  have h2 := sum_le_card_nsmul (T \ W)
    (fun y => min (G.degree y / 2) (G.degree y - localDeg G A y)) 3 (fun y hy => by
      have hn : G.degree y ≠ 8 := fun e => (mem_sdiff.mp hy).2
        (mem_inter.mpr ⟨(mem_sdiff.mp hy).1, (mp8 G).mpr e⟩)
      have := d.deg y
      omega)
  rw [card_sdiff_of_subset sub, hc, smul_eq_mul] at h2
  have := card_le_card sub
  have := costTwice_lower_bound G d.bad S
  change costTwice G S ≤ 2 * ((∑ x ∈ W, min (localDeg G A x) (localDeg G B x)) +
    ∑ y ∈ T \ W, min (G.degree y / 2) (G.degree y - localDeg G A y)) at hs
  omega

private theorem bal_cover {x : V} (ht : G.CliqueFree 3) (ha : a ∈ G.neighborFinset v)
    (hx : x ∈ bal G v a) : G.neighborFinset x ⊆ G.neighborFinset v ∪ G.neighborFinset a := by
  obtain ⟨_, hx8, h1, h2⟩ := mem_filter.mp hx
  have e := localDeg_union G (disjoint_neighborFinsets G ht ((G.mem_neighborFinset v a).mp ha)) x
  rw [h1, h2] at e
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left
    (by rw [card_neighborFinset_eq_degree, (mp8 G).mp hx8]; exact e.ge))

private theorem seven_has_at_most_one_eight_neighbor (d : Data G p) (ha : G.degree a = 7) :
    localDeg G (P G) a ≤ 1 := by
  by_contra! h
  obtain ⟨v, hv, w, hw, ne⟩ := one_lt_card.mp h
  obtain ⟨hav, hv⟩ := mem_inter.mp hv
  obtain ⟨haw, hw⟩ := mem_inter.mp hw
  have hva := (G.mem_neighborFinset v a).mpr ((G.mem_neighborFinset a v).mp hav).symm
  have hwa := (G.mem_neighborFinset w a).mpr ((G.mem_neighborFinset a w).mp haw).symm
  let Y := P G \ G.neighborFinset a
  have lim : Y.card ≤ 2 := by
    let D := G.neighborFinset w \ G.neighborFinset v
    have sub : D ∪ Y ⊆ (G.neighborFinset v ∪ G.neighborFinset a)ᶜ := by
      intro x hx
      apply mem_compl.mpr
      apply mt mem_union.mp
      rcases mem_union.mp hx with h | h
      · exact not_or.mpr ⟨(mem_sdiff.mp h).2, disjoint_left.mp
          (apart G (indep_neighborFinset G d.tri a) haw) (mem_sdiff.mp h).1⟩
      · exact not_or.mpr ⟨disjoint_right.mp (apart G d.ind hv) (mem_sdiff.mp h).1,
          (mem_sdiff.mp h).2⟩
    have t := card_le_card sub
    rw [card_union_of_disjoint ((apart G d.ind hw).mono sdiff_subset sdiff_subset),
      (eight_seven_edge_balanced G d hv hva ha).1] at t
    have c := common G d hv hw ne.symm
    have e := card_sdiff_add_card_inter (G.neighborFinset w) (G.neighborFinset v)
    rw [card_neighborFinset_eq_degree, (mp8 G).mp hw] at e
    unfold localDeg at c
    unfold Y
    omega
  have allY (x : V) (hx : x ∈ P G) (hxa : a ∈ G.neighborFinset x) : bal G x a = Y := by
    refine eq_of_subset_of_card_le ?_ (lim.trans (eight_seven_edge_balanced G d hx hxa ha).2)
    intro t ht
    exact mem_sdiff.mpr ⟨(mem_filter.mp ht).2.1,
      fun h => mem_compl.mp (mem_filter.mp ht).1 (mem_union_right _ h)⟩
  obtain ⟨y, hy, z, hz, nyz⟩ := one_lt_card.mp (eight_seven_edge_balanced G d hv hva ha).2
  let C := G.neighborFinset w ∩ G.neighborFinset v
  let B := G.neighborFinset a \ ({v,w} : Finset V)
  have cover (x) (hx : x ∈ bal G v a) : G.neighborFinset x ⊆ C ∪ B := by
    have hwx : x ∈ bal G w a := by rwa [allY w hw hwa, ← allY v hv hva]
    intro t ht
    by_cases hta : t ∈ G.neighborFinset a
    · refine mem_union_right _ (mem_sdiff.mpr ⟨hta, ?_⟩)
      have htp := disjoint_left.mp (apart G d.ind (mem_filter.mp hx).2.1) ht
      exact fun h => htp ((show ({v,w} : Finset V) ⊆ P G from
        insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hw⟩) h)
    · exact mem_union_left _ (mem_inter.mpr
        ⟨(mem_union.mp (bal_cover G d.tri hwa hwx ht)).resolve_right hta,
         (mem_union.mp (bal_cover G d.tri hva hx ht)).resolve_right hta⟩)
  have b : B.card = 5 := by
    unfold B
    rw [ card_sdiff_of_subset
      (insert_subset_iff.mpr ⟨hav, singleton_subset_iff.mpr haw⟩), card_pair ne,
      card_neighborFinset_eq_degree, ha]
  have e := (card_le_card (union_subset (cover y hy) (cover z hz))).trans (card_union_le C B)
  have c : C.card ≤ 5 := common G d hv hw ne.symm
  have hy8 := (mem_filter.mp hy).2.1
  have hz8 := (mem_filter.mp hz).2.1
  have l := common G d hz8 hy8 nyz
  unfold localDeg at l
  have r := card_union_add_card_inter (G.neighborFinset y) (G.neighborFinset z)
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
    (mp8 G).mp hy8, (mp8 G).mp hz8] at r
  omega


private theorem unique8 (d : Data G p) (ha : G.degree a = 7) {x y : V}
    (hx : x ∈ P G) (hy : y ∈ P G) (xa : a ∈ G.neighborFinset x)
    (ya : a ∈ G.neighborFinset y) : x = y :=
  card_le_one.mp (seven_has_at_most_one_eight_neighbor G d ha) x
    (mem_inter.mpr ⟨(G.mem_neighborFinset a x).mpr ((G.mem_neighborFinset x a).mp xa).symm,hx⟩)
    y (mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr ((G.mem_neighborFinset y a).mp ya).symm,hy⟩)

private theorem bal_other {y : V} (ha : a ∈ G.neighborFinset v)
    (hy : y ∈ bal G v a) : y ≠ v := by
  rintro rfl
  exact mem_compl.mp (mem_filter.mp hy).1 (mem_union_right _
    ((G.mem_neighborFinset a y).mpr ((G.mem_neighborFinset y a).mp ha).symm))

private theorem balanced_eight_u_le_two (d : Data G p) (hv : v ∈ P G)
    (ha : a ∈ G.neighborFinset v) (ha7 : G.degree a = 7)
    {y : V} (hy : y ∈ bal G v a) : u G y ≤ 2 := by
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ bal G v a, z ≠ y := by
    obtain ⟨s, hs, t, ht, h⟩ := one_lt_card.mp (eight_seven_edge_balanced G d hv ha ha7).2
    by_cases e : s = y
    · exact ⟨t, ht, e ▸ h.symm⟩
    exact ⟨s,hs,e⟩
  have hy8 := (mem_filter.mp hy).2.1
  have hz8 := (mem_filter.mp hz).2.1
  let Y := G.neighborFinset y ∩ Q G
  let Z := G.neighborFinset z ∩ G.neighborFinset a
  have dis : Disjoint Z Y := by
    refine disjoint_left.mpr fun x hx h => hzy (unique8 G d ((mq7 G).mp (mem_inter.mp h).2)
      hz8 hy8 (mem_inter.mp hx).1 (mem_inter.mp h).1)
  have sub : Z ∪ Y ⊆ (G.neighborFinset a).erase v := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_erase.mpr ⟨fun e => disjoint_left.mp (apart G d.ind hz8)
        (mem_inter.mp h).1 (e.symm ▸ hv), (mem_inter.mp h).2⟩
    obtain ⟨h1,h2⟩ := mem_inter.mp h
    exact mem_erase.mpr ⟨fun e => disjoint_left.mp (apart G d.ind hy8) h1 (e.symm ▸ hv),
      (mem_union.mp (bal_cover G d.tri ha hy h1)).resolve_left fun h' =>
        bal_other G ha hy (unique8 G d ((mq7 G).mp h2) hy8 hv h1 h')⟩
  have hc := card_le_card sub
  have hZ : Z.card = 4 := (mem_filter.mp hz).2.2.2
  rw [card_union_of_disjoint dis, hZ, card_erase_of_mem
    ((G.mem_neighborFinset a v).mpr ((G.mem_neighborFinset v a).mp ha).symm),
    card_neighborFinset_eq_degree, ha7] at hc
  change Y.card ≤ 2
  omega

/-! ### Global costs (Lemma 5.4) -/

private noncomputable def U :=
  ((P G).toList.map (u G)).mergeSort (fun x y => decide (x ≥ y))

private theorem uperm : (U G).Perm ((P G).toList.map (u G)) := List.mergeSort_perm _ _

private theorem usum : (U G).sum = ∑ x ∈ Q G, localDeg G (P G) x := by
  rw [(uperm G).sum_eq, sum_map_toList, u, edges_comm]

private theorem mantel (ht : G.CliqueFree 3) (J : Finset V) :
    innerTwice G J ≤ J.card^2 / 2 := by
  rcases J.eq_empty_or_nonempty with rfl | h
  · simp [innerTwice]
  obtain ⟨x, _, hmax⟩ := exists_max_image J (localDeg G J) h
  let N := G.neighborFinset x ∩ J
  have sub : N ⊆ J := inter_subset_right
  have a := sum_le_card_nsmul (J \ N) (localDeg G J) N.card
    (fun y hy => hmax y (mem_sdiff.mp hy).1)
  have b := sum_le_card_nsmul N (localDeg G J) (J \ N).card (fun y hy => by
    apply card_le_card
    intro z hz
    exact mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun h' =>
      disjoint_left.mp (apart G (indep_neighborFinset G ht x) (mem_inter.mp hy).1)
        (mem_inter.mp hz).1 (mem_inter.mp h').1⟩)
  rw [smul_eq_mul] at a b
  have e := card_sdiff_add_card_eq_card sub
  unfold innerTwice
  rw [← sum_sdiff sub, ← e, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have sq (m n : ℕ) : (m*n+n*m)*2 ≤ (m+n)^2 := by
    have aux (r s : ℕ) (hrs : r ≤ s) : 2*(r*s) ≤ r*r+s*s := by
      have e := Nat.mul_le_mul_right (s-r) hrs
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm s r] at e
      have := Nat.mul_le_mul_right s hrs
      omega
    rw [Nat.pow_two, Nat.add_mul m n (m+n), Nat.mul_add, Nat.mul_add]
    rcases le_total m n with h | h
    · have := aux m n h
      rw [Nat.mul_comm n m]
      omega
    · have := aux n m h
      rw [Nat.mul_comm m n]
      omega
  exact (Nat.mul_le_mul_right 2 (Nat.add_le_add a b)).trans (sq _ _)

private theorem move_cost (d : Data G p) {J : Finset V} (hj : J ⊆ Q G) :
    17 + 8*(p+1) + 7*J.card ≤ G.edgeFinset.card + innerTwice G J +
      2 * ∑ x ∈ J, localDeg G (P G) x := by
  have dis : Disjoint J (P G) := disjoint_left.mpr fun x hx h => by
    have := (mq7 G).mp (hj hx)
    have := (mp8 G).mp h
    omega
  have h := cut_bound G d.bad (J ∪ P G)
  rw [sum_union dis, innerTwice_union G dis, innerTwice_eq_zero G d.ind,
    sum_congr (s₁ := J) rfl (fun x hx => (mq7 G).mp (hj hx)),
    sum_congr (s₁ := P G) rfl (fun x hx => (mp8 G).mp hx),
    sum_const, sum_const, smul_eq_mul, smul_eq_mul, d.card] at h
  omega

private theorem costs (d : Data G p) :
    (U G).sum ≤ (Q G).card ∧
    globalCost8 (Q G).card (U G) ≤ G.edgeFinset.card-17-8*(p+1) := by
  let W := (Q G).filter fun x => localDeg G (P G) x = 0
  have eq : (U G).sum + W.card = (Q G).card := by
    unfold W
    rw [usum, card_filter, ← sum_add_distrib]
    convert sum_congr (s₁ := Q G) rfl (g := fun _ => 1) (f := fun x =>
      localDeg G (P G) x + if localDeg G (P G) x = 0 then 1 else 0)
      (fun x hx => by have := seven_has_at_most_one_eight_neighbor G d ((mq7 G).mp hx)
                      split <;> omega) using 1
    simp
  refine ⟨by omega, ?_⟩
  let t := min ((Q G).card - (U G).sum) 4
  obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (show t ≤ W.card by unfold t; omega)
  have h := move_cost G d (hJ.trans (filter_subset _ _))
  rw [sum_eq_zero (fun x hx => (mem_filter.mp (hJ hx)).2)] at h
  have := mantel G d.tri J
  rw [hc] at h this
  change 7*t - t^2/2 ≤ _
  omega


/-! ### Completeness of the six-element split search

Use a permutation of two lists of occurrences. This permits different vertices
with the same pair to go to different sides of the split. -/

local elab "choose8" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Erdos23.RootProfileN4 `Erdos23.chooseB)
local elab "split8" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Erdos23.RootProfileN4 `Erdos23.splitB)

private theorem choose_aux (p k : ℕ) (h : List ℕ) (active : ℕ)
    (l b t B T : RootProfile) (hs : l.Perm (b ++ t))
    (good : ∀ x ∈ b, x.1 = 7 → x.2 ≤ 6-p)
    (done : ∀ B' T' : RootProfile, B'.Perm (b ++ B) → T'.Perm (t ++ T) →
      split8 p k h active B' T' = true) :
    choose8 p k h active b.length B T l = true := by
  induction l generalizing b t B T with
  | nil =>
    have := hs.length_eq
    simp only [List.length_nil, List.length_append, eq_comm (a := 0), Nat.add_eq_zero_iff,
      List.length_eq_zero_iff] at this
    obtain ⟨rfl,rfl⟩ := this
    exact done B T (.refl _) (.refl _)
  | cons x l ih =>
    change ((Nat.blt 0 b.length && (!Nat.beq x.1 7 || Nat.ble x.2 (6-p)) &&
      choose8 p k h active (b.length-1) (x :: B) T l) ||
      (Nat.ble b.length l.length && choose8 p k h active b.length B (x :: T) l)) = true
    apply Bool.or_eq_true_iff.mpr
    rcases List.mem_append.mp (hs.mem_iff.mp List.mem_cons_self) with hx | hx
    · have e := List.perm_cons_erase hx
      have s : l.Perm (b.erase x ++ t) := (hs.trans (e.append_right t)).cons_inv
      left
      rw [e.length_eq, List.length_cons, Nat.add_sub_cancel]
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨Nat.blt_eq.mpr (Nat.succ_pos _), ?_⟩, ih _ _ _ _ s
          (fun y hy => good y (List.mem_of_mem_erase hy)) ?_⟩
      · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq]
        by_cases he : x.1 = 7
        · exact .inr (good x hx he)
        exact .inl (Bool.eq_false_iff.mpr fun h => he (Nat.beq_eq.mp h))
      · intro B' T' hb ht
        exact done _ _ (hb.trans (List.perm_middle.trans (e.append_right B).symm)) ht
    · have e := List.perm_cons_erase hx
      have s : l.Perm (b ++ t.erase x) :=
        (hs.trans ((e.append_left b).trans List.perm_middle)).cons_inv
      right
      refine Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr ?_, ih _ _ _ _ s good ?_⟩
      · rw [s.length_eq, List.length_append]
        omega
      · intro B' T' hb ht
        exact done _ _ hb (ht.trans (List.perm_middle.trans (e.append_right T).symm))

private theorem choose_complete (v : V) (hd : ∀ x, G.degree x ≤ 8)
    (p k active : ℕ) {B : Finset V} (sub : B ⊆ L G v) (size : B.card = 6)
    (good : ∀ x ∈ B, G.degree x = 7 → localDeg G (residual G v) x ≤ 6-p)
    (done : ∀ b t : RootProfile, b.Perm (B.toList.map (pair G v)) →
      t.Perm (((L G v) \ B).toList.map (pair G v)) →
      split8 p k (high8 (profile G v)) active b t = true) :
    checkBBool p k (high8 (profile G v)) (low8 (profile G v)) active = true := by
  let b := B.toList.map (pair G v)
  let t := (L G v \ B).toList.map (pair G v)
  have e : (L G v).toList.Perm (B.toList ++ (L G v \ B).toList) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _)
      (List.nodup_append.mpr ⟨nodup_toList _, nodup_toList _, ?_⟩)).mpr
    · intro x
      simp only [mem_toList, List.mem_append, mem_sdiff]
      exact ⟨fun h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩,
        fun h => h.elim (fun hb => sub hb) And.left⟩
    · intro x hx y hy e
      subst y
      exact (mem_sdiff.mp (mem_toList.mp hy)).2 (mem_toList.mp hx)
  have s : (low8 (profile G v)).Perm (b ++ t) := by
    refine (low_rows G hd v).trans ?_
    rw [← List.map_append]
    exact e.map _
  have n : b.length = 6 := by simp [b,size]
  unfold checkBBool
  rw [← n]
  refine choose_aux _ _ _ _ _ b t [] [] s ?_ (by simpa only [List.append_nil] using done)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact good y (mem_toList.mp hy)


/-! ### The partition of the residual graph into H and L -/

private theorem hl_union (v : V) : H G v ∪ L G v = residual G v := by
  rw [H,L,union_comm,sdiff_union_inter]

private theorem hl_dis (v : V) : Disjoint (H G v) (L G v) :=
  disjoint_sdiff.mono_left inter_subset_right

private theorem lsize (d : Data G p) (hv : v ∈ P G) : (L G v).card = 11-p := by
  have h := card_union_of_disjoint (hl_dis G v)
  rw [hl_union, card_residual, d.size, (mp8 G).mp hv, hcard G d hv] at h
  omega

private theorem hzero (d : Data G p) {x : V} (hx : x ∈ P G) :
    localDeg G (H G v) x = 0 :=
  card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp ((apart G d.ind hx).mono_right inter_subset_right))

private theorem high_sum (d : Data G p) (v : V) :
    (high8 (profile G v)).sum = ∑ x ∈ L G v, localDeg G (H G v) x := by
  rw [(high_rows G v).sum_eq, sum_map_toList, edges_comm G (L G v)]
  refine sum_congr rfl fun x hx => ?_
  have e := localDeg_union G (hl_dis G v) x
  rw [hl_union, hzero G d (mem_inter.mp hx).2, zero_add] at e
  exact e

private theorem hbound (d : Data G p) {x : V} (hx : G.degree x = 7) (v : V) :
    localDeg G (H G v) x ≤ 1 :=
  (card_le_card (inter_subset_inter (Subset.refl (G.neighborFinset x))
    (show H G v ⊆ P G from inter_subset_right))).trans
      (seven_has_at_most_one_eight_neighbor G d hx)

private noncomputable def hot (v x : V) :=
  if G.degree x = 7 then localDeg G (H G v) x else 0

private theorem hot_le (d : Data G p) (v x : V) :
    hot G v x ≤ if G.degree x = 7 then 1 else 0 := by
  unfold hot
  split
  · exact hbound G d ‹_› v
  · exact le_rfl

private theorem active (d : Data G p) (hv : v ∈ P G) :
    (U G).sum - u G v = ∑ x ∈ L G v, hot G v x := by
  have e : (U G).sum = u G v + ∑ x ∈ H G v, u G x := by
    rw [(uperm G).sum_eq, sum_map_toList, high_eq G d.ind hv, add_sum_erase _ _ hv]
  rw [e, Nat.add_sub_cancel_left, u, edges_comm, hot_as_filter]
  symm
  apply sum_subset (show (L G v).filter (fun x => G.degree x = 7) ⊆ Q G from
    fun x hx => (mq7 G).mpr (mem_filter.mp hx).2)
  intro x hx h
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hxy,hy⟩ := mem_inter.mp hy
  have hx7 := (mq7 G).mp hx
  have hxy' := (G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hxy).symm
  have hy8 := (mem_inter.mp hy).2
  rw [high_eq G d.ind hv] at hy
  apply h
  rw [mem_filter, low_eq G hv, mem_compl, mem_union, mp8]
  exact ⟨not_or.mpr ⟨fun h' => (mem_erase.mp hy).1 (unique8 G d hx7 hy8 hv hxy' h'),
    by omega⟩, hx7⟩
where
  hot_as_filter : (∑ x ∈ L G v, hot G v x) =
      ∑ x ∈ (L G v).filter (fun x => G.degree x = 7), localDeg G (H G v) x := by
    rw [sum_filter]; rfl

private theorem count_seven {s : Finset V} {l : RootProfile}
    (e : l.Perm (s.toList.map (pair G v))) :
    count7 l = ∑ x ∈ s, if G.degree x = 7 then 1 else 0 := by
  rw [count7, rows_count e, card_filter]
  simp only [pair, Nat.beq_eq]

private theorem count_both {s : Finset V} {l : RootProfile}
    (e : l.Perm (s.toList.map (pair G v))) (i : ℕ) :
    (l.countP fun x => Nat.beq x.1 7 && Nat.beq x.2 i) =
      (s.filter fun x => G.degree x = 7 ∧ localDeg G (residual G v) x = i).card := by
  rw [rows_count e]
  simp only [pair, Bool.and_eq_true, Nat.beq_eq]

private theorem root_count (d : Data G p) (hv : v ∈ P G) :
    count7 (low8 (profile G v)) + u G v = (Q G).card := by
  rw [count_seven G (low_rows G d.deg v), ← card_filter, u, localDeg]
  have e : (L G v).filter (fun x => G.degree x = 7) = Q G \ G.neighborFinset v := by
    ext x
    simp only [low_eq G hv, mem_filter, mem_sdiff, mem_compl, mem_union, mq7, mp8]
    grind
  rw [e, inter_comm, card_sdiff_add_card_inter]

private theorem capacity (d : Data G p) (hv : v ∈ P G) :
    (high8 (profile G v)).sum ≤ capL p (low8 (profile G v)) + ((U G).sum - u G v) := by
  rw [high_sum G d, active G d hv, capL, rows_sum (low_rows G d.deg v), ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have h1 : localDeg G (H G v) x ≤ p := (card_le_card inter_subset_right).trans
    (hcard G d hv).le
  have h2 : localDeg G (H G v) x ≤ localDeg G (residual G v) x :=
    card_le_card (inter_subset_inter (Subset.refl _) inter_subset_left)
  have h3 := d.deg x
  have h4 := (mem_sdiff.mp hx).2
  rw [mp8] at h4
  simp only [pair, Bool.cond_eq_ite, Nat.blt_eq, hot]
  split_ifs <;> omega

private theorem greedy_low (d : Data G p) (hv : v ∈ P G) :
    17 ≤ greedyL (low8 (profile G v)) := by
  have h := greedy_residual_min_bound_of_bad G d.tri v (c := 3) d.bad
    (apart G d.ind hv) d.ind (fun x hx => by
      have : G.degree x ≠ 8 := fun e => mem_compl.mp hx (mem_union_right _ ((mp8 G).mpr e))
      have := d.deg x
      omega)
  rw [greedyL, rows_sum (low_rows G d.deg v), low_eq G hv]
  exact h.trans (sum_le_sum fun x _ => by simp only [pair]; omega)


/-! ### Edge-anchored constraints (Lemma 5.6) -/

private theorem b_greedy (d : Data G p) (hv : v ∈ P G) (ha : a ∈ G.neighborFinset v)
    (ha7 : G.degree a = 7) :
    17 ≤ (∑ x ∈ L G v \ (G.neighborFinset a ∩ residual G v),
      min 3 (localDeg G (residual G v) x)) +
      ((high8 (profile G v)).map fun r => min r (8-r)).sum := by
  let A := G.neighborFinset v
  let C := G.neighborFinset a
  have va := (G.mem_neighborFinset v a).mp ha
  have av := (G.mem_neighborFinset a v).mpr va.symm
  have sub : H G v ⊆ (A ∪ C)ᶜ := by
    intro x hx
    obtain ⟨hr,h8⟩ := mem_inter.mp hx
    refine mem_compl.mpr fun h => ?_
    rcases mem_union.mp h with h | h
    · exact mem_compl.mp hr (mem_insert_of_mem h)
    · have e := unique8 G d ha7 h8 hv
        ((G.mem_neighborFinset x a).mpr ((G.mem_neighborFinset a x).mp h).symm) ha
      exact mem_compl.mp hr (mem_insert.mpr (.inl e))
  have eq : (A ∪ C)ᶜ \ H G v = L G v \ (C ∩ residual G v) := by
    ext x
    simp only [A,C,H,L,residual,mem_sdiff,mem_inter,mem_compl,mem_union,mem_insert]
    grind
  have dis := disjoint_neighborFinsets G d.tri va
  obtain ⟨S,hs⟩ := greedy_extension_min_indep_first G A C dis (indep_neighborFinset G d.tri v)
    (indep_neighborFinset G d.tri a) _ sub (d.ind.mono (coe_subset.mpr inter_subset_right))
  have h := Nat.le_of_mul_le_mul_left ((costTwice_lower_bound G d.bad S).trans hs)
    (by decide : 0 < 2)
  rw [eq, add_comm (∑ x ∈ H G v, min (localDeg G A x) (localDeg G C x))] at h
  rw [rows_sum (high_rows G v)]
  refine h.trans (Nat.add_le_add (sum_le_sum fun x hx => ?_) (sum_le_sum fun x hx => ?_))
  · obtain ⟨hr,hn⟩ := mem_sdiff.mp (mem_sdiff.mp hx).1
    have h' := localDeg_residual_add G hr
    rw [mp8] at hn
    have := d.deg x
    unfold A
    omega
  · obtain ⟨hr,h8⟩ := mem_inter.mp hx
    have e := localDeg_residual_add G hr
    have b := localDeg_le_degree G (A ∪ C) x
    rw [localDeg_union G dis, (mp8 G).mp h8] at b
    rw [(mp8 G).mp h8] at e
    unfold A C
    omega

private theorem r_split (v x : V) :
    localDeg G (residual G v) x = localDeg G (H G v) x + localDeg G (L G v) x := by
  rw [← localDeg_union G (hl_dis G v), hl_union]

private theorem low_edges (d : Data G p) (v : V)
    (hh : innerTwice G (residual G v) = 2 * (17+k)) {B : Finset V}
    (sub : B ⊆ L G v) (hi : G.IsIndepSet ↑B) :
    (∑ x ∈ B, localDeg G (L G v) x) + (high8 (profile G v)).sum ≤ 17+k ∧
    17+k ≤ (∑ x ∈ L G v \ B, localDeg G (L G v) x) + (high8 (profile G v)).sum := by
  have e := innerTwice_union G (hl_dis G v)
  rw [hl_union, hh, innerTwice_eq_zero G (S := H G v) (d.ind.mono (coe_subset.mpr inter_subset_right)),
    edges_comm, ← high_sum G d] at e
  have f := innerTwice_union G (show Disjoint B (L G v \ B) from disjoint_sdiff)
  have eq : B ∪ (L G v \ B) = L G v := by rw [union_comm, sdiff_union_of_subset sub]
  rw [eq, innerTwice_eq_zero G hi] at f
  have h : (∑ x ∈ B, localDeg G (L G v) x) = ∑ x ∈ B, localDeg G (L G v \ B) x := by
    refine sum_congr rfl fun x hx => ?_
    have z : localDeg G B x = 0 :=
      card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (apart G hi hx))
    have t := localDeg_union G (show Disjoint B (L G v \ B) from disjoint_sdiff) x
    rwa [eq, z, zero_add] at t
  have t := sum_sdiff (f := localDeg G (L G v)) sub
  change _ + _ = innerTwice G (L G v) at t
  omega

private theorem edge_bounds (d : Data G p) (hv : v ∈ P G)
    (hh : innerTwice G (residual G v) = 2 * (17+k))
    {B : Finset V} (sub : B ⊆ L G v) (hi : G.IsIndepSet ↑B) :
    (∑ x ∈ B, if G.degree x = 7 then localDeg G (residual G v) x else 0) +
      (high8 (profile G v)).sum ≤ 17+k + (∑ x ∈ B, if G.degree x = 7 then 1 else 0) ∧
    17+k + ((U G).sum - u G v - (∑ x ∈ B, if G.degree x = 7 then 1 else 0)) ≤
      (∑ x ∈ L G v \ B, localDeg G (residual G v) x) + (high8 (profile G v)).sum := by
  obtain ⟨h1,h2⟩ := low_edges G d v hh sub hi
  constructor
  · have e : (∑ x ∈ B, if G.degree x = 7 then localDeg G (residual G v) x else 0) ≤
        (∑ x ∈ B, localDeg G (L G v) x) + ∑ x ∈ B, if G.degree x = 7 then 1 else 0 := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [r_split]
      split
      · have := hbound G d ‹_› v
        omega
      · omega
    omega
  · rw [active G d hv, ← sum_sdiff (f := hot G v) sub]
    have b := sum_le_sum (s := B) fun x _ => hot_le G d v x
    have t : (∑ x ∈ L G v \ B, hot G v x) + (∑ x ∈ L G v \ B, localDeg G (L G v) x) ≤
        ∑ x ∈ L G v \ B, localDeg G (residual G v) x := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [r_split, hot]
      split <;> omega
    omega


private noncomputable def forced (v : V) (p : ℕ) (B : Finset V) :=
  B.filter fun x => G.degree x = 7 ∧ localDeg G (residual G v) x = 6-p

private theorem forced_bounds (d : Data G p) (hv : v ∈ P G) {B : Finset V}
    (sub : B ⊆ L G v) (hi : G.IsIndepSet ↑B) (sz : B.card = 6) :
    let T := L G v \ B
    let f := (forced G v p B).card
    (∀ x ∈ B, G.degree x = 7 → localDeg G (residual G v) x ≤ 6-p) ∧
    (∀ x ∈ T, f ≤ localDeg G (residual G v) x) ∧ f ≤ (U G).sum - u G v ∧
    (U G).sum - u G v +
      (T.filter fun x => G.degree x = 7 ∧ localDeg G (residual G v) x = f).card ≤
      (∑ x ∈ B, if G.degree x = 7 then 1 else 0) + ∑ x ∈ T, if G.degree x = 7 then 1 else 0 := by
  intro T f
  let F := forced G v p B
  have small := d.small
  have ts : T.card = 5-p := by
    unfold T
    rw [card_sdiff_of_subset sub, lsize G d hv, sz]
    omega
  have part (x) : localDeg G (residual G v) x =
      localDeg G (H G v) x + (localDeg G B x + localDeg G T x) := by
    rw [r_split, ← localDeg_union G (show Disjoint B T from disjoint_sdiff),
      union_comm B T, sdiff_union_of_subset sub]
  have bnd (x) (hx : x ∈ B) (h7 : G.degree x = 7) :
      localDeg G (residual G v) x = localDeg G (H G v) x + localDeg G T x ∧
      localDeg G (H G v) x ≤ 1 ∧ localDeg G T x ≤ 5-p := by
    have z : localDeg G B x = 0 :=
      card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (apart G hi hx))
    exact ⟨by rw [part,z,zero_add], hbound G d h7 v, (card_le_card inter_subset_right).trans ts.le⟩
  have full (x) (hx : x ∈ F) : hot G v x = 1 ∧ T ⊆ G.neighborFinset x := by
    obtain ⟨hb,h7,hr⟩ := mem_filter.mp hx
    obtain ⟨e,h1,h2⟩ := bnd x hb h7
    refine ⟨by rw [hot,ite_eq_left h7]; omega, inter_eq_right.mp ?_⟩
    apply eq_of_subset_of_card_le inter_subset_right
    change T.card ≤ localDeg G T x
    omega
  have tb (x) (hx : x ∈ T) : f + localDeg G (H G v) x ≤ localDeg G (residual G v) x := by
    have e : f ≤ localDeg G B x := by
      apply card_le_card
      intro y hy
      exact mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr
        ((G.mem_neighborFinset y x).mp ((full y hy).2 hx)).symm, (mem_filter.mp hy).1⟩
    rw [part]
    omega
  rw [active G d hv]
  refine ⟨fun x hx h7 => by have := bnd x hx h7; omega,
    fun x hx => by have := tb x hx; omega, ?_, ?_⟩
  · calc
      f = ∑ _x ∈ F, (1 : ℕ) := by simp [f,F]
      _ = ∑ x ∈ F, hot G v x := sum_congr rfl fun x hx => (full x hx).1.symm
      _ ≤ _ := sum_le_sum_of_subset ((filter_subset _ _).trans sub)
  · have t : (∑ x ∈ T, hot G v x) +
        (T.filter fun x => G.degree x = 7 ∧ localDeg G (residual G v) x = f).card ≤
        ∑ x ∈ T, if G.degree x = 7 then 1 else 0 := by
      rw [card_filter, ← sum_add_distrib]
      refine sum_le_sum fun x hx => ?_
      have := tb x hx
      unfold hot
      by_cases h7 : G.degree x = 7
      · have := hbound G d h7 v
        simp only [h7, ↓reduceIte, true_and]
        split <;> omega
      · simp [h7]
    have b := sum_le_sum (s := B) fun x _ => hot_le G d v x
    have e : (∑ x ∈ T, hot G v x) + (∑ x ∈ B, hot G v x) = _ := sum_sdiff sub
    omega


private theorem split_eq (p k : ℕ) (H : List ℕ) (active : ℕ) (B T : RootProfile) :
    split8 p k H active B T =
    (let f := B.countP fun x => Nat.beq x.1 7 && Nat.beq x.2 (6-p)
     Nat.ble ((B.map fun x => 2*x.2+2-x.1).sum) (k+7) &&
     Nat.ble 17 ((T.map fun x => min 3 x.2).sum + (H.map fun r => min r (8-r)).sum) &&
     B.all (fun x => !Nat.beq x.1 7 || Nat.ble x.2 (6-p)) &&
     Nat.ble ((B.map fun x => bif Nat.beq x.1 7 then x.2 else 0).sum + H.sum)
       (17+k + count7 B) &&
     Nat.ble (17+k + (active - count7 B)) ((T.map Prod.snd).sum + H.sum) &&
     T.all (fun x => Nat.ble f x.2) && Nat.ble f active &&
     Nat.ble (active + T.countP (fun x => Nat.beq x.1 7 && Nat.beq x.2 f))
       (count7 B + count7 T)) := rfl

private theorem six_check (d : Data G p) (hv : v ∈ P G)
    (hh : innerTwice G (residual G v) = 2 * (17+k))
    (ha : a ∈ G.neighborFinset v) (ha7 : G.degree a = 7) :
    checkBBool p k (high8 (profile G v)) (low8 (profile G v)) ((U G).sum - u G v) = true := by
  let B := G.neighborFinset a ∩ residual G v
  have va := (G.mem_neighborFinset v a).mp ha
  have dis := disjoint_neighborFinsets G d.tri va.symm
  have eq : B = (G.neighborFinset a).erase v := by
    ext x
    rw [mem_inter, residual, mem_compl, mem_insert, mem_erase]
    exact ⟨fun h => ⟨fun e => h.2 (.inl e), h.1⟩,
      fun h => ⟨h.2, not_or.mpr ⟨h.1, disjoint_left.mp dis h.2⟩⟩⟩
  have sz : B.card = 6 := by
    rw [eq, card_erase_of_mem ((G.mem_neighborFinset a v).mpr va.symm),
      card_neighborFinset_eq_degree, ha7]
  have sub : B ⊆ L G v := by
    intro x hx
    obtain ⟨hax,hr⟩ := mem_inter.mp hx
    refine mem_sdiff.mpr ⟨hr, fun hx8 => ?_⟩
    have e := unique8 G d ha7 hx8 hv
      ((G.mem_neighborFinset x a).mpr ((G.mem_neighborFinset a x).mp hax).symm) ha
    exact mem_compl.mp hr (mem_insert.mpr (.inl e))
  have hi : G.IsIndepSet ↑B :=
    (indep_neighborFinset G d.tri a).mono (coe_subset.mpr inter_subset_left)
  obtain ⟨good, ht, hf, hc⟩ := forced_bounds G d hv sub hi sz
  obtain ⟨he1,he2⟩ := edge_bounds G d hv hh sub hi
  refine choose_complete G v d.deg p k _ sub sz good ?_
  intro b t eb et
  rw [split_eq]
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
    count_both G eb, count_both G et, count_seven G eb, count_seven G et,
    rows_sum eb, rows_sum et, pair, Bool.cond_eq_ite, Nat.beq_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, b_greedy G d hv ha ha7⟩, ?_⟩, he1⟩, he2⟩, ?_⟩, hf⟩, hc⟩
  · have e := neighbor_shift_gain_le G d.tri v 16 k d.bad hh ha
    rw [ha7] at e
    exact e
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (eb.mem_iff.mp hx)
    by_cases he : G.degree y = 7
    · exact .inr (good y (mem_toList.mp hy) he)
    · exact .inl (by simp [pair, he, Bool.eq_false_iff, Nat.beq_eq])
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (et.mem_iff.mp hx)
    exact ht y (mem_toList.mp hy)


/-! ### Local consistency (Lemma 5.5) -/

private theorem high_min (d : Data G p) (hv : v ∈ P G) :
    ∀ r ∈ high8 (profile G v), u G v ≤ r := by
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((high_rows G v).mem_iff.mp hr)
  rw [mem_toList] at hx
  obtain ⟨hr,h8⟩ := mem_inter.mp hx
  have ne : x ≠ v := fun e => mem_compl.mp hr (mem_insert.mpr (.inl e))
  have e := localDeg_residual_add G hr
  rw [(mp8 G).mp h8] at e
  let C := G.neighborFinset x ∩ G.neighborFinset v
  let A := G.neighborFinset v ∩ Q G
  have dis : Disjoint C A := by
    refine disjoint_left.mpr fun y hy h => ne (unique8 G d ((mq7 G).mp (mem_inter.mp h).2)
      h8 hv (mem_inter.mp hy).1 (mem_inter.mp h).1)
  have h : C ∪ A ⊆ G.neighborFinset v := union_subset inter_subset_right inter_subset_left
  have c := card_le_card h
  rw [card_union_of_disjoint dis, card_neighborFinset_eq_degree, (mp8 G).mp hv] at c
  change localDeg G (residual G v) x + C.card = 8 at e
  change A.card ≤ _
  omega

private theorem ubounds (d : Data G p) (hv : v ∈ P G)
    (hh : innerTwice G (residual G v) = 2 * (17+k)) :
    8 - u G v ≤ 73 + k - G.edgeFinset.card ∧
    5 * u G v ≤ G.edgeFinset.card - 17 - 8*(p+1) := by
  have e : u G v = ((G.neighborFinset v).filter fun x => G.degree x = 7).card := by
    unfold u localDeg
    congr 1
    ext; simp
  constructor
  · have h : (∑ x ∈ G.neighborFinset v, G.degree x) ≤
        (G.neighborFinset v).card * 6 + u G v := by
      rw [e, card_filter, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun x hx => ?_
      have h8 : G.degree x ≠ 8 := fun h => disjoint_left.mp (apart G d.ind hv) hx ((mp8 G).mpr h)
      have := d.deg x
      split <;> omega
    rw [card_neighborFinset_eq_degree, (mp8 G).mp hv] at h
    have := twice_card_edges_neighbor G d.tri v
    omega
  · let J := G.neighborFinset v ∩ Q G
    have hi : G.IsIndepSet ↑J :=
      (indep_neighborFinset G d.tri v).mono (coe_subset.mpr inter_subset_left)
    have h := move_cost G d (show J ⊆ Q G from inter_subset_right)
    rw [innerTwice_eq_zero G hi] at h
    have b := sum_le_card_nsmul J (fun x => localDeg G (P G) x) 1 (fun x hx =>
      seven_has_at_most_one_eight_neighbor G d ((mq7 G).mp (mem_inter.mp hx).2))
    rw [smul_eq_mul] at b
    change 5*J.card ≤ _
    omega

private theorem balanced_counts (d : Data G p) (hv : v ∈ P G)
    (ha : a ∈ G.neighborFinset v) (ha7 : G.degree a = 7) :
    2 ≤ (high8 (profile G v)).count 4 ∧
    2 + (if u G v ≤ 2 then 1 else 0) ≤ (U G).countP (fun w => Nat.ble w 2) := by
  have h := (eight_seven_edge_balanced G d hv ha ha7).2
  constructor
  · rw [List.count_eq_countP, rows_count (high_rows G v)]
    refine h.trans (card_le_card ?_)
    intro x hx
    have h8 := (mem_filter.mp hx).2.1
    have hr := other G d hv h8 (bal_other G ha hx)
    have e := localDeg_residual_add G hr
    rw [(mp8 G).mp h8, (mem_filter.mp hx).2.2.1] at e
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hr,h8⟩, beq_iff_eq.mpr (by omega)⟩
  · rw [rows_count (uperm G)]
    let F := (P G).filter fun x => Nat.ble (u G x) 2
    have sub : bal G v a ⊆ F := fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).2.1, Nat.ble_eq.mpr
        (balanced_eight_u_le_two G d hv ha ha7 hx)⟩
    split
    · rename_i he
      have hsub : insert v (bal G v a) ⊆ F :=
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hv,Nat.ble_eq.mpr he⟩, sub⟩
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (fun hx => bal_other G ha hx rfl)] at hc
      exact (Nat.add_le_add_right h 1).trans hc
    · exact (Nat.add_zero 2).le.trans (h.trans (card_le_card sub))

private theorem matches_root (d : Data G p) (hv : v ∈ P G)
    (hh : innerTwice G (residual G v) = 2 * (17+k)) :
    Matches8 p G.edgeFinset.card (Q G).card (U G) (u G v) k (profile G v) := by
  obtain ⟨hp, _, hk, hm, val, pass⟩ := root G d hv hh
  have count := root_count G d hv
  have eq : (Q G).card - count7 (low8 (profile G v)) = u G v := by omega
  obtain ⟨hd,hu⟩ := ubounds G d hv hh
  have cap := capacity G d hv
  have pos (h : 0 < u G v) :
      2 ≤ (high8 (profile G v)).count 4 ∧
      2 + (if u G v ≤ 2 then 1 else 0) ≤ (U G).countP (fun w => Nat.ble w 2) ∧
      checkBBool p k (high8 (profile G v)) (low8 (profile G v)) ((U G).sum - u G v) = true := by
    obtain ⟨a,ha⟩ := card_pos.mp h
    obtain ⟨hva,ha⟩ := mem_inter.mp ha
    have h7 := (mq7 G).mp ha
    have c := balanced_counts G d hv hva h7
    exact ⟨c.1, c.2, six_check G d hv hh hva h7⟩
  have four := (Nat.eq_zero_or_pos (u G v)).imp_right fun h => (pos h).1
  have localPass : LocalFilter8 p k G.edgeFinset.card (profile G v) := by
    refine ⟨greedy_low G d hv, (Q G).card, d.qlo, d.qhi, by omega, ?_⟩
    dsimp only
    rw [eq]
    exact ⟨high_min G d hv, hd, hu, four, (U G).sum - u G v,
      Nat.sub_le_sub_right (costs G d).1 _, cap,
      (Nat.eq_zero_or_pos (u G v)).imp_right fun h => (pos h).2.2⟩
  exact ⟨d8_local_filter_classified hp d.small hk d.upper hm val pass d.lower localPass,
    eq.symm, hd, hu, four, cap, fun h => (pos h).2⟩


/-! ### Global verification and the final symmetry contradiction (Lemmas 5.7–5.8) -/

private theorem symmetric_r (d : Data G p) {x y : V} (hx : x ∈ P G) (hy : y ∈ P G)
    (ne : x ≠ y) :
    localDeg G (residual G x) y = localDeg G (residual G y) x := by
  have e := localDeg_residual_add G (other G d hx hy ne.symm)
  have f := localDeg_residual_add G (other G d hy hx ne)
  rw [(mp8 G).mp hy, show localDeg G (G.neighborFinset x) y =
    localDeg G (G.neighborFinset y) x by unfold localDeg; rw [inter_comm]] at e
  rw [(mp8 G).mp hx] at f
  omega

private theorem finish (d : Data G p) (hv : v ∈ P G) : False := by
  have hp : 1 ≤ p := by
    obtain ⟨k,hh⟩ := exists_residual_k G d.tri d.bad v
    exact (root G d hv hh).1
  have sorted : (U G).Pairwise (· ≥ ·) := by
    apply List.Pairwise.imp (fun {a b : ℕ} => of_decide_eq_true (p := a ≥ b))
    apply List.pairwise_mergeSort
    · simp only [decide_eq_true_eq]
      intros
      omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      intros
      omega
  have len : (U G).length = p+1 := by
    rw [(uperm G).length_eq, List.length_map, length_toList, d.card]
  obtain ⟨hs,hc⟩ := costs G d
  have witness : ∀ w ∈ U G, ∃ k z, Matches8 p G.edgeFinset.card (Q G).card (U G) w k z := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((uperm G).mem_iff.mp hw)
    obtain ⟨k,hh⟩ := exists_residual_k G d.tri d.bad x
    exact ⟨k,profile G x,matches_root G d (mem_toList.mp hx) hh⟩
  obtain ⟨_,_,_,row,shape⟩ := d8_global_verify hp d.small d.qlo d.qhi sorted len hs hc witness
  have real (x) (hx : x ∈ P G) : ∃ k, finalShape8 (u G x) k (profile G x) := by
    obtain ⟨k,hh⟩ := exists_residual_k G d.tri d.bad x
    exact ⟨k, shape _ _ _ (matches_root G d hx hh)⟩
  have zeros : 1 < ((P G).filter fun x => u G x == 0).card := by
    rw [← rows_count (uperm G) (fun x => x == 0), row]
    decide
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp zeros
  obtain ⟨hx,ux⟩ := mem_filter.mp hx
  obtain ⟨hy,uy⟩ := mem_filter.mp hy
  obtain ⟨z,hz,uz⟩ := List.mem_map.mp ((uperm G).mem_iff.mp (show 3 ∈ U G by simp [row]))
  rw [mem_toList] at hz
  have three (t) (ht : t ∈ P G) (ut : (u G t == 0) = true) :
      t ∈ (H G z).filter (fun w => localDeg G (residual G z) w == 3) := by
    rw [beq_iff_eq] at ut
    have nt : t ≠ z := by intro e; rw [e,uz] at ut; contradiction
    obtain ⟨_,h⟩ := real t ht
    have hm : localDeg G (residual G t) z ∈ high8 (profile G t) :=
      (high_rows G t).mem_iff.mpr (List.mem_map.mpr ⟨z, mem_toList.mpr
        (mem_inter.mpr ⟨other G d ht hz nt.symm,hz⟩), rfl⟩)
    rw [(h.1 ut).2] at hm
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨other G d hz ht nt,ht⟩, beq_iff_eq.mpr ?_⟩
    rw [symmetric_r G d hz ht nt.symm]
    simpa using hm
  obtain ⟨_,h⟩ := real z hz
  have at_most : ((H G z).filter fun w => localDeg G (residual G z) w == 3).card ≤ 1 := by
    rw [← rows_count (high_rows G z) (fun x => x == 3), (h.2 uz).2]
    decide
  exact ne (card_le_one.mp at_most x (three x hx ux) y (three y hy uy))

end Eight

theorem no_counterexample_n4_max_eight (hn : Fintype.card V = 20)
    (ht : G.CliqueFree 3) (hbad : ¬ HasCut G 16) (v₀ : V)
    (hmax : ∀ x, G.degree x ≤ G.degree v₀) (hv₀ : G.degree v₀ = 8) : False := by
  have hd (x) : G.degree x ≤ 8 := (hmax x).trans hv₀.le
  by_cases hmin : ∀ x, 7 ≤ G.degree x
  · exact no_counterexample_n4_eight_min_ge_seven G hn ht hbad hd hmin ⟨v₀,hv₀⟩
  obtain ⟨w,hw⟩ := not_forall.mp hmin
  obtain ⟨p,d⟩ := Eight.prepare G hn ht hbad hd hv₀ (lt_of_not_ge hw)
  exact Eight.finish G d ((Eight.mp8 G).mpr hv₀)

end Erdos23
