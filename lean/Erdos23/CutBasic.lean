module

public import Erdos23.Spec

/-! Counting edges of cuts and of the residual graph of a vertex. -/

@[expose] public section

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

noncomputable def localDeg (S : Finset V) (x : V) : ℕ :=
  (G.neighborFinset x ∩ S).card

noncomputable def innerTwice (S : Finset V) : ℕ :=
  ∑ x ∈ S, localDeg G S x

noncomputable def costTwice (S : Finset V) : ℕ :=
  innerTwice G S + innerTwice G Sᶜ

def HasCut (b : ℕ) : Prop :=
  ∃ S : Finset V, costTwice G S ≤ 2 * b

/-- Vertices outside the closed neighborhood of `v`. -/
noncomputable def residual (v : V) : Finset V :=
  (insert v (G.neighborFinset v))ᶜ

theorem localDeg_le_degree (S : Finset V) (x : V) : localDeg G S x ≤ G.degree x :=
  card_le_card inter_subset_left

theorem localDeg_union {S T : Finset V} (hd : Disjoint S T) (x : V) :
    localDeg G (S ∪ T) x = localDeg G S x + localDeg G T x := by
  unfold localDeg
  rw [inter_union_distrib_left, card_union_of_disjoint
    (hd.mono inter_subset_right inter_subset_right)]

theorem localDeg_add_compl (S : Finset V) (x : V) :
    localDeg G S x + localDeg G Sᶜ x = G.degree x := by
  rw [← localDeg_union G disjoint_compl_right, Finset.union_compl]
  simp [localDeg, card_neighborFinset_eq_degree]

/-- Count ordered adjacent pairs in both orders, weighting the second endpoint. -/
theorem sum_neighbor_inter (S T : Finset V) (w : V → ℕ) :
    (∑ y ∈ S, ∑ x ∈ G.neighborFinset y ∩ T, w x) =
      ∑ x ∈ T, localDeg G S x * w x := by
  calc
    _ = ∑ y ∈ S, ∑ x ∈ T, if x ∈ G.neighborFinset y then w x else 0 := by
      simp_rw [sum_ite_mem, inter_comm T]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have h (y : V) : x ∈ G.neighborFinset y ↔ y ∈ G.neighborFinset x := by
        rw [mem_neighborFinset, mem_neighborFinset, adj_comm]
      simp_rw [h, sum_ite_mem]
      simp [localDeg, inter_comm S]

theorem innerTwice_union {S T : Finset V} (hd : Disjoint S T) :
    innerTwice G (S ∪ T) = innerTwice G S + innerTwice G T +
      2 * ∑ x ∈ S, localDeg G T x := by
  have h : (∑ x ∈ S, localDeg G T x) = ∑ x ∈ T, localDeg G S x := by
    simpa [localDeg] using sum_neighbor_inter G S T (fun _ => 1)
  unfold innerTwice
  rw [sum_union hd]
  simp_rw [localDeg_union G hd, sum_add_distrib]
  omega

theorem innerTwice_eq_zero {S : Finset V} (hi : G.IsIndepSet ↑S) :
    innerTwice G S = 0 := by
  refine sum_eq_zero fun x hx => card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp ?_)
  refine disjoint_left.mpr fun y hy hyS => ?_
  have hxy := (G.mem_neighborFinset x y).mp hy
  exact hi hx hyS hxy.ne hxy

theorem innerTwice_insert {S : Finset V} {x : V} (hx : x ∉ S) :
    innerTwice G (insert x S) = innerTwice G S + 2 * localDeg G S x := by
  have h := innerTwice_union G (disjoint_singleton_left.mpr hx)
  have hz : innerTwice G {x} = 0 := innerTwice_eq_zero G (by simp [IsIndepSet])
  simpa [hz] using h

theorem even_innerTwice (S : Finset V) : Even (innerTwice G S) := by
  induction S using Finset.induction_on with
  | empty => simp [innerTwice]
  | @insert x S hx ih =>
    rw [innerTwice_insert G hx]
    exact ih.add (even_two_mul _)

theorem even_costTwice (S : Finset V) : Even (costTwice G S) :=
  (even_innerTwice G S).add (even_innerTwice G Sᶜ)

theorem costTwice_lower_bound {b : ℕ} (hbad : ¬ HasCut G b) (S : Finset V) :
    2 * (b + 1) ≤ costTwice G S := by
  have h : ¬ costTwice G S ≤ 2 * b := fun h => hbad ⟨S, h⟩
  obtain ⟨k, hk⟩ := even_costTwice G S
  omega

private theorem twice_card_sdiff (H : SimpleGraph V) :
    2 * (G.edgeFinset \ H.edgeFinset).card = ∑ x, (G \ H).degree x := by
  refine Eq.trans ?_ (G \ H).sum_degrees_eq_twice_card_edges.symm
  congr 1
  apply congrArg Finset.card
  ext e
  simp

private def crossingGraph (S : Finset V) : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ (x ∈ S ∧ y ∉ S ∨ x ∉ S ∧ y ∈ S)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun p => .inr p.symm) (fun p => .inl p.symm)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }

/-- Keep exactly the crossing edges. Count deleted edges by their two endpoints. -/
theorem hasCut_to_bipartite {b : ℕ} (hc : HasCut G b) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ b := by
  obtain ⟨S, hS⟩ := hc
  let H := crossingGraph G S
  have hb : H.IsBipartiteWith (S : Set V) (S : Set V)ᶜ :=
    ⟨disjoint_compl_right, fun _ _ h => h.2⟩
  refine ⟨H, fun _ _ h => h.1, hb.isBipartite, ?_⟩
  refine Nat.le_of_mul_le_mul_left ((twice_card_sdiff G H).trans_le ?_) (by decide)
  refine Eq.trans_le ?_ hS
  rw [← sum_add_sum_compl S]
  unfold costTwice innerTwice
  congr 1
  · refine sum_congr rfl fun x hx => congrArg Finset.card ?_
    ext y
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset, sdiff_adj]
    simp only [H, crossingGraph, hx, true_and, not_true_eq_false, false_and, or_false]
    tauto
  · refine sum_congr rfl fun x hx => congrArg Finset.card ?_
    ext y
    have hxn : x ∉ S := mem_compl.mp hx
    rw [mem_inter, mem_compl, mem_neighborFinset, mem_neighborFinset, sdiff_adj]
    simp only [H, crossingGraph, hxn, false_and, not_false_eq_true, true_and, false_or]
    tauto

/-- Specialize the generic bridge to the frozen specification. On `Fin`, the
concrete equality test used by the specification gives the same edge difference
as the classical equality test used in the generic theorem. -/
theorem erdos23At_of_hasCut (n : ℕ)
    (hc : ∀ F : SimpleGraph (Fin (5 * n)), F.CliqueFree 3 → HasCut F (n ^ 2)) :
    Erdos23At n := by
  intro F ht
  obtain ⟨H, hle, hb, hcard⟩ := hasCut_to_bipartite F (hc F ht)
  refine ⟨H, hle, hb, Eq.trans_le (congrArg Finset.card ?_) hcard⟩
  ext e
  simp only [mem_sdiff]

theorem indep_neighborFinset (ht : G.CliqueFree 3) (v : V) :
    G.IsIndepSet ↑(G.neighborFinset v) := by
  simpa [neighborFinset_def] using G.isIndepSet_neighborSet_of_triangleFree ht v

theorem disjoint_neighborFinsets (ht : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  refine disjoint_left.mpr fun x hux hvx => ?_
  have h := (G.mem_neighborFinset v x).mp hvx
  exact indep_neighborFinset G ht u ((G.mem_neighborFinset u v).mpr huv) hux h.ne h

theorem card_residual (v : V) :
    (residual G v).card = Fintype.card V - (G.degree v + 1) := by
  rw [residual, card_compl, card_insert_of_notMem (G.notMem_neighborFinset_self v),
    card_neighborFinset_eq_degree]

theorem compl_neighborFinset (v : V) : (G.neighborFinset v)ᶜ = insert v (residual G v) := by
  rw [residual, compl_insert, insert_erase (mem_compl.mpr (G.notMem_neighborFinset_self v))]

theorem localDeg_residual_add {v x : V} (hx : x ∈ residual G v) :
    localDeg G (residual G v) x + localDeg G (G.neighborFinset v) x = G.degree x := by
  have h : ¬ G.Adj x v := fun h => mem_compl.mp hx (mem_insert_of_mem
    ((G.mem_neighborFinset v x).mpr h.symm))
  have he : localDeg G (G.neighborFinset v)ᶜ x = localDeg G (residual G v) x := by
    apply congrArg Finset.card
    rw [compl_neighborFinset]
    ext y
    by_cases hy : y = v
    · simp [hy, mem_neighborFinset, h]
    · simp [hy]
  rw [add_comm, ← he, localDeg_add_compl]

theorem costTwice_neighborFinset (ht : G.CliqueFree 3) (v : V) :
    costTwice G (G.neighborFinset v) = innerTwice G (residual G v) := by
  have hv : v ∉ residual G v := by simp [residual]
  have hz : localDeg G (residual G v) v = 0 := by
    refine card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr ?_))
    exact fun x hx hxR => mem_compl.mp hxR (mem_insert_of_mem hx)
  rw [costTwice, innerTwice_eq_zero G (indep_neighborFinset G ht v),
    compl_neighborFinset, innerTwice_insert G hv, hz]
  omega

theorem exists_residual_k (ht : G.CliqueFree 3) {b : ℕ} (hbad : ¬ HasCut G b) (v : V) :
    ∃ k : ℕ, innerTwice G (residual G v) = 2 * (b + 1 + k) := by
  have h := costTwice_lower_bound G hbad (G.neighborFinset v)
  rw [costTwice_neighborFinset G ht] at h
  obtain ⟨n, hn⟩ := even_innerTwice G (residual G v)
  exact ⟨n - (b + 1), by omega⟩

/-- The degree sum on one side counts every crossing edge once. -/
theorem twice_card_edges (S : Finset V) :
    2 * G.edgeFinset.card = costTwice G S + 2 * ∑ x ∈ S, localDeg G Sᶜ x := by
  have h := innerTwice_union G (disjoint_compl_right (a := S))
  rw [Finset.union_compl] at h
  have hu : innerTwice G univ = 2 * G.edgeFinset.card := by
    simpa [innerTwice, localDeg, card_neighborFinset_eq_degree] using
      G.sum_degrees_eq_twice_card_edges
  rw [← hu, h, costTwice]

theorem twice_card_edges_neighbor (ht : G.CliqueFree 3) (v : V) :
    2 * G.edgeFinset.card = innerTwice G (residual G v) +
      2 * ∑ x ∈ G.neighborFinset v, G.degree x := by
  have h := twice_card_edges G (G.neighborFinset v)
  rw [costTwice_neighborFinset G ht] at h
  have hz := innerTwice_eq_zero G (indep_neighborFinset G ht v)
  unfold innerTwice at hz
  simp_rw [← localDeg_add_compl G (G.neighborFinset v), sum_add_distrib, hz, zero_add]
  exact h

theorem sum_degrees_residual (ht : G.CliqueFree 3) (v : V) :
    2 * ((∑ x ∈ residual G v, G.degree x) + G.degree v) =
      2 * G.edgeFinset.card + innerTwice G (residual G v) := by
  have h := sum_add_sum_compl (G.neighborFinset v) (fun x => G.degree x)
  have hv : v ∉ residual G v := by simp [residual]
  rw [compl_neighborFinset, sum_insert hv, sum_degrees_eq_twice_card_edges] at h
  have he := twice_card_edges_neighbor G ht v
  omega

theorem sum_degrees_residual_eq (ht : G.CliqueFree 3) (v : V) {h : ℕ}
    (hh : innerTwice G (residual G v) = 2 * h) :
    (∑ x ∈ residual G v, G.degree x) = G.edgeFinset.card + h - G.degree v := by
  have hs := sum_degrees_residual G ht v
  omega

theorem innerTwice_residual_add_of_adj (ht : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    innerTwice G (residual G u) + innerTwice G (residual G v) =
      2 * ∑ x ∈ (G.neighborFinset u ∪ G.neighborFinset v)ᶜ, G.degree x := by
  have h := sum_add_sum_compl (G.neighborFinset u ∪ G.neighborFinset v) (fun x => G.degree x)
  rw [sum_union (disjoint_neighborFinsets G ht huv), sum_degrees_eq_twice_card_edges] at h
  have hu := twice_card_edges_neighbor G ht u
  have hv := twice_card_edges_neighbor G ht v
  omega

end Erdos23
