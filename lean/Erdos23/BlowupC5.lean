import Erdos23.Spec
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The balanced blow-up of the pentagon contains `n²` edge-disjoint pentagons. -/

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

theorem blowupC5_cliqueFree_three (n : ℕ) : (blowupC5 n).CliqueFree 3 := by
  have proj {u v : ZMod 5 × Fin n} (h : (blowupC5 n).Adj u v) :
      u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 :=
    h.2.elim id Or.symm
  have noTriangle : ∀ i j k : ZMod 5,
      (i + 1 = j ∨ j + 1 = i) → (i + 1 = k ∨ k + 1 = i) →
      (j + 1 = k ∨ k + 1 = j) → False := by decide
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp hs
  exact noTriangle u.1 v.1 w.1 (proj huv) (proj huw) (proj hvw)

variable {n : ℕ}

/-- The pentagon indexed by `(a,b)` visits positions `a,b,a,b,a+b` in successive
parts, where the addition is modulo `n`. -/
private def vertex (p : Fin n × Fin n) (i : ZMod 5) : ZMod 5 × Fin n :=
  (i, ![p.1, p.2, p.1, p.2, p.1 + p.2] i)

private theorem vertex_adj (p : Fin n × Fin n) (i : ZMod 5) :
    (blowupC5 n).Adj (vertex p i) (vertex p (i + 1)) := by
  refine ⟨fun h => ?_, Or.inl (Or.inl rfl)⟩
  exact (show ∀ j : ZMod 5, j ≠ j + 1 by decide) i (congrArg Prod.fst h)

/-- Two consecutive positions determine the index of the pentagon. -/
private theorem index_eq {p q : Fin n × Fin n} (i : ZMod 5)
    (h : vertex p i = vertex q i)
    (h' : vertex p (i + 1) = vertex q (i + 1)) : p = q := by
  have h₁ := congrArg Prod.snd h
  have h₂ := congrArg Prod.snd h'
  fin_cases i
  · exact Prod.ext h₁ h₂
  · exact Prod.ext h₂ h₁
  · exact Prod.ext h₁ h₂
  · change p.2 = q.2 at h₁
    change p.1 + p.2 = q.1 + q.2 at h₂
    rw [h₁] at h₂
    exact Prod.ext (add_right_cancel h₂) h₁
  · change p.1 + p.2 = q.1 + q.2 at h₁
    change p.1 = q.1 at h₂
    rw [h₂] at h₁
    exact Prod.ext h₂ (add_left_cancel h₁)

private theorem same_color (c : ZMod 5 → Fin 2) : ∃ i, c i = c (i + 1) := by
  have odd : ∀ a b c d e : Fin 2, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
    intro a b c d e
    omega
  by_contra! h
  exact odd (c 0) (c 1) (c 2) (c 3) (c 4) (h 0) (h 1) (h 2) (h 3) (h 4)

/-- In any copy of the blow-up, choose one edge missed by `H` from each pentagon.
A shared edge would have to run in the same direction around the five parts,
so its two endpoints would recover the same index. -/
private theorem missing_edges {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (f : blowupC5 n ↪g G) {H : SimpleGraph V} (hb : H.IsBipartite) :
    n ^ 2 ≤ (G.edgeFinset \ H.edgeFinset).card := by
  obtain ⟨c⟩ := hb
  choose i hi using fun p : Fin n × Fin n => same_color (fun j => c (f (vertex p j)))
  let edge (p : Fin n × Fin n) := s(f (vertex p (i p)), f (vertex p (i p + 1)))
  rw [pow_two, ← Fintype.card_fin n, ← Fintype.card_prod, ← card_univ]
  refine card_le_card_of_injOn edge ?_ ?_
  · intro p _
    refine mem_sdiff.mpr ⟨mem_edgeFinset.mpr ((G.mem_edgeSet).mpr ?_), ?_⟩
    · exact f.map_adj_iff.mpr (vertex_adj p (i p))
    · intro he
      exact c.valid ((H.mem_edgeSet).mp (mem_edgeFinset.mp he)) (hi p)
  · intro p _ q _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h, h'⟩ | ⟨h, h'⟩
    · have h₁ := f.injective h
      have h₂ := f.injective h'
      have hij : i p = i q := congrArg Prod.fst h₁
      rw [hij] at h₁ h₂
      exact index_eq (i q) h₁ h₂
    · have noReverse : ∀ j k : ZMod 5, j = k + 1 → j + 1 = k → False := by decide
      exact (noReverse (i p) (i q) (congrArg Prod.fst (f.injective h))
        (congrArg Prod.fst (f.injective h'))).elim

theorem blowupC5_tight : BlowupC5TightStmt := by
  intro n _ H _ hb
  exact missing_edges (n := n) SimpleGraph.Embedding.refl hb

theorem erdos_23_tight_all (n : ℕ) : Erdos23TightAt n := by
  let e : ZMod 5 × Fin n ≃ Fin (5 * n) :=
    Fintype.equivFinOfCardEq (by simp [ZMod.card])
  let f := SimpleGraph.Iso.map e (blowupC5 n)
  refine ⟨(blowupC5 n).map e.toEmbedding, ?_, fun H _ hb => missing_edges f.toEmbedding hb⟩
  exact CliqueFree.comap ⟨⟨f.symm.toHom, f.symm.injective⟩⟩ (blowupC5_cliqueFree_three n)

theorem erdos_23_n3_tight : Erdos23TightAt 3 :=
  erdos_23_tight_all 3

/-- The five edges of the `p`-th pentagon in `blowupC5 n`. -/
def pentagonEdges (n : ℕ) (p : Fin n × Fin n) : Finset (Sym2 (ZMod 5 × Fin n)) :=
  Finset.univ.image fun i : ZMod 5 => s(vertex p i, vertex p (i + 1))

private theorem pentagon_edge_inj {n : ℕ} {p q : Fin n × Fin n} {i j : ZMod 5}
    (heq : s(vertex p i, vertex p (i + 1)) = s(vertex q j, vertex q (j + 1))) :
    p = q ∧ i = j := by
  rcases Sym2.eq_iff.mp heq with ⟨h, h'⟩ | ⟨h, h'⟩
  · have hij : i = j := congrArg Prod.fst h
    subst hij
    exact ⟨index_eq i h h', rfl⟩
  · have noReverse : ∀ a b : ZMod 5, a = b + 1 → a + 1 = b → False := by decide
    exact (noReverse i j (congrArg Prod.fst h) (congrArg Prod.fst h')).elim

private theorem exists_pentagon_of_step {n : ℕ} (i : ZMod 5) (x y : Fin n) :
    ∃ p : Fin n × Fin n, vertex p i = (i, x) ∧ vertex p (i + 1) = (i + 1, y) := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ m =>
    fin_cases i
    · exact ⟨(x, y), rfl, rfl⟩
    · exact ⟨(y, x), rfl, rfl⟩
    · exact ⟨(x, y), rfl, rfl⟩
    · refine ⟨(y - x, x), rfl, ?_⟩
      exact Prod.ext rfl (sub_add_cancel y x)
    · refine ⟨(y, x - y), ?_, rfl⟩
      exact Prod.ext rfl (add_sub_cancel y x)

/-- The `n²` pentagons are pairwise edge-disjoint, each contains `5` edges, their disjoint
union is the entire edge set of `blowupC5 n`, and `(blowupC5 n).edgeFinset.card = 5 * n ^ 2`. -/
theorem blowupC5_pentagon_partition (n : ℕ) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin n × Fin n)) (pentagonEdges n) ∧
    (∀ p : Fin n × Fin n, (pentagonEdges n p).card = 5) ∧
    Finset.univ.biUnion (pentagonEdges n) = (blowupC5 n).edgeFinset ∧
    (blowupC5 n).edgeFinset.card = 5 * n ^ 2 := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n × Fin n)) (pentagonEdges n) := by
    intro p _ q _ hpq
    exact Finset.disjoint_left.mpr fun e hep heq => by
      rcases mem_image.mp hep with ⟨i, _, rfl⟩
      rcases mem_image.mp heq with ⟨j, _, hj⟩
      exact hpq (pentagon_edge_inj hj.symm).1
  have hcard : ∀ p : Fin n × Fin n, (pentagonEdges n p).card = 5 := by
    intro p
    rw [pentagonEdges, card_image_of_injective]
    · simp [ZMod.card]
    · intro i j hij
      exact (pentagon_edge_inj hij).2
  have hunion : Finset.univ.biUnion (pentagonEdges n) = (blowupC5 n).edgeFinset := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, pentagonEdges, mem_image, mem_edgeFinset]
    constructor
    · rintro ⟨p, i, rfl⟩
      exact (blowupC5 n).mem_edgeSet.mpr (vertex_adj p i)
    · refine Sym2.ind (fun u v huv => ?_) e
      have hadj : (blowupC5 n).Adj u v := (blowupC5 n).mem_edgeSet.mp huv
      rcases hadj.2.elim id Or.symm with hstep | hstep
      · obtain ⟨p, hp1, hp2⟩ := exists_pentagon_of_step u.1 u.2 v.2
        refine ⟨p, u.1, ?_⟩
        have hu : vertex p u.1 = u := hp1.trans (Prod.eta u)
        have hv : vertex p (u.1 + 1) = v := by
          rw [hp2]
          exact Prod.ext hstep rfl
        rw [hu, hv]
      · obtain ⟨p, hp1, hp2⟩ := exists_pentagon_of_step v.1 v.2 u.2
        refine ⟨p, v.1, ?_⟩
        have hv : vertex p v.1 = v := hp1.trans (Prod.eta v)
        have hu : vertex p (v.1 + 1) = u := by
          rw [hp2]
          exact Prod.ext hstep rfl
        rw [hv, hu, Sym2.eq_swap]
  refine ⟨hdisj, hcard, hunion, ?_⟩
  rw [← hunion, card_biUnion (fun p hp q hq hpq => hdisj hp hq hpq)]
  simp [hcard, pow_two, Nat.mul_comm]

/-- Deleting the `n²` edges between parts `4` and `0` leaves a bipartite blow-up of `P₅`,
establishing exact deletion attainment `((blowupC5 n).edgeFinset \ H.edgeFinset).card = n ^ 2`. -/
theorem blowupC5_upper_exact (n : ℕ) :
    ∃ H : SimpleGraph (ZMod 5 × Fin n),
      H ≤ blowupC5 n ∧ H.IsBipartite ∧
      ((blowupC5 n).edgeFinset \ H.edgeFinset).card = n ^ 2 := by
  let partCol : ZMod 5 → Fin 2 := ![0, 1, 0, 1, 0]
  let col : ZMod 5 × Fin n → Fin 2 := fun v => partCol v.1
  let H : SimpleGraph (ZMod 5 × Fin n) :=
    { Adj := fun u v => (blowupC5 n).Adj u v ∧ col u ≠ col v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  refine ⟨H, fun _ _ h => h.1, ⟨⟨col, fun h => h.2⟩⟩, ?_⟩
  let join40 : Finset (Sym2 (ZMod 5 × Fin n)) :=
    Finset.univ.image fun p : Fin n × Fin n => s(((4 : ZMod 5), p.1), ((0 : ZMod 5), p.2))
  refine Eq.trans (congrArg Finset.card (a₂ := join40) ?_) ?_
  · ext e
    refine Sym2.ind (fun u v => ?_) e
    simp only [mem_sdiff, mem_edgeFinset, SimpleGraph.mem_edgeSet, join40, mem_image,
      mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hnot⟩
      have hcol : partCol u.1 = partCol v.1 := by
        by_contra hne
        exact hnot ⟨hadj, hne⟩
      have hparts : ∀ i j : ZMod 5,
          (i + 1 = j ∨ j + 1 = i) → partCol i = partCol j →
          (i = 4 ∧ j = 0) ∨ (i = 0 ∧ j = 4) := by
        intro i j hij hEq
        rcases hij with rfl | rfl
        · fin_cases i
          · exfalso; exact absurd hEq (by decide)
          · exfalso; exact absurd hEq (by decide)
          · exfalso; exact absurd hEq (by decide)
          · exfalso; exact absurd hEq (by decide)
          · exact Or.inl ⟨rfl, rfl⟩
        · fin_cases j
          · exfalso; exact absurd hEq (by decide)
          · exfalso; exact absurd hEq (by decide)
          · exfalso; exact absurd hEq (by decide)
          · exfalso; exact absurd hEq (by decide)
          · exact Or.inr ⟨rfl, rfl⟩
      rcases hparts u.1 v.1 (hadj.2.elim id Or.symm) hcol with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine ⟨(u.2, v.2), ?_⟩
        rw [show ((4 : ZMod 5), u.2) = u from Prod.ext hu.symm rfl,
            show ((0 : ZMod 5), v.2) = v from Prod.ext hv.symm rfl]
      · refine ⟨(v.2, u.2), ?_⟩
        rw [show ((4 : ZMod 5), v.2) = v from Prod.ext hv.symm rfl,
            show ((0 : ZMod 5), u.2) = u from Prod.ext hu.symm rfl, Sym2.eq_swap]
    · rintro ⟨p, hp⟩
      rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
        refine ⟨⟨fun h => (by decide : (4 : ZMod 5) ≠ 0) (congrArg Prod.fst h),
          Or.inl (Or.inl (by decide))⟩, ?_⟩
        rintro ⟨_, hne⟩
        exact hne rfl
      · rw [← h1, ← h2]
        refine ⟨⟨fun h => (by decide : (0 : ZMod 5) ≠ 4) (congrArg Prod.fst h),
          Or.inr (Or.inl (by decide))⟩, ?_⟩
        rintro ⟨_, hne⟩
        exact hne rfl
  · rw [card_image_of_injective]
    · simp [pow_two]
    · intro p q hpq
      rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hp1 := congrArg Prod.snd h1
        have hp2 := congrArg Prod.snd h2
        exact Prod.ext hp1 hp2
      · exact ((by decide : (4 : ZMod 5) ≠ 0) (congrArg Prod.fst h1)).elim

end Erdos23
