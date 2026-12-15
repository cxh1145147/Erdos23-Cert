module

public import Erdos23.Spec
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! The balanced blow-up of the pentagon contains `n²` edge-disjoint pentagons. -/

@[expose] public section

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

theorem erdos_23_n2_tight : Erdos23TightAt 2 :=
  erdos_23_tight_all 2

theorem erdos_23_n3_tight : Erdos23TightAt 3 :=
  erdos_23_tight_all 3

theorem erdos_23_n5_tight : Erdos23TightAt 5 :=
  erdos_23_tight_all 5

end Erdos23
