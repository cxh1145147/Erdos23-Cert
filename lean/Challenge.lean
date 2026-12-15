module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic

/-!
# Erdős Problem #23 for `n ≤ 3` and Tight `C_5` Blow-Up Lower Bounds for All `n`

Erdős Problem #23 asks whether every triangle-free simple graph on `5 * n`
vertices can be made bipartite by deleting at most `n ^ 2` edges.

This minimal challenge module states:
1. The upper bounds for `n ∈ {0, 1, 2, 3}` (0, 5, 10, and 15 vertices),
   bundled as `erdos_23_le_three`.
2. The matching tight lower bound via the balanced `C_5` blow-up for every
   natural number `n`, including `blowupC5_tight`, `erdos_23_tight_all`,
   and the concrete instances `erdos_23_n2_tight`, `erdos_23_n3_tight`,
   and `erdos_23_n5_tight`.

All definitions match `FormalConjectures/ErdosProblems/23.lean` in
`google-deepmind/formal-conjectures`.
-/

@[expose] public section

open SimpleGraph

namespace Erdos23

open scoped Classical in
/--
The fixed-`n` instance of Erdős Problem 23 on `Fin (5 * n)`:
every triangle-free graph on `5 * n` vertices can be made bipartite
by deleting at most `n ^ 2` edges.
-/
def Erdos23At (n : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin (5 * n))), G.CliqueFree 3 →
    ∃ (H : SimpleGraph (Fin (5 * n))),
      H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2

open scoped Classical in
/--
The tightness statement at `n`: there exists a triangle-free graph on `5 * n` vertices
such that every bipartite subgraph misses at least `n ^ 2` edges.
-/
def Erdos23TightAt (n : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin (5 * n))), G.CliqueFree 3 ∧
    ∀ (H : SimpleGraph (Fin (5 * n))),
      H ≤ G → H.IsBipartite → n ^ 2 ≤ (G.edgeFinset \ H.edgeFinset).card

/--
The balanced blow-up of the 5-cycle `C_5` with parts of size `n`, matching
`FormalConjectures/ErdosProblems/23.lean`.
-/
def blowupC5 (n : ℕ) : SimpleGraph (ZMod 5 × Fin n) :=
  SimpleGraph.fromRel fun (i, _) (j, _) => i + 1 = j ∨ j + 1 = i

open scoped Classical in
/--
The general tightness statement for `blowupC5 n`.
-/
def BlowupC5TightStmt : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (H : SimpleGraph (ZMod 5 × Fin n)),
      H ≤ blowupC5 n → H.IsBipartite →
        n ^ 2 ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card

theorem erdos_23_n0 : Erdos23At 0 := by sorry

theorem erdos_23_n1 : Erdos23At 1 := by sorry

theorem erdos_23_n2 : Erdos23At 2 := by sorry

theorem erdos_23_n3 : Erdos23At 3 := by sorry

theorem erdos_23_le_three : ∀ n ≤ 3, Erdos23At n := by sorry

theorem blowupC5_cliqueFree_three (n : ℕ) : (blowupC5 n).CliqueFree 3 := by sorry

theorem blowupC5_tight : BlowupC5TightStmt := by sorry

theorem erdos_23_tight_all (n : ℕ) : Erdos23TightAt n := by sorry

theorem erdos_23_n2_tight : Erdos23TightAt 2 := by sorry

theorem erdos_23_n3_tight : Erdos23TightAt 3 := by sorry

theorem erdos_23_n5_tight : Erdos23TightAt 5 := by sorry

end Erdos23
