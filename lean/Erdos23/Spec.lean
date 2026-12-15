module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic

/-!
# Erdős Problem 23 — Frozen TCB Specification

This file is the **Trusted Computing Base (TCB)** for `Erdos23-Cert`.
All statements are aligned strictly with `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/23.lean`).

Do NOT weaken hypotheses or modify definitions in this file without explicit
reviewer (Gemini) and user approval.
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
The official statement of Erdős Problem 23 (matching `FormalConjectures/ErdosProblems/23.lean`):
every triangle-free graph on `5 * n` vertices (over any finite type `V` with `card V = 5 * n`)
can be made bipartite by deleting at most `n ^ 2` edges.
-/
def Erdos23Conjecture : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      ∃ (H : SimpleGraph V),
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

end Erdos23
