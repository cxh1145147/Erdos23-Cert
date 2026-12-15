module

public import Erdos23.Spec
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Stage 0 Sanity Theorem

Verifies that the Lean 4 + Mathlib + `AuditAxioms` pipeline compiles and passes
strict kernel checks with zero `sorry` and standard axioms only.

Attribution: The `n = 1` tightness proof below is adapted from
`erdos_23.variants.n1_tight` (Copyright 2026 The Formal Conjectures Authors,
Apache License 2.0):
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/23.lean#L49-L70
-/

@[expose] public section

open SimpleGraph

namespace Erdos23

open scoped Classical in
/--
Tightness for `n = 1`: `cycleGraph 5` is triangle-free and not bipartite, so any
bipartite subgraph must omit at least `1` edge.
-/
theorem erdos_23_n1_tight : Erdos23TightAt 1 := by
  refine ⟨cycleGraph 5, ?_, fun H hHG hH => ?_⟩
  · unfold CliqueFree
    decide +kernel
  · by_contra hcon
    have h0 := Finset.card_eq_zero.1 (Nat.lt_one_iff.1 (not_le.1 hcon))
    have hsub := Finset.sdiff_eq_empty_iff_subset.1 h0
    rw [Finset.subset_iff] at hsub
    simp only [mem_edgeFinset] at hsub
    have hGH : cycleGraph 5 ≤ H := edgeSet_subset_edgeSet.1 fun _ he => hsub he
    obtain rfl : H = cycleGraph 5 := le_antisymm hHG hGH
    have h2 := hH.chromaticNumber_le
    rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)] at h2
    exact absurd h2 (by decide)

end Erdos23
