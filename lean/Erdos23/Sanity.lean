/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The n = 1 tightness proof is adapted from erdos_23.variants.n1_tight:
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/23.lean#L49-L70
-/

import Erdos23.Spec
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Stage 0 Sanity Theorem

Verifies that the Lean 4 + Mathlib + `AuditAxioms` pipeline compiles and passes
strict kernel checks with zero `sorry` and standard axioms only.
-/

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
