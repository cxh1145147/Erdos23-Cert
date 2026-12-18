# Versioned Upstream Benchmark Comparison (`FormalConjectures/ErdosProblems/23.lean`)

This document archives abridged source excerpts of the upstream declarations, docstrings, and proof links from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
at pinned commit **`91804c04e56b45f7b1a8c398737b9df77a3118d8`**
(`FormalConjectures/ErdosProblems/23.lean`), supporting Section 1 and the benchmark comparison tables of our manuscripts.

- Upstream permalink:
  `https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/23.lean`
- Local frozen specification:
  `lean/Erdos23/Spec.lean` (LF-normalized SHA-256 `0e320fe891d047f43634df194928c5e5bc9884d3682fd5ada63ac0efaa462737`)

---

## 1. Upstream Header & Catalogue References (Lines 19–28)

```lean
/-!
# Erdős Problem 23

*References:*
* [erdosproblems.com/23](https://www.erdosproblems.com/23)
* [OEIS A389646](https://oeis.org/A389646)
* [Balogh-Clemen-Lidicky, Max Cuts in Triangle-free Graphs](https://arxiv.org/abs/2103.14179)
* [McKay, Extremal graphs for bipartization of triangle-free graphs](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)
-/
```

## 2. Existing Linked `n = 1` Upper Bound (Lines 36–47)

```lean
@[category test, AMS 5,
  formal_proof using lean4 at
    "https://github.com/YuguangTong/formal-conjectures-proofs/blob/c6e4b131d584b2ea3cf4d2a8510c80ccc1cbacda/FormalConjecturesProofs/Erdos23/SmallCases.lean#L32"]
theorem erdos_23.variants.n1 :
    ∀ (G : SimpleGraph (Fin 5)), G.CliqueFree 3 → ∃ (H : SimpleGraph (Fin 5)),
        H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 1 := by
  sorry
```

- Local match: `Erdos23.Erdos23At 1` (definitionally equal via `5 * 1 = 5`), proved as `Erdos23.erdos_23_n1` in `lean/Erdos23/CaseN12.lean`.

## 3. Baseline `n = 1` Tightness Proof (Lines 49–70)

```lean
open scoped Classical in
/--
There exists a triangle-free graph on $5$ vertices such that at least $1$ edge must be removed
to make it bipartite. This shows the bound in `erdos_23.variants.n1` is tight.
-/
@[category test, AMS 5]
theorem erdos_23.variants.n1_tight :
    ∃ (G : SimpleGraph (Fin 5)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 5)),
        H ≤ G → H.IsBipartite → 1 ≤ (G.edgeFinset \ H.edgeFinset).card := by
  refine ⟨cycleGraph 5, by unfold CliqueFree; decide +kernel, fun H hHG hH => ?_⟩
  ...
```

- Local match: `Erdos23.Erdos23TightAt 1`, adapted as `Erdos23.erdos_23_n1_tight` in `lean/Erdos23/Sanity.lean` (with Apache 2.0 attribution to lines 49–70), and independently implied by `Erdos23.erdos_23_tight_all 1`.

## 4. Upstream `n = 5` Statements & Commentary (Lines 72–97)

```lean
/--
Every triangle-free graph on $25$ vertices can be made bipartite by removing at most $25$
edges.

This is the $n = 5$ case of Erdős Problem 23.  It follows from the high-density range of
Balogh-Clemen-Lidicky together with McKay's complete catalogue of the 23-vertex extremal
graphs for bipartization of triangle-free graphs.
-/
@[category research solved, AMS 5]
theorem erdos_23.variants.n5 :
    ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 → ∃ (H : SimpleGraph (Fin 25)),
        H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  sorry

/--
There exists a triangle-free graph on $25$ vertices such that at least $25$ edges must be
removed to make it bipartite.  The balanced blow-up of $C_5$ with five parts of size $5$
witnesses this.
-/
@[category research solved, AMS 5]
theorem erdos_23.variants.n5_tight :
    ∃ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 25)),
        H ≤ G → H.IsBipartite → 25 ≤ (G.edgeFinset \ H.edgeFinset).card := by
  sorry
```

- Note: `erdos_23.variants.n5_tight` is implied locally for every $n \in \mathbb{N}$ by `Erdos23.erdos_23_tight_all 5` in `lean/Erdos23/BlowupC5.lean`; upstream `23.lean @ 91804c04` provides no separate upper-bound declarations for $n \in \{2, 3, 4\}$.

## 5. Balanced $C_5$ Blow-Up & Linked Tightness Proof (Lines 105–119)

```lean
def blowupC5 (n : ℕ) : SimpleGraph (ZMod 5 × Fin n) :=
  SimpleGraph.fromRel fun (i, _) (j, _) => i + 1 = j ∨ j + 1 = i

@[category test, AMS 5,
  formal_proof using lean4 at
    "https://github.com/YuguangTong/formal-conjectures-proofs/blob/c6e4b131d584b2ea3cf4d2a8510c80ccc1cbacda/FormalConjecturesProofs/Erdos23/SmallCases.lean#L100"]
theorem blowupC5_tight (n : ℕ) (_hn : 0 < n) (H : SimpleGraph (ZMod 5 × Fin n))
    (hH : H ≤ blowupC5 n) (hBip : H.IsBipartite) :
    n ^ 2 ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card := by
  sorry
```

- Local match: `Erdos23.blowupC5` and `Erdos23.BlowupC5TightStmt`, proved as `Erdos23.blowupC5_tight` in `lean/Erdos23/BlowupC5.lean` via $n^2$ pairwise edge-disjoint pentagons.

## 6. General Open Conjecture (Lines 121–131)

```lean
@[category research open, question, AMS 5]
theorem erdos_23 :
    ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
        ∃ (H : SimpleGraph V),
          H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n^2 := by
  sorry
```

- Local match: recorded verbatim as `def Erdos23.Erdos23Conjecture : Prop` in `lean/Erdos23/Spec.lean` (specification only; not proved here).

---

## 7. Primary-Source Excerpt for Erdős (1976, p. 173, Problem 5)

Direct verification from the scanned proceedings PDF archived at the Rényi Institute
(`https://users.renyi.hu/~p_erdos/1976-36.pdf`, p. 173, Problem 5 — *Proc. 5th British Combinatorial Conf., 1975*, Congressus Numerantium XV, Utilitas Mathematica Publishing, Winnipeg, 1976, pp. 169–192):

> "5. Let $G$ be a graph of $5n$ vertices which contains no triangle. Is it true that $G$ can be made bipartite by the omission of (at most) $n^2$ edges? Is it true that $G$ can contain at most $n^5$ pentagons? It is easy to see that if true then these are best possible."

---

## 8. Primary-Source Excerpt for Erdős, Faudree, Pach, and Spencer (1988, p. 87)

Direct verification from the reprinted JCTB article archived at the Rényi Institute
(`https://users.renyi.hu/~p_erdos/1988-12.pdf`, *Journal of Combinatorial Theory, Series B* 45(1), 1988, pp. 86–98, DOI `10.1016/0095-8956(88)90057-3`):

- **Theorem 1 (p. 87)** establishes the density-dependent upper bound $\min\bigl(\frac{m}{2} - \frac{2m(2m^2-n^3)}{n^2(n^2-2m)},\; m - \frac{4m^2}{n^2}\bigr)$ for every triangle-free graph on $n$ vertices and $m$ edges (leading to $n^2/18 + n/2$ in Corollary 2.6, p. 91).
- **Theorem 2 (p. 87)** proves that there exists a calculable constant $\varepsilon > 0$ such that every triangle-free graph on $n$ vertices can be made bipartite by omitting at most $(1/18 - \varepsilon + o(1))n^2$ edges.
- **Historical attribution passage (p. 87, immediately following Theorem 2)**:
  > "According to a long-standing conjecture of Erdős (see [3, 4, 8]), in the last assertion, $(1/18 - \varepsilon)n^2$ can be replaced by $n^2/25$. This bound, if valid, would be best possible."
