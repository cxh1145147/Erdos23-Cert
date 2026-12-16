# Stage 2A Proof Strike: Complete Elementary Closure of $D = 9$ and $D = 6$ at $N = 20, b = 16$

You are the lead proof architect on `Erdos23-Cert` (`feat/n4` branch). Building directly on your Stage 1 report (`docs/n4_theory_scan.md`), we are executing **Plan A**: close all remaining non-regular branches of Erdős Problem #23 at $n = 4$ ($|V| = 20, D_2(G) \le 16$) **completely on paper with Lean-4-ready, zero-gap elementary arguments** before writing Lean code.

Already closed on paper in Stage 1 (`docs/n4_theory_scan.md`):
- $D \ge 11$ (Mantel $|R| \le 8$)
- $D \le 4$ and $D = 5$ (pointwise flip averaging)
- $D = 10$ (bipartite $R$ coloring + shortest odd cycle $g = 5 \implies K_{2,2}$ greedy cut)
- $D = 6$ with $k_v \ne 6$ (including 6-regular via weighted Ramsey $R(3,4) = 9$)
- $D = 7$ (7-regular) and $D = 8, \delta \ge 7$

## Your Mission in Stage 2A (Two Complete Theorems + Bridge to Stage 2B)

Assume $G$ is a triangle-free simple graph on $|V| = 20$ vertices with $\neg\,\mathrm{HasCut}(G, 16)$ (every bipartition leaves $\ge 17$ monochromatic edges). Use ONLY elementary combinatorial tools amenable to Lean 4 (finite counting, `greedy_extension` and its edge-subtracted refinement, `independent_gain_le`, `neighborhood_flip_bound`, `IndependentFlip`, weighted Ramsey $R(3,3) \le 6$ / $R(3,4) \le 9$, shortest odd cycle, codegree / twin-vertex counting — ZERO graph enumeration, ZERO SAT/SDP, ZERO flag algebras).

### Target 1: Complete, Zero-Gap Proof of Case $D = 9$
In `docs/n4_theory_scan.md` §4.3, you reduced $D = 9$ to $|R| = 10$, $H = P_8 \cap R$ independent with $p = |H| \in \{3, 4\}$, $k \le 5$, $r_x \le 5$ for all $x \in R$, and:
$$4(4 - p) + 4a + z + 7b \le 2k,$$
where $z = |\{x \in H : r_x = 5\}|$, $a = \sum_{x \in H} (4 - r_x)_+$, and $b = |\{x \in L : r_x = 5\}|$ ($L = R \setminus H$).
Please **completely close EVERY remaining subcase of $D = 9$**, including:
1. **Explicitly closing $b \ge 1$** (where $p = 4, k \in \{4, 5\}, a = 0$): rigorously handle every case for the number of high-degree neighbors $|N_H(y)|$ of a vertex $y \in L$ with $r_y = 5$ (and its degree $d_G(y) \in \{5, 6, 7\}$, noting $d_G(u) + d_G(w) \le 15$ forbids $9$-$7$ edges, and checking single-vertex/independent-set flips, refined greedy cuts, and degree sums).
2. **Explicitly closing $b = 0$** (every $x \in L$ has $r_x \le 4$): trace EVERY remaining tuple $(p, k, a, z, q)$ with $3 \le p \le 4, 0 \le k \le 5$ to an explicit contradiction (you may use Python inside your read-only session to verify finite integer feasibility tables, AND provide a short, human-readable algebraic/combinatorial proof with ZERO gaps!).

### Target 2: Complete, Zero-Gap Proof of Case $D = 6$ (Closing the Last Remaining Subcase $k_v = 6$)
In `docs/n4_theory_scan.md` §5.2C, you already proved every $D = 6$ counterexample has $54 \le m \le 60$ and contains a degree-$6$ vertex $v$ with $e(R_v) = 23, k_v = 6$ (after eliminating $k_v \in \{0,1,2,3,4,5,7\}$).
Please **first double-check every step of your $k_v \in \{0..5, 7\}$ and $\min k_v \le 7$ reductions** (especially $k_v = 4$, $k_v = 5$, and $m = 54, q = 8$ — make sure there are zero hidden edge cases!), AND **completely close $k_v = 6$** ($54 \le m \le 59$, $|R| = 13$, $e(R) = 23$, $\sum_{x \in R} r_x = 46$, $\sum_{x \in R} w_x \ge 75 - m \ge 16$, weighted independent number $\alpha_w(R) \le 6$)!
Hint / angles to check for $D = 6, k_v = 6$:
- Notice $w_x = (2r_x - d_x)_+$ has $\sum_{x \in R} \lfloor w_x / 2 \rfloor \in \{7, 8\}$ AND $\alpha_w(R) \le 6$ (so with weights $s_x = \lfloor w_x / 2 \rfloor$, every independent set has $\sum_{x \in I} s_x \le 3$!).
- Wait: if $\sum_{x \in R} \lfloor w_x / 2 \rfloor = 8$, the weighted graph has total weight $8$ and NO independent set of weight $4$ — in a triangle-free graph, $8$ vertices with $\alpha \le 3$ has VERY rigid structure (remember the unique 8-vertex Ramsey$(3,4)$-critical graph is the Möbius ladder $M_8 = \mathrm{Cay}(\mathbb{Z}_8, \{\pm 1, 4\})$, wait: check if there are any other triangle-free graphs on $8$ vertices with $\alpha \le 3$, OR if the parity of odd $w_x$ / degree deficits $6 - d_x$ / edge count $e(R) = 23$ forces weight $\ge 9$ or forces an independent set of weight $\ge 7$ in the original $w_x$ weights!).
- Also check: what happens if you include the **odd-weight vertices** ($w_x$ odd $\iff d_x$ odd $\iff d_x \le 5$) directly in the weighted Ramsey bound on $w_x$ (total weight $W = \sum w_x \ge 16$, every independent set has weight $\le 6$)! Remember $R(3, 7) = 23$, while in a blown-up graph with repeated vertices of weight $w_x \ge 2$, the actual Ramsey threshold for $\alpha_w \le 6$ is MUCH smaller than $23$ (or switching root $v$ to another degree-$6$ vertex / using an edge-anchored cut `2 MaxCut(T) <= k_u + k_v` or a maximum independent set cut)!

### Target 3: Quick Structural Bridge to Stage 2B ($D = 7, \delta \le 6$ and $D = 8, \delta \le 6$)
At the end of your report, give a brief 1-page diagnostic noting:
- Whether the techniques that closed $D = 9$ and $D = 6$ carry over cleanly to $D = 7, \delta \le 6$ or $D = 8, \delta \le 6$;
- The exact highest-leverage theorem/lemma to target next in Stage 2B.

## Output Format
Produce a self-contained, mathematically airtight document containing:
1. **Self-contained Proof of Case $D = 9$** (structured as explicit Lemmas + Main Theorem, ready to translate to Lean 4).
2. **Self-contained Proof of Case $D = 6$** (including fully verified $k \le 5, k = 7$, root-selection bound $\min_{d(v)=6} k_v \le 7$, and complete proof of $k = 6$ — or if any tiny sub-subcase remains, pinpoint it with 100% honesty and zero hand-waving!).
3. **Bridge Notes for Stage 2B ($D = 7, 8$ non-regular)**.
