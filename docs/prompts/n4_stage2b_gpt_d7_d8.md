# Stage 2B Final Proof Strike: Closing the Last Two Open Cases ($D = 7, \delta \le 6$ and $D = 8, \delta \le 6$) at $N = 20, b = 16$

You are the lead proof architect on `Erdos23-Cert` (`feat/n4` branch). We are **ONLY TWO NON-REGULAR CASES AWAY** from a complete, enumeration-free, purely combinatorial Lean-4-ready proof of **Erdős Problem #23 at $n = 4$ ($|V| = 20, D_2(G) \le 16$)**!

## Verified Closed Cases So Far (See `docs/n4_theory_scan.md` and `docs/n4_stage2a_d9_d6.md`)
- $D \le 5$: ✅ Closed
- $D = 6$ (ALL cases, including non-regular $k = 6$): ✅ Closed (independently verified!)
- $D = 7, \delta = 7$ (7-regular): ✅ Closed (1-line via Two-Step Flip Eq. (11)!)
- $D = 8, \delta \ge 7$ (all $m \ge 73$): ✅ Closed
- $D = 9$ (ALL cases): ✅ Closed (independently verified!)
- $D = 10$: ✅ Closed
- $D \ge 11$: ✅ Closed

## Crucial New Empirical Evidence from DeepSeek's 50,000-Graph Targeted Search (`docs/n4_targeted_report.md`)
Please inspect `docs/n4_targeted_report.md` (especially Windows 3 and 4) before designing your proofs:
- **Window 1 ($D = 6, k = 6$)**: DeepSeek confirmed real graphs with $\alpha_w(R_v) = 6 = k_v$ exist at $m = 59, S = 8, W = 16$ — proving that your Stage 2A **Two-Step Flip Lemma** (`Lemma 1.4`, $75 \le 71$) was genuinely essential!
- **Window 3 ($D = 7, \delta \le 6, 55 \le m \le 69$, 15,445 graphs)**: Many graphs survive single-step flips (`Eq. 5-6`) at a single degree-$7$ root (e.g., $e(R_v) = 23, k_v = 6, \alpha_w = 5$, codegree `{3: 12}`, yet exact $D_2 = 3$!). So single-step flips at one root alone are NOT enough.
- **Window 4 ($D = 8, \delta \le 6, m \le 72, |P_8| \le 6, P_8$ independent, 22,364 graphs)**: 11 graphs survived single-step flips across ALL $v \in P_8$ (all having $|P_8| = 1, m \in [59, 63], k_v = 5, \alpha_w = 5$). **HOWEVER, 0 / 120 of the tightest Window 4 graphs survived your Edge-Anchored MaxCut constraint (`2 MaxCut(G[T_uv]) <= k_u + k_v`) — every single one violated it by 6 to 13 edges!**

## Your Mission in Stage 2B

Assume $G = (V, E)$ is a triangle-free simple graph on $|V| = 20$ vertices with $\neg\,\mathrm{HasCut}(G, 16)$. Use ONLY elementary combinatorial tools amenable to Lean 4 (finite counting, greedy cuts & edge-subtracted refinements `Eq. 7-9`, edge-anchored MaxCut `2 MaxCut(G[T_uv]) <= k_u + k_v`, single-step flip `Eq. 5-6`, **Two-Step Flip `Eq. 10-13`**, **Multi-Vertex Two-Step Flip `Eq. 49`**, **Combined $f + g$ linear inequalities**, **Weighted Ramsey $R(3,3) \le 6, R(3,4) \le 9$**, **Root Switching** to another vertex/independent set, shortest odd cycle / codegree bounds). ZERO graph enumeration, ZERO SAT/SDP, ZERO flag algebras!

### Key New Weapon to Exploit Immediately: Combined $(f, g)$ Pointwise Linear Inequalities!
At ANY vertex $v$ of degree $d_v$ with residual $R = R_v$ ($|R| = 19 - d_v$, $e(R) = 17 + k$):
1. Single-step flip: $\sum_{x \in R} f(r_x, d_x) \le (19 - d_v) k$, where $f(r, d) = r(2r - d)_+$.
2. Two-step flip: $\sum_{x \in R} g(r_x, d_x) \le (d_v - 1) k + m - 17$, where $g(r, d) = (d - r)(2r - d + 2)_+$.
3. Note that **$f + g$ has almost ZERO blind spots!** For $d \le 7$, $f(r, d) + g(r, d)$ is strictly positive whenever $2r \ge d - 1$ (even at $(3, 6)$ where $g = 6$, $(3, 7)$ where $g = 4$, $(4, 7)$ where $f+g = 13$, $(4, 8)$ where $g = 8$)!
4. **CHECK COMBINED LINEAR INEQUALITIES** of the form:
   $$\alpha r \le \lambda f(r, d) + \mu g(r, d) + \beta d + c + c' \mathbf{1}_{d \ge d_0}$$
   for BOTH $D = 7$ and $D = 8$! (Use Python in your read-only session to optimize $(\alpha, \lambda, \mu, \beta, c, c')$ over the finite integer domain $0 \le r \le d \le D$ — just like linear programming over a 36-point finite grid — and immediately see what exact bounds on $m$ and $k$ fall out!)
5. Also test **Root-Averaging / Best-Root Selection** (like Lemma 8.1 for $D = 6$!) AND **Edge-Anchored Cuts** (`e(T_uv) <= k_u + k_v` and `2 MaxCut(G[T_uv]) <= k_u + k_v`) AND **General Independent Set Cuts** (`IndependentFlip` + `TwoStepFlip` on a maximum independent set $A$ of size $\alpha \ge D$)!
   - Notice specifically for **$D = 8, \delta \le 6$**: if $|P_8|$ is small (e.g. $|P_8| = 1$ or $2$, like ALL 11 survivors in DeepSeek's Window 4!), then almost every vertex has degree $\le 7$, so $m$ is small ($m \le 63$) — or if we pick a root of degree $7$ or $6$ (or use $P_8$-weighted $(f, g)$ linear bounds + edge-anchored cuts), how fast does $D = 8, \delta \le 6$ collapse?!

### Target 1: Complete (or Maximum Possible) Closure of Case $D = 7, \delta \le 6$ ($m \le 69$)
- First check what combined $(f, g)$ pointwise inequalities give on $m$ and $k$ for $D = 7$!
- Establish lower/upper bounds on $m$, root selection (e.g. minimum $k_v$ among degree-$7$ vertices or best vertex), and close as much as possible — ideally **100% of $D = 7$**!
- Verify every claimed lemma against DeepSeek's Window 3 hard graphs in `docs/n4_targeted_report.md`!

### Target 2: Complete (or Maximum Possible) Closure of Case $D = 8, \delta \le 6$ ($m \le 72, |P_8| \le 6, P_8$ independent)
- First check what combined $(f, g)$ pointwise inequalities give on $m$, $k$, and $p = |P_8 \cap R|$ for $D = 8$!
- Combine with $k_v = m - 73 + \sum_{u \sim v}(7 - d_u)$, edge-anchored `2 MaxCut(G[T_uv]) <= k_u + k_v`, and root-switching / Two-Step Flip Eq. (49).
- Close as much as possible — ideally **100% of $D = 8$**!
- Verify every claimed lemma against DeepSeek's Window 4 hard graphs in `docs/n4_targeted_report.md`!

## Output Format & Honesty Requirement
- Produce a crystal-clear, Lean-4-ready proof document.
- For every branch you close, give **complete, zero-gap elementary proofs** (every pointwise inequality explicitly certified on its finite $(r, d)$ grid).
- If any narrow subcase of $D = 7$ or $D = 8$ STILL resists closure after thorough analysis, **do NOT hand-wave** — state the exact remaining parameter box and the exact obstruction so we can target it cleanly in a focused Stage 2C strike!
