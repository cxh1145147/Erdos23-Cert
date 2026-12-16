# Theoretical Feasibility & Proof-Architecture Scan for Erdős Problem #23 at $n = 4$ ($|V| = 20$, $D_2(G) \le 16$)

You are the lead proof architect on `Erdos23-Cert` (`feat/n4` branch). We have already completed a kernel-verified, enumeration-free, purely combinatorial Lean 4 proof of Erdős Problem #23 for $n \le 3$ (`lean/Erdos23/CutBasic.lean`, `GreedyCut.lean`, `NeighborhoodFlip.lean`, `FlipArithmetic.lean`, `CaseN3.lean`, `CaseN12.lean`), published as `certxiv:2612.00112v5` (`TCB-0`).

Now we are investigating **$n = 4$**:
> Prove that every triangle-free simple graph $G$ on $|V| = 20$ vertices satisfies $D_2(G) \le 16$ (equivalently `HasCut G 16`), via a **purely combinatorial, enumeration-free, SAT-free, SDP/flag-algebra-free proof** that can be formalized cleanly in Lean 4.

Notice why $n = 4$ is mathematically significant: Balogh–Clemen–Lidický's global bound $D_2(G) \le N^2/23.5 = 50n^2/47$ gives $\lfloor 800/47 \rfloor = 17 > 16$ at $n = 4$, so $n = 4$ is the **first order** that does NOT follow by integrality from BCL's global bound.

Please inspect our existing Lean proof infrastructure (`lean/Erdos23/CutBasic.lean`, `GreedyCut.lean`, `NeighborhoodFlip.lean`, `CaseN3.lean`, `CaseN12.lean`) in read-only mode, and produce a rigorous, concrete mathematical feasibility study covering:

## 1. Exact Free Regimes at $N = 20, b = 16$
Verify exact numerical boundaries for every "free" elementary argument:
- Mantel on small residual: $D \ge 11 \implies |R_v| \le 8 \implies e(R_v) \le 16$.
- Half-edge greedy cut: $m \le 33 \implies \lfloor m/2 \rfloor \le 16$.
- Elementary Cauchy–Schwarz on average $e(R_v)$: $\frac{1}{20}\sum_v e(R_v) \le m - \frac{4m^2}{400} = m - \frac{m^2}{100}$ — confirm exact threshold $m \ge 79$ (and check if edge-variance / degree-regularity sharpens $m = 77, 78$!).
- **EFPS (1988) Theorem 1** (completely elementary double-counting/Cauchy–Schwarz): check the exact formula $\min\bigl(\frac{m}{2} - \frac{2m(2m^2-N^3)}{N^2(N^2-2m)},\; m - \frac{4m^2}{N^2}\bigr)$ at $N = 20$ across $34 \le m \le 78$ (where does it ALREADY give $< 17$, and what is its exact worst-case gap in the medium-density window?).
- Adjacent degree sum bound from `greedy_extension`: for each $D \in \{4, \dots, 10\}$, what exact upper bound on $d(u) + d(v)$ for $uv \in E(G)$ follows immediately from applying Lemma `greedy_extension` to $(N(u), N(v))$?

## 2. Exact Diagnosis of Our `n=3` Engine (`neighborhood_flip_bound`) at $N = 20, b = 16$
For each maximum-degree branch $D \in \{4, 5, 6, 7, 8, 9, 10\}$ ($|R| = 19 - D$, $e(R) = 17 + k$):
- Compute the exact best pointwise natural-number inequality $\alpha r \le f(r, d) + c + c'\mathbf{1}_{d \ge d_0}$ (where $f(r, d) = r\max(0, 2r - d)$) and the resulting linear constraint on $k$ and $p = |P_{d_0} \cap R|$.
- Classify **explicitly** which branches $D \in \{4, \dots, 10\}$:
  - (a) ALREADY close cleanly with `neighborhood_flip_bound` + `greedy_extension`,
  - (b) nearly close (state the exact numerical gap!), or
  - (c) fail outright (like $D = 8$, $|R| = 11$, where critical slope $\alpha = 11/2$ gives $11(34) = 374$ vs $11 \times 36 = 396$).

## 3. New Elementary Mechanisms to Close the Hard Branches (Especially $D = 6, 7, 8, 9, 10$)
Evaluate and test concrete algebraic inequalities for **at least four** candidate new elementary mechanisms (do NOT hand-wave; compute the exact constants at $N = 20, b = 16$!):
1. **General Independent-Set Base Cut + Local-Flip Averaging**: Notice `neighborhood_flip_bound` holds verbatim for ANY independent set $A$ of size $s$ (with $R = V \setminus A$, $|R| = 20 - s$)! Since $R(3,6) = 18 \le 20$, every 20-vertex triangle-free graph has $\alpha(G) \ge 6$ (and often $\alpha(G) \ge 8, 9, 10$). What happens when we take a maximum independent set $A$ (size $\alpha$) instead of $N(v)$ (size $D$), especially when $\alpha > D$ vs $\alpha = D$?
2. **Edge-Anchored / Two-Independent-Set Flip Gains**: Starting from a cut $(A, B)$ derived from an edge $uv$ ($N(u)$ on Left, $N(v)$ on Right, and a greedy/residual partition of $R_{uv} = V \setminus (N(u) \cup N(v))$), or averaging over ALL edges $uv$ (`e(R_u) + e(R_v)`), or applying **second-order / pair flips** (moving an independent set $I \subseteq R_v$ while also moving vertices of $N(v)$? Note $N(v)$ and $R_v$ can exchange vertices!).
3. **Inductive Reduction Using Already-Proved $a(15) = 9$ (or Intermediate $a(16), a(17), a(18), a(19)$)**:
   - Remember $a(15) = 9$ is ALREADY proved in `CaseN3.lean`! If $G$ has 5 vertices $S$ that can be peeled off with $\sum_{i=1}^5 \lfloor d_{G_i}(s_i)/2 \rfloor \le 7$, then $D_2(G) \le 9 + 7 = 16$ immediately! (For example, whenever $G$ has $\ge 5$ vertices of degree $\le 3$, or a small induced subgraph of low degrees!)
   - What if we ALSO prove $a(19) \le 14$ or $a(18) \le 13$ or $a(17) \le 11$ or $a(16) \le 10$? Check which intermediate $a(N)$ ($16 \le N \le 19$) follow from BCL / small-residual / flip averaging!
     WAIT — check $N = 16, b = 10$ ($|R| = 15 - D$, $e(R) = 11 + k$), $N = 17, b = 11$, $N = 18, b = 13$, $N = 19, b = 14$!
     Specifically, if $a(19) \le 14$ holds, then **$\delta(G) \ge 6$** follows in 1 line at $N = 20$ (eliminating ALL $m \le 59$ and $D \le 5$)! Is proving $a(16..19)$ sequentially easier than attacking $N = 20$ cold, or is $N = 19, b = 14$ just as hard?
4. **Structural / Stability / Minimum-Degree Regimes ($D = 7, 8$, Andrásfai–Erdős–Sós / $C_5$-homomorphism / non-bipartite odd-cycle structure)**:
   - Recall at $N = 20$: $\delta(G) \ge 9 \implies$ bipartite (Andrásfai–Erdős–Sós, whose proof is elementary!).
   - What about $\delta(G) = 7$ or $8$ (e.g., $\mathrm{And}(7)$ has $N=20, \delta=D=7, m=70, D_2=10$!), or $D = 8$ with $m \in [60, 78]$? Can an elementary shortest-odd-cycle / $C_5$-neighborhood argument (or $e(R_v)$ summed over a $C_5$!) crush $D = 8$ and $D = 7$?!
   - **CHECK THIS IDEA**: Take a $5$-cycle $v_0 v_1 v_2 v_3 v_4$ in $G$ (which MUST exist whenever $G$ is non-bipartite and has no $C_3$, unless girth $\ge 7$, and girth $\ge 7$ on 20 vertices has tiny $m \le \dots$!). Look at the 5 residual cuts $R_{v_0}, \dots, R_{v_4}$ or the 5 neighborhoods $N(v_0), \dots, N(v_4)$!

## 4. Deliverable
Output a crisp, structured report with:
1. **Branch-by-Branch Status Table for $D \in \{4..10\}$** under existing tools (exact equations & gaps).
2. **Ranked Assessment of the 4 Candidate New Mechanisms** (which ones actually close the algebraic gaps at $D = 6, 7, 8, 9, 10$, with explicit calculations!).
3. **Recommended Stage-2 Proof Architecture** (with realistic difficulty/risk assessment and exact next experiments to check against DeepSeek's 20-vertex hard-graph suite).
