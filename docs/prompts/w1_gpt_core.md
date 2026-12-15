# Wave 1 任务单（GPT）：实现 `Erdos23At 3` 核心基础三件套

你是本项目的主证明作者（GPT）。你的方案报告（已归档至 `docs/n3_proof_plan.md`）已通过 Gemini 独立数学审查（全部逻辑与 5 条逐点不等式 100% 核验通过）。

本轮请实现并编译通过核心基础三件套（严格遵循 `docs/n3_proof_plan.md` 第 6.1–6.3 节设计）：

1. **`lean/Erdos23/CutBasic.lean`**
   - 定义 `localDeg`、`innerTwice`、`costTwice`、`HasCut`。
   - 证明 `innerTwice` 与 `costTwice` 的偶性（例如 `even_innerTwice`、`even_costTwice`），确保 `¬ HasCut G b` 能推出 `2 * (b + 1) ≤ costTwice G S` 并提取精确整数 `k` 满足 `innerTwice G R = 2 * (b + 1 + k)`。
   - 证明规格桥接定理：
     ```lean
     theorem hasCut_to_bipartite {V : Type} [Fintype V] (G : SimpleGraph V) {b : ℕ}
         (hc : HasCut G b) :
         ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ b
     ```
   - 证明后续分支用到的基础计数恒等式（如对独立集 `A = N(v)` 和 `R = (insert v A)ᶜ`：`costTwice G A = innerTwice G R`、`2 * G.edgeFinset.card = ...`、`∑ x ∈ R, G.degree x = ...`、`innerTwice G (residual G u) + innerTwice G (residual G v) = ...` 对相邻点 `u v`）。

2. **`lean/Erdos23/GreedyCut.lean`**
   - 证明部分二染色贪心扩展引理：
     ```lean
     theorem greedy_extension {V : Type} [Fintype V] (G : SimpleGraph V)
         (A B : Finset V) (hdisj : Disjoint A B)
         (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
         HasCut G (∑ x ∈ (A ∪ B)ᶜ, G.degree x / 2)
     ```
   - 证明 `edge_degree_sum_le_eleven`（15 顶点、无三角形、`¬ HasCut G 9`、最大度 `≤ 7` 时，任意边两端度数和 `≤ 11`），以及高度顶点集合 `P = {x | 6 ≤ G.degree x}` 是独立集。
   - 顺手提供一个小 Mantel 引理（给 `D ≥ 8` 用）：任意无三角形图在至多 6 个顶点的集合 `R` 上满足 `innerTwice G R ≤ 18`（即 `≤ 2 * 9`，可以直接复用 Mathlib 的 `SimpleGraph.CliqueFree` / Turán 或几行初等证明，只要零 `sorry` 即可）。

3. **`lean/Erdos23/NeighborhoodFlip.lean`**
   - 定义 `residual`、`gain`。
   - 证明：
     - `independent_gain_le`
     - `weighted_neighbor_sum`
     - `neighborhood_flip_bound`
     - 顺便提供单点翻转推论 `gain_le_of_mem_residual`（单个 `x ∈ R` 满足 `gain G R x ≤ k`）。

## 严格约束
1. **只允许创建/编辑** `lean/Erdos23/CutBasic.lean`、`lean/Erdos23/GreedyCut.lean`、`lean/Erdos23/NeighborhoodFlip.lean`。
2. **严禁修改** `lean/Erdos23/Spec.lean`、`lean/Erdos23/Sanity.lean`、`lean/Erdos23/FlipArithmetic.lean`（DeepSeek 正在并行写）、`lean/Erdos23.lean`、`lean/AuditAxioms.lean`、`scripts/*`。
3. **严禁使用 `sorry`、`admit`、`axiom`、`native_decide`、`implemented_by`、`unsafe`**。
4. 写完后请在 `lean/` 目录运行：
   `lake build Erdos23.CutBasic Erdos23.GreedyCut Erdos23.NeighborhoodFlip`
   确保全部零错误、零 `sorry` 编译通过，并简要汇报实际导出的定理名与行数。
