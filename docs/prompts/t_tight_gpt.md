# 任务单（GPT）：形式化补全 Erdős #23 紧性下界 `lean/Erdos23/BlowupC5.lean`

你是本项目的主证明作者（GPT）。`erdos_23_n3 : Erdos23At 3` 已完成并通过全套门禁审计；现在请补全 `Spec.lean` 中冻结的一般紧性下界，并由此导出对所有 $n$（特别是 $n=3$）的 `Erdos23TightAt` 定理。

请创建并编译通过 **`lean/Erdos23/BlowupC5.lean`**（置于 `namespace Erdos23` 下），包含以下目标定理：

1. **无三角形性**：
   ```lean
   theorem blowupC5_cliqueFree_three (n : ℕ) : (blowupC5 n).CliqueFree 3
   ```
2. **一般下界（严格匹配 `Spec.lean` 中的 `BlowupC5TightStmt`）**：
   ```lean
   theorem blowupC5_tight : BlowupC5TightStmt
   -- 即：∀ (n : ℕ), 0 < n → ∀ (H : SimpleGraph (ZMod 5 × Fin n)),
   --   H ≤ blowupC5 n → H.IsBipartite → n ^ 2 ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card
   ```
   *(注：其实不依赖 `0 < n` 也成立，只需匹配 `BlowupC5TightStmt` 即可。)*
3. **传输到 `Fin (5 * n)` 的紧性定理**：
   ```lean
   theorem erdos_23_tight_all (n : ℕ) : Erdos23TightAt n

   theorem erdos_23_n3_tight : Erdos23TightAt 3 :=
     erdos_23_tight_all 3
   ```

## 推荐极简数学思路（仅供参考，你可按最简洁的 Lean 4 方式实现）
- 对 `H.IsBipartite` 取出 2-染色 `c : ZMod 5 × Fin n → Fin 2`（或 `Bool`）。
- 记 $a_i = |\{x : \mathrm{Fin}\, n \mid c(i, x) = 0\}| \le n$，跨 $(i, i+1)$ 的同色边（必不在 `H` 中）恰有 $a_i a_{i+1} + (n - a_i)(n - a_{i+1})$ 条，5 条 $C_5$ 边对应的边集互不相交。
- 利用多线性单调性：函数 $F(a_0,\dots,a_4) = \sum_{i \in \mathrm{ZMod}\, 5} \bigl(a_i a_{i+1} + (n - a_i)(n - a_{i+1})\bigr)$ 对每个 $a_i \in [0, n]$ 均是线性的，逐步把每个 $a_i$ 替换为 $0$ 或 $n$ 后总和不增；当全部 $a_i \in \{0, n\}$ 时，因 5 为奇数，必存在相邻 $i, i+1$ 满足 $a_i = a_{i+1}$，该对即贡献 $n^2$，故总同色边 $\ge n^2$！
- 对 `erdos_23_tight_all n`：构造 `e : ZMod 5 × Fin n ≃ Fin (5 * n)`（例如 `ZMod.finEquiv` 或 `Fintype.equivFinOfCardEq`），用 `SimpleGraph.map e.toEmbedding`（或 `comap e.symm`）把 `blowupC5 n` 搬到 `Fin (5 * n)`，保持 `CliqueFree 3`、`IsBipartite` 及 `(G.edgeFinset \ H.edgeFinset).card` 不变即可（注意 `n = 0` 平凡成立）。

## 严格约束
1. **只允许创建/编辑 `lean/Erdos23/BlowupC5.lean`**；严禁修改 `Spec.lean`、`Sanity.lean`、`CutBasic.lean`、`GreedyCut.lean`、`NeighborhoodFlip.lean`、`FlipArithmetic.lean`、`CaseN3.lean`、`Erdos23.lean`、`AuditAxioms.lean`、`scripts/*`（合入与总门禁由 Gemini 独立执行）。
2. **严禁使用 `sorry`、`admit`、`axiom`、`native_decide`、`implemented_by`、`unsafe`**。
3. 完成后请在 `lean/` 目录运行 `lake build Erdos23.BlowupC5` 并自查 `#print axioms`，确认零报错、零警告且仅依赖 `[propext, Classical.choice, Quot.sound]`。
