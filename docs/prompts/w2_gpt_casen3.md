# Wave 2 任务单（GPT）：实现 `lean/Erdos23/CaseN3.lean` 闭合 `Erdos23At 3`

Wave 1 全部 4 个模块均已通过联合编译与 Gemini 核验：
- `lean/Erdos23/FlipArithmetic.lean`（由 DeepSeek 实现，含 `flipTerm`、`flip_le_four`、`flip_le_five`、`flip_le_five_indep`、`flip_le_six_sharp`、`flip_le_seven`、`all_eq_three_of_sum_dev_le_one`）
- `lean/Erdos23/CutBasic.lean`（含 `erdos23At_of_hasCut`、`exists_residual_k`、`sum_degrees_residual`、`innerTwice_residual_add_of_adj` 等）
- `lean/Erdos23/GreedyCut.lean`（含 `greedy_extension`、`greedy_remaining_bound`、`edge_degree_sum_le_eleven`、`high_degree_independent`、`degree_le_seven`）
- `lean/Erdos23/NeighborhoodFlip.lean`（含 `gain`、`independent_gain_le`、`gain_le_of_mem_residual`、`neighborhood_flip_bound`）

## 本轮唯一目标

创建并编译通过 **`lean/Erdos23/CaseN3.lean`**，严格依据 `docs/n3_proof_plan.md` 完成全部最大度分支并闭合主定理：

```lean
theorem erdos_23_n3 : Erdos23At 3
```

建议内部结构：
1. `exists_indep_three`：对无三角形图和基数 `≥ 6` 的 `S : Finset V`，存在大小为 3 的独立集 `I ⊆ S`（直接证明，不引入大型 Ramsey 理论）。
2. 最大度分支排除（在 `Fintype.card V = 15`、`G.CliqueFree 3`、`¬ HasCut G 9` 下推出 `False`）：
   - `no_counterexample_max_le_four`（$D \le 4$）
   - `no_counterexample_max_five`（$D = 5$，含相邻 5-5 边与 5 度独立集两子分支）
   - `no_counterexample_max_six`（$D = 6$，调用 `flip_le_six_sharp` 与 `all_eq_three_of_sum_dev_le_one` 迫使 $k=2, \forall x \in R, r_x = 3$，取 $y \in P \cap R$ 的邻域得矛盾）
   - `no_counterexample_max_seven`（$D = 7$，调用 `flip_le_seven` 与高度独立集 $P$）
3. `hasCut_fifteen`：结合 `degree_le_seven`（排除 $D \ge 8$）与最大度顶点存在性，得出 `HasCut G 9`。
4. 主定理：
   ```lean
   theorem erdos_23_n3 : Erdos23At 3 :=
     erdos23At_of_hasCut 3 hasCut_fifteen
   ```

## 严格约束
1. **只允许创建/编辑 `lean/Erdos23/CaseN3.lean`**；严禁修改 `Spec.lean`、`Sanity.lean`、`CutBasic.lean`、`GreedyCut.lean`、`NeighborhoodFlip.lean`、`FlipArithmetic.lean`、`Erdos23.lean`、`AuditAxioms.lean`、`scripts/*`（最终导出与门禁登记由 Gemini 独立完成）。
2. **严禁使用 `sorry`、`admit`、`axiom`、`native_decide`、`implemented_by`、`unsafe`**。
3. 写完后请在 `lean/` 目录运行：
   `lake build Erdos23.CaseN3`
   并确认零错误、零警告、零禁用项，同时打印 `#print axioms Erdos23.erdos_23_n3` 自查仅依赖 `[propext, Classical.choice, Quot.sound]`。
