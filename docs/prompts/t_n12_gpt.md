# 任务单（GPT）：补齐 Erdős #23 的 $n=0, 1, 2$ 形式化证明 `lean/Erdos23/CaseN12.lean`

你是本项目的主证明作者（GPT）。现在已拥有完整的 `CutBasic.lean`、`GreedyCut.lean`、`NeighborhoodFlip.lean`、`CaseN3.lean`、`BlowupC5.lean`，请创建并编译通过 **`lean/Erdos23/CaseN12.lean`**（置于 `namespace Erdos23` 下），顺手把 $n=0, 1, 2$ 全部闭合，形成 $n \le 3$ 全套定理。

## 目标定理（命名与签名严格对齐）

```lean
theorem erdos_23_n0 : Erdos23At 0
theorem hasCut_of_card_five {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 5) (ht : G.CliqueFree 3) : HasCut G 1
theorem erdos_23_n1 : Erdos23At 1
theorem hasCut_of_card_ten {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 10) (ht : G.CliqueFree 3) : HasCut G 4
theorem erdos_23_n2 : Erdos23At 2
theorem erdos_23_le_three : ∀ n ≤ 3, Erdos23At n
```

## 推荐极简证明思路（预计总计 100–160 行）

1. **`erdos_23_n0`**：`Fin 0` 上 `HasCut F 0` 平凡成立，再用 `erdos23At_of_hasCut 0`。
2. **`hasCut_of_card_five`（5 顶点，删边 $\le 1$）**：
   - 取最大度点 $v$：
     - 若 `G.degree v ≤ 1`，对空独立集调用 `greedy_extension` 得 `HasCut G 0`（进而 `HasCut G 1`）。
     - 若 `2 ≤ G.degree v`，则 `(residual G v).card ≤ 2`，任意 2 点集合内 `innerTwice G R ≤ 2`，故邻域割直接给 `HasCut G 1`。
3. **`hasCut_of_card_ten`（10 顶点，删边 $\le 4$）**：
   - 反设 `hbad : ¬ HasCut G 4`。取最大度点 $v$。
   - **$D \ge 5$**：`(residual G v).card ≤ 4`，小 Mantel 界（4 点无三角形图 `innerTwice G R ≤ 8`，与 `GreedyCut.lean` 中 `innerTwice_le_eighteen` 同一套 10 行写法）直接给 `HasCut G 4`，矛盾！
   - **$D \le 3$**：用 `neighborhood_flip_bound G ht v 4 k hbad hh`（此时 `innerTwice G R = 2 * (5 + k)`，`R.card = 9 - D ≥ 6`），配合两条极简自然数逐点不等式（`omega`/`decide` 一行）：
     - 对 $r \le d \le 2$：`4 * r ≤ r * (2 * r - d) + 4`（给 `R.card * k ≥ 4 * (10 + 2k) - 4 * R.card`，对 $D=0,1,2$ 立刻矛盾；或直接用 $D \le 1$ 贪心 + $D=2$ 时 `7k ≥ 12 + 8k`）；
     - 对 $r \le d \le 3$：`3 * r ≤ r * (2 * r - d) + 4`（$D=3, |R|=6$ 时直接给 `6k ≥ 3 * (10 + 2k) - 24 = 6 + 6k`，一步矛盾！）。
   - **$D = 4$**：
     - 先用 `greedy_remaining_bound` 排除 4-4 边（若 `G.Adj a b` 且 `deg a = deg b = 4`，剩 2 点每点 `deg/2 ≤ 2`，和 `≤ 4` 矛盾！），故 4 度点集合 `P = univ.filter (fun x => 4 ≤ G.degree x)` 是独立集；
     - 再用 `P` 与 `N(v)` 做 `greedy_remaining_bound`（剩余 `6 - |P|` 个点度数 `≤ 3`，每点 `deg/2 ≤ 1`），得 `5 ≤ 6 - |P|`，故 `|P| ≤ 1`，即 `residual G v` 中所有点度数 `≤ 3`！
     - 于是对 `R = residual G v`（`|R| = 5`）直接套用 $d \le 3$ 的 `3 * r ≤ r * (2 * r - d) + 4`，立得 `5k ≥ 3 * (10 + 2k) - 20 = 10 + 6k`，一步矛盾！
4. **`erdos_23_le_three`**：对 `n ≤ 3` 拆成 `0, 1, 2, 3` 分别调用 `erdos_23_n0`, `erdos_23_n1`, `erdos_23_n2`, `erdos_23_n3`。

## 严格约束
1. **只允许创建/编辑 `lean/Erdos23/CaseN12.lean`**；严禁修改 `Spec.lean` 及其他已有文件（合入 `Erdos23.lean`、`AuditAxioms.lean`、`verify_all.ps1` 由 Gemini 独立完成）。
2. **严禁使用 `sorry`、`admit`、`axiom`、`native_decide`、`implemented_by`、`unsafe`**。
3. 完成后请在 `lean/` 目录运行 `lake build Erdos23.CaseN12` 并自查 `#print axioms`，确认零报错、零警告且仅依赖 `[propext, Classical.choice, Quot.sound]`。
