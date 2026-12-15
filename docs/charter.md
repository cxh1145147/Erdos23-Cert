# Erdos23-Cert 项目章程与路线图

> **历史规划说明：** 本文档为 Stage 0 启动前的初始路线图草案；当前仓库已升级至 Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) 并完成 $n \le 3$ 上界与全自然数吹胀下界形式化，最新状态与验证方式请以 [`README.md`](../README.md) 为准。

## 1. 目标陈述（TCB 冻结规格）

本项目以 `lean/Erdos23/Spec.lean` 为**唯一可信基线（Trusted Computing Base, TCB）**，严格对齐 `google-deepmind/formal-conjectures` 中 `FormalConjectures/ErdosProblems/23.lean` 的声明：

- **`Erdos23At (n : ℕ) : Prop`**：任意 `5 * n` 顶点的无三角形简单图 `G`，存在子图 `H ≤ G` 满足 `H.IsBipartite` 且 `(G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2`。
- **`Erdos23Conjecture : Prop`**：对一切 `n : ℕ`，`Erdos23At n` 成立（与官方 `theorem erdos_23` 类型严格等价）。
- **`blowupC5 (n : ℕ)`**：$C_5$ 的均匀吹大（`ZMod 5 × Fin n`），用于刻画下界紧性。

> **铁律：** 未经核验方（Gemini）与用户明确同意，禁止任何协作方修改 `lean/Erdos23/Spec.lean` 中已有定义的语义。

## 2. 阶梯式研究与形式化路线图（草案，待正式启动时锁定优先级）

正式开干前先预留清晰的阶段划分，便于逐步积累可复用 Lean 4 基础设施，避免一步登天：

1. **Stage 0 — 框架与冒烟基线（当前阶段）**
   - 搭建独立 Lean 4 (`v4.24.0`) + Mathlib 项目、TCB 规格、公理白名单门禁、三方调用脚本。
   - 跑通 `Sanity.lean`（`erdos_23_n1_tight`），确保从编译到 `#print axioms` 审计零障碍。
2. **Stage 1 — 基础引理库与热身定理**
   - `erdos_23_n1`（$n=1$，5 顶点无三角形图至多删 1 边变二分图）。
   - `blowupC5_cliqueFree_three` 与 `blowupC5_tight`（对所有 $n > 0$，证明 $n^2$ 界紧）。
   - 最大割 / 删边数基础等价转换（`IsBipartite` $\leftrightarrow$ 存在 2-染色 $\leftrightarrow$ 存在割 `(A, B)` 的外部边集）。
3. **Stage 2 — 小规模精确情况形式化（$n=2, 3, \dots$）**
   - 利用最大割等价表述 + 邻域独立集约化（无三角形图中任意点的邻域必为独立集！）+ 有限搜索/SAT 证书或结构分析，推进 $n=2$（10 顶点）、$n=3$（15 顶点）等的端到端 Lean 4 证明。
4. **Stage 3 — 已知全局/局部经典定理形式化**
   - 稠密情形（如 Erdős–Győri–Simonovits 边界）或稀疏情形（如最大度/边数较小时的直接删边上界）。
   - 将全局问题规约为尚存缺口的中等密度区间，评估能否借助计算机证书或新组合思路进一步收紧界或冲击更大 $n$。

## 3. 验收门禁（所有正式合入必须满足）

1. `lake build` 零错误、无新增严重告警。
2. `lean/Erdos23/` 下所有正式证明文件严禁出现 `sorry`、`admit`、`axiom`、`implemented_by`、`unsafe`、`native_decide`（如需 `decide`，必须记录在审计说明中；默认禁止绕过内核的 `native_decide`）。
3. `lean/AuditAxioms.lean` 对所有声称完成的目标定理执行 `#print axioms`，结果必须严格落在白名单 `["propext", "Classical.choice", "Quot.sound"]` 内。
4. 每阶段产出需经核验方（Gemini）独立复查定理签名是否与 `Spec.lean` 严格一致，杜绝弱化条件或偷换定义。
