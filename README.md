# Erdos23-Cert

Lean 4 and Mathlib (both v4.35.0) proofs of **Erdős Problem #23 for $n \le 5$**. The sharp bounds on 5, 10, 15, 20 and 25 vertices are respectively 1, 4, 9, 16 and 25. The balanced five-cycle blow-up has bipartization number $n^2$ for every $n$.

> **Erdős Problem #23:** Can every triangle-free simple graph on $5n$ vertices be made bipartite by deleting at most $n^2$ edges?

The [frozen specification](lean/Erdos23/Spec.lean) records the [upstream benchmark proposition and blow-up construction](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/23.lean). The finite cases are proved both on `Fin (5 * n)` and on arbitrary finite types of the stated positive orders. The general conjecture and the classification of equality cases remain outside the scope of this repository.

## 25 vertices · 25 点情形

Every triangle-free graph on 25 vertices can be made bipartite by deleting at most 25 edges. A certificate on nine sampled vertices proves this without using the 20-vertex upper bound. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/23.lean) (pinned commit `91804c04`) already records this case as solved. This contribution supplies an independent proof and a Lean formalization.

**任意 25 点无三角形图都能删去至多 25 条边成为二分图，且这个界最优。** [中文证明（兼容版）](n5/manuscript/build/chinese-compat.pdf) · [原版 PDF](n5/manuscript/build/chinese.pdf) · [中文复核指南](n5/README.md)

- [English paper](n5/manuscript/build/paper.pdf) · [LaTeX](n5/manuscript/paper.tex) · [Verification guide](n5/Guide.md)
- [`Erdos23.erdos_23_n5_sharp`](lean/Erdos23/TowerTheorem.lean) · [Statement and axiom audit](lean/AuditNine.lean) · [Numerical audit](lean/AuditNumbers.lean)
- [Integer certificate](n5/nine.json) · [All 1,897 coefficients](n5/coefficients.csv) · [Discovery](n5/Discovery.md) · [Verification records](n5/audit/)

To check the finite calculation from the repository root, run `python n5/exactnine.py n5/nine.json` with Python 3.10 or later. Lean checks its own copy of the data using kernel reduction. To build only this proof after obtaining the Mathlib cache, run `lake build Erdos23.TowerTheorem` and `lake env lean AuditNine.lean` in `lean/`.

## Earlier papers

- **$n \le 3$ & All-$n$ Blow-Up Paper (published):** [paper/erdos23_n3_lean4.pdf](paper/erdos23_n3_lean4.pdf) ([certXiv:2612.00112v5](https://certxiv.org/abs/certxiv:2612.00112v5), commit `6dba8e641f`)
- **$n = 4$ Standalone Paper (published):** [paper/erdos23_n4_lean4.pdf](paper/erdos23_n4_lean4.pdf) ([certXiv:2612.00127v1](https://certxiv.org/abs/certxiv:2612.00127v1), commit `e92ffd9`; [LaTeX source](paper/erdos23_n4_lean4.tex))

## Quick Verification (Linux / macOS)

```bash
cd lean
lake exe cache get
lake build
lake env lean AuditAxioms.lean
lake env lean AuditNine.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Erdos23
```

The last command replays the local modules imported by `Erdos23` and the entry point itself. For a replay of the 25-vertex proof and all its dependencies in an empty environment, use `lake env leanchecker --fresh -v Erdos23.TowerTheorem`.

Unified five-step audit gate (PowerShell 7, including Windows):

```powershell
pwsh -NoProfile -ExecutionPolicy Bypass -File scripts/verify_all.ps1
```

Run this script from the repository root after obtaining the Mathlib cache. It checks the frozen statement, scans the Lean sources, builds the library, checks the 26 earlier axiom reports and the five reports in `AuditNine.lean`, and requires the kernel to replay every local library module. Both audits restrict dependencies to `propext`, `Classical.choice` and `Quot.sound`.

The formal proofs use no `sorry`, `admit`, custom axioms or `native_decide`. The earlier proof for 20 vertices checks integer root profiles, while the 25-vertex proof checks finite tables of graph extensions and scores.

---

## 项目说明（中文）

面向 **Erdős Problem #23** 的多模型协作形式化证明工程（Lean 4 + Mathlib）。

## 问题描述

> 任意 $5n$ 个顶点的无三角形简单图，是否总能通过删除至多 $n^2$ 条边变为二分图？

[`lean/Erdos23/Spec.lean`](lean/Erdos23/Spec.lean) 冻结了与上游对应的一般命题及吹胀图定义（LF-normalized SHA-256 锁定未变）；有限情形采用 `Fin (5 * n)` 及任意有限类型 `Fintype.card V = 5 * n` 表述。本项目不证明一般猜想，也不分类所有取等图。

## 早期版本的三方协作分工（截至 20 点）

| 角色 | 承担方 | 调用入口 | 职责范围 |
| :--- | :--- | :--- | :--- |
| **主证明作者** | GPT (`gpt-6.3-astra`) | `scripts/invoke_gpt_codex.ps1` (Codex CLI) | 数学策略设计、核心引理与 Lean 4 证明编写、多轮对抗性代码与论文审查 |
| **核验与总控** | Gemini (`gemini-4-neon`, Antigravity) | 当前会话主控 | 任务拆解、TCB 定义防篡改检查、独立数学核验、论文撰写与交叉修订、`lake build` 与公理白名单门禁验收 |
| **工程与杂活** | DeepSeek (`deepseek-v4.1-flash-1214`) | `scripts/invoke_deepseek_claude.ps1` (Claude Code CLI) | Python 探索与定向退火脚本、基础算术与脚手架模块、数据整理与常规工程维护 |

详见 [`docs/collaboration_protocol.md`](docs/collaboration_protocol.md) 与 [`docs/charter.md`](docs/charter.md)。

## 早期版本记录（$n \le 4$ 与全 $n$ 吹胀精确二分性）

在保持冻结规格 `Spec.lean`（71 行）、基线 `Sanity.lean`（53 行）及 `v5`（$n \le 3$ 与全 $n$ 吹胀）全部 7 个既有证明模块（1,209 行，合共 **1,333 行**）**零修改**的前提下，新增 **12 个 $n = 4$ 证明模块（5,888 行，0 告警）**，`lean/Erdos23/` 下 21 个模块合计 **7,221 行**（加上 `Erdos23.lean` 21 行与 26/26 全显式类型锁定的 `AuditAxioms.lean` 112 行共 **7,354 行**；**0 图枚举、0 外部 SAT/SDP 求解器、0 `native_decide`、0 `sorry`**），所有 **26 个** 审计声明严格仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`：

- **上界全家桶（$n \le 4$）**：
  - `Erdos23.erdos_23_n0 : Erdos23At 0`
  - `Erdos23.erdos_23_n1 : Erdos23At 1`（及一般 5 顶点图 `hasCut_of_card_five`）
  - `Erdos23.erdos_23_n2 : Erdos23At 2`（及一般 10 顶点图 `hasCut_of_card_ten`）
  - `Erdos23.erdos_23_n3 : Erdos23At 3`（及一般 15 顶点图 `hasCut_of_card_fifteen`）
  - `Erdos23.erdos_23_le_three : ∀ n ≤ 3, Erdos23At n`
  - `Erdos23.erdos_23_n4 : Erdos23At 4`（及一般 20 顶点图 `hasCut_of_card_twenty`）
  - `Erdos23.erdos_23_le_four : ∀ n ≤ 4, Erdos23At n`
- **全自然数紧性与精确等式（所有 $n \in \mathbb{N}$）**：
  - `Erdos23.erdos_23_n1_tight : Erdos23TightAt 1`（`Sanity.lean` 中改编自上游的 $C_5$ 基线定理）
  - `Erdos23.blowupC5_cliqueFree_three`（`blowupC5 n` 无三角形）
  - `Erdos23.blowupC5_tight : BlowupC5TightStmt`（通过 $n^2$ 个两两边不相交五环构造，严格对齐官方 `23.lean`）
  - `Erdos23.erdos_23_tight_all : ∀ n, Erdos23TightAt n`、`Erdos23.erdos_23_n3_tight`、`Erdos23.erdos_23_n4_tight`
  - `Erdos23.blowupC5_pentagon_partition`（$n^2$ 个五环精确剖分 `blowupC5 n` 的全部 $5n^2$ 条边）
  - `Erdos23.blowupC5_upper_exact`（删去单个相邻部间 $n^2$ 条边即得二分 $P_5$-吹大子图，形式化确立精确等式 $D_2(\mathrm{blowupC5}(n)) = n^2$）
- **$n = 4$ 内核整数根剖面引擎（`RootProfileN4.lean` 审计定理）**：
  - `Erdos23.genCheck_sound`（递归搜索完备性的结构归纳证明）
  - `Erdos23.d7_opt_root_classified`、`Erdos23.d7_arb_root_bounds`（$D = 7$ 最优根 8 记录分类与任意根换根界）
  - `Erdos23.d8_min_r8_ge_three`、`Erdos23.d8_local_filter_classified`、`Erdos23.d8_global_verify`（$D = 8$ 双层局部/全局内核消元）
  - `Erdos23.capacity_bound_necessary_at_u_zero`（$u = 0$ 容量约束必要性的正式反例见证）

## 目录结构

```text
Erdos23-Cert/
├── docs/
│   ├── charter.md                       # 项目章程、阶段路线图与验收门禁
│   ├── collaboration_protocol.md        # 三方协作协议与调用规范
│   ├── task_board.md                    # 任务看板
│   ├── n3_proof_plan.md                 # n=3 纯组合证明架构方案
│   ├── n3_probe_report.md               # 15 顶点无三角形图辅助实测报告
│   ├── n4_proof_plan.md                 # n=4 证明路线规划
│   ├── n4_probe_report.md               # 357 个 20 顶点无三角形图辅助实测报告
│   ├── n4_targeted_report.md            # n=4 四个非正则窗口定向退火辅助报告
│   ├── n4_theory_scan.md                # n=4 Stage 1 理论扫描手稿
│   ├── n4_stage2a_d9_d6.md              # n=4 Stage 2A (D=9, D=6) 理论手稿
│   ├── n4_stage2b_d7_d8.md              # n=4 Stage 2B (D=7, D=8) 理论手稿
│   ├── upstream_benchmark_comparison.md # 上游 Formal Conjectures (91804c0) 与 Erdős (1976) 摘录对照
│   ├── verification_audit_output.txt    # v5 (n≤3) 五步核验门禁存档
│   ├── verification_audit_output_n4.txt # n=4 完整五步核验门禁实测输出存档（27 份摘要 + 26/26 + 22/22）
│   ├── prompts/                         # 各阶段可复现任务单
│   └── logs/                            # 本地运行与对抗审稿日志（已 gitignore）
├── paper/
│   ├── erdos23_n3_lean4.{tex,pdf}       # n≤3 与全 n 吹胀论文（certXiv:2612.00112v5）
│   ├── erdos23_n4_lean4.{tex,pdf}       # n=4 独立论文（经四轮 GPT-Gemini 对抗与 certXiv 预审优化）
│   └── references.bib                   # 参考文献 BibTeX
├── lean/
│   ├── lean-toolchain                   # leanprover/lean4:v4.35.0
│   ├── lakefile.toml                    # Mathlib v4.35.0
│   ├── lake-manifest.json
│   ├── Erdos23.lean                     # 顶层导入入口
│   ├── AuditNine.lean                   # 25 点命题与公理审计
│   ├── AuditNumbers.lean                # 25 点论文中的数值审计
│   ├── AuditAxioms.lean                 # 26/26 显式类型锁定 + #print axioms 审计入口（112 行）
│   └── Erdos23/
│       ├── Spec.lean                    # 冻结规格 TCB（71 行，未动）
│       ├── Sanity.lean                  # n=1 紧性基线（53 行，未动）
│       ├── FlipArithmetic.lean          # n≤3 点态翻转不等式（139 行，未动）
│       ├── CutBasic.lean                # 割双倍计数、偶性与规格桥接（238 行，未动）
│       ├── GreedyCut.lean               # 部分二染色贪心扩展与小 Mantel 界（126 行，未动）
│       ├── NeighborhoodFlip.lean        # 一步独立集翻转与邻域双重计数（84 行，未动）
│       ├── CaseN3.lean                  # n=3（15 顶点）主定理（251 行，未动）
│       ├── BlowupC5.lean                # 全自然数平衡五环吹胀精确二分性（246 行，未动）
│       ├── CaseN12.lean                 # n=0,1,2 与 n≤3 汇总定理（125 行，未动）
│       ├── FlipArithmeticN4.lean        # n=4 点态算术与联合 (f,g) 证书（142 行）
│       ├── TwoStepFlip.lean             # 两步邻域交换翻转不等式（167 行）
│       ├── GreedyRefined.lean           # 细化贪心扩展、半边界与首点折扣（258 行）
│       ├── WeightedRamsey.lean          # 小 Ramsey 上界、加权吹胀与半权增广（331 行）
│       ├── RootProfileN4.lean           # 结构归纳完备性 + 56 分组/4 辅助 decide +kernel 证书（824 行）
│       ├── CaseN4LowHigh.lean           # D≤3, D=4, D=5, D=10, D≥11 边界分支（338 行）
│       ├── CaseN4Six.lean               # D=6 缺额选根 + 加权 Ramsey + 半权增广（293 行）
│       ├── CaseN4Reg78.lean             # 7-正则与 D=8, δ≥7 分支（547 行）
│       ├── CaseN4Seven.lean             # D=7 非正则：最优根分类 + 任意根换根 + 有序对容量（882 行）
│       ├── CaseN4Eight.lean             # D=8, δ≤6：并集容量引理 + 双层内核消元 + 对称性矛盾（1,383 行）
│       ├── CaseN4Nine.lean              # D=9 五行归约 + small_support + zero_case（672 行）
│       ├── CaseN4.lean                  # n=4（20 顶点）与 n≤4 汇总主定理（51 行）
│       └── Tower*.lean                  # 25 点证明，主定理见 TowerTheorem.lean
├── n5/                                  # 25 点中英文论文、证书、复核程序与记录
├── python/
│   └── erdos23_tools/
│       ├── probe_n3.py                  # 15 顶点无三角形图辅助探测工具
│       ├── probe_n4.py                  # 20 顶点无三角形图辅助探测工具
│       ├── probe_n4_targeted.py         # n=4 四个非正则窗口定向退火工具
│       └── check_n4_profiles.py         # D=7/8/9 整数剖面独立复算与 u=0 消融脚本（TCB 外）
└── scripts/
    ├── check_env.ps1                    # 环境与 CLI 连通性检查
    ├── verify_all.ps1                   # 统一构建、公理审计及内核重放
    ├── invoke_gpt_codex.ps1             # GPT (Codex CLI) 封装脚本
    └── invoke_deepseek_claude.ps1       # DeepSeek (Claude Code CLI) 封装脚本
```

## 快速命令

```powershell
# 1. 检查本地环境（Lean / Lake / Codex CLI / Claude Code / Python / Git）
pwsh -ExecutionPolicy Bypass -File scripts/check_env.ps1

# 2. 检查冻结命题、扫描源码、构建、运行两组公理审计并重放证明
pwsh -NoProfile -ExecutionPolicy Bypass -File scripts/verify_all.ps1
```
