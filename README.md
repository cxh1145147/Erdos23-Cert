# Erdos23-Cert

Kernel-verified Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of **Erdős Problem #23** for all $n \le 4$ ($0, 5, 10, 15, 20$ vertices), including the first order ($n = 4$, $|V| = 20$, $D_2(G) \le 16$) beyond integrality of Balogh–Clemen–Lidický's global bound $\lfloor 50n^2/47 \rfloor$, together with exact balanced $C_5$-blow-up bipartization ($D_2(\mathrm{blowupC5}(n)) = n^2$ via an $n^2$-pentagon edge partition and explicit single-join deletion) for all $n \in \mathbb{N}$.

> **Erdős Problem #23:** Can every triangle-free simple graph on $5n$ vertices be made bipartite by deleting at most $n^2$ edges?

The [frozen specification](lean/Erdos23/Spec.lean) records the [upstream benchmark proposition and blow-up construction](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/23.lean). The finite-case upper bound is proved on `Fin (5 * n)` (and on arbitrary finite types of cardinality $5, 10, 15, 20$) for all `n ≤ 4`; together with the formal lower bound this implies $a(5)=1, a(10)=4, a(15)=9, a(20)=16$. The general conjecture and a classification of all equality cases are not proved here.

- **$n \le 3$ & All-$n$ Blow-Up Paper (published):** [paper/erdos23_n3_lean4.pdf](paper/erdos23_n3_lean4.pdf) ([certXiv:2612.00112v5](https://certxiv.org/abs/certxiv:2612.00112v5), commit `6dba8e641f`)
- **$n = 4$ Standalone Paper:** [paper/erdos23_n4_lean4.pdf](paper/erdos23_n4_lean4.pdf) ([LaTeX source](paper/erdos23_n4_lean4.tex))

## Quick Verification (Linux / macOS)

```bash
cd lean
lake exe cache get
lake build
lake env lean AuditAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Erdos23
```

`leanchecker -v Erdos23` replays all 22 modules under the `Erdos23` prefix. The single-thread setting keeps its memory use down.

Unified five-step audit gate (PowerShell 7, including Windows):

```powershell
pwsh -NoProfile -ExecutionPolicy Bypass -File scripts/verify_all.ps1
```

Run the gate from the repository root. It enforces the pinned LF-normalized SHA-256 digest of frozen `Spec.lean`, reports LF-normalized SHA-256 digests of all 27 Lean/manifest/script artifacts, scans all 23 Lean files for forbidden tokens, builds the project (`1,262` jobs), audits all 26 type-locked target declarations strictly within `[propext, Classical.choice, Quot.sound]`, and verifies single-threaded `leanchecker` replay of all 22/22 `Erdos23` modules. If a clean checkout needs the Mathlib cache, run `lake exe cache get` from `lean/` before running the gate.

Every formal proof module contains **zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`**; no graph enumeration or external SAT/SDP solver is used (the non-regular $D \in \{7, 8\}$ branches use kernel-checked finite elimination of integer root profiles via `decide +kernel` with structural-induction completeness `genCheck_sound`). All 26 audited target declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 项目说明（中文）

面向 **Erdős Problem #23** 的多模型协作形式化证明工程（Lean 4 + Mathlib）。

## 问题描述

> 任意 $5n$ 个顶点的无三角形简单图，是否总能通过删除至多 $n^2$ 条边变为二分图？

[`lean/Erdos23/Spec.lean`](lean/Erdos23/Spec.lean) 冻结了与上游对应的一般命题及吹胀图定义（LF-normalized SHA-256 锁定未变）；有限情形采用 `Fin (5 * n)` 及任意有限类型 `Fintype.card V = 5 * n` 表述。本项目不证明一般猜想，也不分类所有取等图。

## 三方协作分工

| 角色 | 承担方 | 调用入口 | 职责范围 |
| :--- | :--- | :--- | :--- |
| **主证明作者** | GPT (`gpt-6.3-astra`) | `scripts/invoke_gpt_codex.ps1` (Codex CLI) | 数学策略设计、核心引理与 Lean 4 证明编写、多轮对抗性代码与论文审查 |
| **核验与总控** | Gemini (`gemini-4-neon`, Antigravity) | 当前会话主控 | 任务拆解、TCB 定义防篡改检查、独立数学核验、论文撰写与交叉修订、`lake build` 与公理白名单门禁验收 |
| **工程与杂活** | DeepSeek (`deepseek-v4.1-flash-1214`) | `scripts/invoke_deepseek_claude.ps1` (Claude Code CLI) | Python 探索与定向退火脚本、基础算术与脚手架模块、数据整理与常规工程维护 |

详见 [`docs/collaboration_protocol.md`](docs/collaboration_protocol.md) 与 [`docs/charter.md`](docs/charter.md)。

## 当前里程碑（$n \le 4$ 与全 $n$ 吹胀精确二分性，已通过 Lean 4 内核与公理白名单全绿审计）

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
│   ├── Erdos23.lean                     # 顶层导入入口（21 行）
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
│       └── CaseN4.lean                  # n=4（20 顶点）与 n≤4 汇总主定理（51 行）
├── python/
│   └── erdos23_tools/
│       ├── probe_n3.py                  # 15 顶点无三角形图辅助探测工具
│       ├── probe_n4.py                  # 20 顶点无三角形图辅助探测工具
│       ├── probe_n4_targeted.py         # n=4 四个非正则窗口定向退火工具
│       └── check_n4_profiles.py         # D=7/8/9 整数剖面独立复算与 u=0 消融脚本（TCB 外）
└── scripts/
    ├── check_env.ps1                    # 环境与 CLI 连通性检查
    ├── verify_all.ps1                   # 统一五步门禁（27 摘要 + 23 文件扫描 + 构建 + 26/26 + 22/22）
    ├── invoke_gpt_codex.ps1             # GPT (Codex CLI) 封装脚本
    └── invoke_deepseek_claude.ps1       # DeepSeek (Claude Code CLI) 封装脚本
```

## 快速命令

```powershell
# 1. 检查本地环境（Lean / Lake / Codex CLI / Claude Code / Python / Git）
pwsh -ExecutionPolicy Bypass -File scripts/check_env.ps1

# 2. 运行统一五步形式化门禁（Spec 检查、全目录扫描、构建、26/26 类型锁定公理审计、22/22 内核重放）
pwsh -NoProfile -ExecutionPolicy Bypass -File scripts/verify_all.ps1
```
