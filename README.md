# Erdos23-Cert

Kernel-verified Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of **Erdős Problem #23** for all $n \le 3$ ($0, 5, 10, 15$ vertices) together with exact balanced $C_5$-blow-up bipartization ($D_2(\mathrm{blowupC5}(n)) = n^2$ via an $n^2$-pentagon edge partition and explicit single-join deletion) for all $n \in \mathbb{N}$.

> **Erdős Problem #23:** Can every triangle-free simple graph on $5n$ vertices be made bipartite by deleting at most $n^2$ edges?

The [frozen specification](lean/Erdos23/Spec.lean) records the [upstream benchmark proposition and blow-up construction](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/23.lean). The finite-case upper bound is proved on `Fin (5 * n)` for `n ≤ 3`; the general conjecture and a classification of all equality cases are not proved here.

## Quick Verification (Linux / macOS)

```bash
cd lean
lake exe cache get
lake build
lake env lean AuditAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker Erdos23
```

`leanchecker Erdos23` replays the project-module prefix. The single-thread setting keeps its memory use down.

Unified audit gate (PowerShell 7, including Windows):

```powershell
pwsh -NoProfile -ExecutionPolicy Bypass -File scripts/verify_all.ps1
```

Run the gate from the repository root. It enforces the pinned LF-normalized SHA-256 digest of frozen `Spec.lean`, reports the LF-normalized SHA-256 digests of the remaining 12 Lean/manifest files, scans proof sources, builds the project, audits the 15 target theorems, and replays the project modules with one Lean thread. If a clean checkout needs the Mathlib cache, run `lake exe cache get` from `lean/` before running the gate.

Every formal proof module contains **zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`**; all 15 audited target theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 项目说明（中文）

面向 **Erdős Problem #23** 的多模型协作形式化证明工程（Lean 4 + Mathlib）。

## 问题描述

> 任意 $5n$ 个顶点的无三角形简单图，是否总能通过删除至多 $n^2$ 条边变为二分图？

[`lean/Erdos23/Spec.lean`](lean/Erdos23/Spec.lean) 冻结了与上游对应的一般命题及吹胀图定义；有限情形采用 `Fin (5 * n)` 表述。本项目不证明一般猜想，也不分类所有取等图。

## 三方协作分工

| 角色 | 承担方 | 调用入口 | 职责范围 |
| :--- | :--- | :--- | :--- |
| **主证明作者** | GPT (`gpt-6.3-astra`) | `scripts/invoke_gpt_codex.ps1` (Codex CLI) | 数学策略设计、核心引理与 Lean 4 证明编写、疑难反例/构造探索 |
| **核验与总控** | Gemini (`gemini-4-neon`, Antigravity) | 当前会话主控 | 任务拆解、TCB 定义防篡改检查、独立数学审查、`lake build` 与公理白名单门禁验收 |
| **工程与杂活** | DeepSeek (`deepseek-v4.1-flash-1214`) | `scripts/invoke_deepseek_claude.ps1` (Claude Code CLI) | Python 探索脚本、SAT/枚举辅助工具、数据整理、文档模板、测试用例与常规脚手架维护 |

详见 [`docs/collaboration_protocol.md`](docs/collaboration_protocol.md) 与 [`docs/charter.md`](docs/charter.md)。

## 当前里程碑（已通过 Lean 4 内核与公理白名单全绿审计）

全套纯组合 Lean 4 证明共 **1,209 行（7 个主证明模块）**，另有冻结规格 `Spec.lean`（71 行）与改编自上游的 `n=1` 基线 `Sanity.lean`（53 行），`lean/Erdos23/` 下合计 **1,333 行**（加上 `Erdos23.lean` 9 行与 `AuditAxioms.lean` 48 行共 **1,390 行**；**0 图枚举、0 外部 SAT 证书、0 `native_decide`、0 `sorry`**），所有 15 个核心定理严格仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`：

- **上界全家桶（$n \le 3$）**：
  - `Erdos23.erdos_23_n0 : Erdos23At 0`
  - `Erdos23.erdos_23_n1 : Erdos23At 1`（及一般 5 顶点图 `hasCut_of_card_five`）
  - `Erdos23.erdos_23_n2 : Erdos23At 2`（及一般 10 顶点图 `hasCut_of_card_ten`）
  - `Erdos23.erdos_23_n3 : Erdos23At 3`（及一般 15 顶点图 `hasCut_of_card_fifteen`）
  - `Erdos23.erdos_23_le_three : ∀ n ≤ 3, Erdos23At n`
- **全自然数紧性与精确等式（所有 $n \in \mathbb{N}$）**：
  - `Erdos23.erdos_23_n1_tight : Erdos23TightAt 1`（`Sanity.lean` 中改编自上游的 $C_5$ 基线定理）
  - `Erdos23.blowupC5_cliqueFree_three`（`blowupC5 n` 无三角形）
  - `Erdos23.blowupC5_tight : BlowupC5TightStmt`（通过 $n^2$ 个两两边不相交五环构造，严格对齐官方 `23.lean`）
  - `Erdos23.erdos_23_tight_all : ∀ n, Erdos23TightAt n` 与 `Erdos23.erdos_23_n3_tight : Erdos23TightAt 3`
  - `Erdos23.blowupC5_pentagon_partition`（$n^2$ 个五环精确剖分 `blowupC5 n` 的全部 $5n^2$ 条边）
  - `Erdos23.blowupC5_upper_exact`（删去单个相邻部间 $n^2$ 条边即得二分 $P_5$-吹大子图，形式化确立精确等式 $D_2(\mathrm{blowupC5}(n)) = n^2$）

## 目录结构

```text
Erdos23-Cert/
├── docs/
│   ├── charter.md                  # 项目章程、阶段路线图与验收门禁
│   ├── collaboration_protocol.md   # 三方协作协议与调用规范
│   ├── task_board.md               # 任务看板
│   ├── n3_proof_plan.md            # n=3 纯组合证明架构方案
│   ├── n3_probe_report.md          # 250 个 15 顶点无三角形图（及 3 个基底图）实测报告
│   ├── upstream_benchmark_comparison.md # 上游 Formal Conjectures (91804c0) 与 Erdős (1976) 原文摘录对照
│   ├── verification_audit_output.txt # 完整五步核验门禁实测输出存档（含全部 Lean 源码 SHA-256 摘要）
│   ├── prompts/                    # 各阶段可复现任务单
│   └── logs/                       # 本地运行日志（已 gitignore）
├── paper/
│   ├── erdos23_n3_lean4.tex        # 论文 LaTeX 源码
│   ├── erdos23_n3_lean4.pdf        # 编译后 PDF 论文
│   └── references.bib              # 参考文献 BibTeX
├── lean/
│   ├── lean-toolchain              # leanprover/lean4:v4.35.0
│   ├── lakefile.toml               # Mathlib v4.35.0
│   ├── lake-manifest.json
│   ├── Erdos23.lean                # 顶层导入入口
│   ├── Erdos23/
│   │   ├── Spec.lean               # 冻结规格 TCB（与 formal-conjectures 23.lean 严格对齐）
│   │   ├── Sanity.lean             # n=1 紧性基线（改编自上游）
│   │   ├── FlipArithmetic.lean     # 纯自然数翻转不等式与偏差收口引理（DeepSeek, 139 行）
│   │   ├── CutBasic.lean           # 割双倍计数、偶性与规格桥接（GPT, 238 行）
│   │   ├── GreedyCut.lean          # 部分二染色贪心扩展与小 Mantel 界（GPT, 126 行）
│   │   ├── NeighborhoodFlip.lean   # 独立集翻转与邻域双重计数核心界（GPT, 84 行）
│   │   ├── CaseN3.lean             # n=3（15 顶点）全最大度分支与主定理（GPT, 251 行）
│   │   ├── BlowupC5.lean           # 全自然数精确二分性：n² 个五环边剖分、紧性下界与单部间删边上界（246 行）
│   │   └── CaseN12.lean            # n=0,1,2 与 n≤3 汇总定理（GPT, 125 行）
│   └── AuditAxioms.lean            # #print axioms 15/15 白名单审计入口
├── python/
│   └── erdos23_tools/
│       └── probe_n3.py             # 15 顶点无三角形图上界探测与极值样本工具（DeepSeek）
└── scripts/
    ├── check_env.ps1               # 环境与 CLI 连通性检查（不耗模型额度）
    ├── verify_all.ps1              # 统一门禁：冻结规格 + 源码扫描 + 构建 + 公理审计 + 内核重放
    ├── invoke_gpt_codex.ps1        # GPT (Codex CLI, high) 封装脚本
    └── invoke_deepseek_claude.ps1  # DeepSeek (Claude Code CLI, high) 封装脚本
```

## 快速命令

```powershell
# 1. 检查本地环境（Lean / Lake / Codex CLI / Claude Code / Python / Git）
pwsh -ExecutionPolicy Bypass -File scripts/check_env.ps1

# 2. 运行统一形式化门禁（Spec 检查、源码扫描、构建、公理审计、内核重放）
pwsh -ExecutionPolicy Bypass -File scripts/verify_all.ps1
```
