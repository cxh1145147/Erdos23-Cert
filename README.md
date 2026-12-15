# Erdos23-Cert

Kernel-verified Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of **Erdős Problem #23** for all $n \le 3$ ($0, 5, 10, 15$ vertices) together with the tight $C_5$-blow-up lower bound for all $n \in \mathbb{N}$.

> **Erdős Problem #23:** Can every triangle-free simple graph on $5n$ vertices be made bipartite by deleting at most $n^2$ edges?

All main statements are frozen in [`lean/Erdos23/Spec.lean`](lean/Erdos23/Spec.lean) and match `FormalConjectures/ErdosProblems/23.lean` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Quick Verification (Linux / macOS / Windows)

```bash
cd lean
lake exe cache get
lake build
lake env lean AuditAxioms.lean
lake env leanchecker Erdos23.Spec Erdos23.Sanity Erdos23.FlipArithmetic Erdos23.CutBasic Erdos23.GreedyCut Erdos23.NeighborhoodFlip Erdos23.CaseN3 Erdos23.BlowupC5 Erdos23.CaseN12 Erdos23
```

Windows unified audit gate:

```powershell
pwsh -ExecutionPolicy Bypass -File scripts/verify_all.ps1
```

Every formal proof module contains **zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`**; all 13 exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 项目说明（中文）

面向 **Erdős Problem #23** 的多模型协作形式化证明工程（Lean 4 + Mathlib）。

## 问题描述

> 任意 $5n$ 个顶点的无三角形简单图，是否总能通过删除至多 $n^2$ 条边变为二分图？

核心定理陈述与 [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) 的 `FormalConjectures/ErdosProblems/23.lean` 保持严格一致，冻结在 [`lean/Erdos23/Spec.lean`](lean/Erdos23/Spec.lean) 中作为可信基线（TCB）。

## 三方协作分工

| 角色 | 承担方 | 调用入口 | 职责范围 |
| :--- | :--- | :--- | :--- |
| **主证明作者** | GPT (`gpt-6.3-astra`) | `scripts/invoke_gpt_codex.ps1` (Codex CLI) | 数学策略设计、核心引理与 Lean 4 证明编写、疑难反例/构造探索 |
| **核验与总控** | Gemini (Antigravity) | 当前会话主控 | 任务拆解、TCB 定义防篡改检查、独立数学审查、`lake build` 与公理白名单门禁验收 |
| **工程与杂活** | DeepSeek | `scripts/invoke_deepseek_claude.ps1` (Claude Code CLI) | Python 探索脚本、SAT/枚举辅助工具、数据整理、文档模板、测试用例与常规脚手架维护 |

详见 [`docs/collaboration_protocol.md`](docs/collaboration_protocol.md) 与 [`docs/charter.md`](docs/charter.md)。

## 当前里程碑（已通过 Lean 4 内核与公理白名单全绿审计）

全套纯组合 Lean 4 证明共 **1,062 行**（**0 图枚举、0 外部 SAT 证书、0 `native_decide`、0 `sorry`**），所有 13 个核心定理严格仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`：

- **上界全家桶（$n \le 3$）**：
  - `Erdos23.erdos_23_n0 : Erdos23At 0`
  - `Erdos23.erdos_23_n1 : Erdos23At 1`（及一般 5 顶点图 `hasCut_of_card_five`）
  - `Erdos23.erdos_23_n2 : Erdos23At 2`（及一般 10 顶点图 `hasCut_of_card_ten`）
  - `Erdos23.erdos_23_n3 : Erdos23At 3`（及一般 15 顶点图 `hasCut_of_card_fifteen`）
  - `Erdos23.erdos_23_le_three : ∀ n ≤ 3, Erdos23At n`
- **全自然数紧性下界（所有 $n \in \mathbb{N}$）**：
  - `Erdos23.blowupC5_cliqueFree_three`（`blowupC5 n` 无三角形）
  - `Erdos23.blowupC5_tight : BlowupC5TightStmt`（通过 $n^2$ 个两两边不相交五环构造，严格对齐官方 `23.lean`）
  - `Erdos23.erdos_23_tight_all : ∀ n, Erdos23TightAt n` 与 `Erdos23.erdos_23_n3_tight : Erdos23TightAt 3`

## 目录结构

```text
Erdos23-Cert/
├── docs/
│   ├── charter.md                  # 项目章程、阶段路线图与验收门禁
│   ├── collaboration_protocol.md   # 三方协作协议与调用规范
│   ├── task_board.md               # 任务看板
│   ├── n3_proof_plan.md            # n=3 纯组合证明架构方案
│   ├── n3_probe_report.md          # 250 个 15 顶点无三角形图实测报告
│   ├── prompts/                    # 各阶段可复现任务单
│   └── logs/                       # 本地运行日志（已 gitignore）
├── lean/
│   ├── lean-toolchain              # leanprover/lean4:v4.24.0
│   ├── lakefile.toml               # Mathlib v4.24.0
│   ├── lake-manifest.json
│   ├── Erdos23.lean                # 顶层导入入口
│   ├── Erdos23/
│   │   ├── Spec.lean               # 冻结规格 TCB（与 formal-conjectures 23.lean 严格对齐）
│   │   ├── Sanity.lean             # 冒烟定理（n=1 紧性）
│   │   ├── FlipArithmetic.lean     # 纯自然数翻转不等式与偏差收口引理（DeepSeek, 139 行）
│   │   ├── CutBasic.lean           # 割双倍计数、偶性与规格桥接（GPT, 235 行）
│   │   ├── GreedyCut.lean          # 部分二染色贪心扩展与小 Mantel 界（GPT, 126 行）
│   │   ├── NeighborhoodFlip.lean   # 独立集翻转与邻域双重计数核心界（GPT, 84 行）
│   │   ├── CaseN3.lean             # n=3（15 顶点）全最大度分支与主定理（GPT, 251 行）
│   │   ├── BlowupC5.lean           # 全自然数紧性下界：n² 个边不相交五环（GPT, 102 行）
│   │   └── CaseN12.lean            # n=0,1,2 与 n≤3 汇总定理（GPT, 125 行）
│   └── AuditAxioms.lean            # #print axioms 13/13 白名单审计入口
├── python/
│   └── erdos23_tools/
│       └── probe_n3.py             # 15 顶点无三角形图上界探测与极值样本工具（DeepSeek）
└── scripts/
    ├── check_env.ps1               # 环境与 CLI 连通性检查（不耗模型额度）
    ├── verify_all.ps1              # 统一门禁：禁用词扫描 + lake build + 公理白名单审计
    ├── invoke_gpt_codex.ps1        # GPT (Codex CLI, high) 封装脚本
    └── invoke_deepseek_claude.ps1  # DeepSeek (Claude Code CLI, high) 封装脚本
```

## 快速命令

```powershell
# 1. 检查本地环境（Lean / Lake / Codex CLI / Claude Code / Python / Git）
pwsh -ExecutionPolicy Bypass -File scripts/check_env.ps1

# 2. 运行统一形式化门禁（编译 + 禁用词扫描 + Spec 检查 + 公理白名单审计）
pwsh -ExecutionPolicy Bypass -File scripts/verify_all.ps1
```
