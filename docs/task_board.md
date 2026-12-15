# Erdos23-Cert 任务看板

> 状态说明：`PENDING`（待启动） / `IN_PROGRESS`（进行中） / `IN_REVIEW`（待 Gemini 核验） / `DONE`（已通过门禁验收） / `BLOCKED`（受阻）

| ID | 阶段 | 任务 | 负责人 | 核验方 | 状态 | 目标文件 / 产物 | 备注 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| T0-1 | Stage 0 | 搭建独立项目骨架、Lean 4 + Mathlib 配置、TCB 规格与门禁脚本 | Gemini | Gemini | DONE | `README.md`, `lean/`, `scripts/`, `docs/` | 框架搭好，等待正式启动指令 |
| T1-1 | Stage 1 | 探测 15 顶点无三角形图与初等上界覆盖率（Python 探索） | DeepSeek (Claude Code) | Gemini | DONE | `python/erdos23_tools/probe_n3.py`, `docs/n3_probe_report.md` | 250 样本实测通过，抓出 Bound D 修正 |
| T1-2 | Stage 1 | 设计 $n=3$（15 顶点）Lean 4 形式化证明架构方案 | GPT (Codex, `high`) | Gemini | DONE | `docs/n3_proof_plan.md` | 纯组合翻转平均法闭合，Gemini 全数核验通过 |
| T1-3a | Stage 1 | Wave 1：实现纯自然数算术模块 `FlipArithmetic.lean` | DeepSeek (Claude Code, `high`) | Gemini | DONE | `lean/Erdos23/FlipArithmetic.lean` | 139 行，零 sorry/native_decide，已通过单文件内核审查 |
| T1-3b | Stage 1 | Wave 1：实现核心三件套 `CutBasic` / `GreedyCut` / `NeighborhoodFlip` | GPT (Codex, `high`) | Gemini | DONE | `lean/Erdos23/CutBasic.lean` 等 3 文件 | 445 行、35 定理，零报错、公理全白名单 |
| T1-4 | Stage 1 | Wave 2：实现 `CaseN3.lean` 闭合 `erdos_23_n3` 并通过总门禁审计 | GPT (Codex, `high`) | Gemini | DONE | `lean/Erdos23/CaseN3.lean`, `AuditAxioms.lean` | 251 行闭合，全仓 835 行零 sorry/native_decide，公理白名单全绿 |
| T1-5 | Stage 1 | 补全紧性下界 `BlowupC5.lean`（`blowupC5_tight` 与 `erdos_23_tight_all`） | GPT (Codex, `high`) | Gemini | DONE | `lean/Erdos23/BlowupC5.lean`, `AuditAxioms.lean` | 102 行（$n^2$ 个边不相交五环构造），全仓 7/7 定理公理白名单全绿 |
| T1-6 | Stage 1 | 补齐 $n=0, 1, 2$ 证明 `CaseN12.lean` 与 `erdos_23_le_three` 全家桶 | GPT (Codex, `high`) | Gemini | DONE | `lean/Erdos23/CaseN12.lean`, `AuditAxioms.lean` | 125 行一次秒杀 $n=0,1,2$，13/13 核心定理公理白名单全绿 |
