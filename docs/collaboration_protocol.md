# 三方协作协议（GPT + Gemini + DeepSeek）

## 1. 角色与边界

### A. GPT（主证明作者 — 通过 Codex CLI 调用）
- **默认模型**：`gpt-6.3-astra`（遵守全局 CLI 模型规范，不改全局配置）。
- **推理强度策略**：
  - `high`（默认）：主定理攻关、方案设计、Lean 4 证明编写与复杂报错排查（按用户指令，常规不启用 `xhigh`）。
  - `medium`：常规引理补全、简单 Lean 语法修复与局部复查。
- **会话日志**：**严禁传入 `--ephemeral`**，完整保留本地 Codex 会话日志供用量统计，同时将每次运行的最终输出保存到 `docs/logs/`。
- **核心职责**：撰写数学证明思路与 `lean/Erdos23/*.lean` 中的形式化证明；不得私自篡改 `Spec.lean` 或 `AuditAxioms.lean`。

### B. Gemini / Antigravity（核验与总控 — 当前主会话）
- **核心职责**：
  1. 拆分任务、编写给 GPT 与 DeepSeek 的精确任务单（明确输入、输出路径、约束、完成标准）。
  2. 独立核验 GPT 提交的每一份 Lean 证明：检查是否与 `Spec.lean` 对齐、是否存在隐藏弱化假设、运行 `scripts/verify_all.ps1` 验证内核与公理白名单。
  3. 统筹进度、更新 `docs/task_board.md`、控制 GPT 额度使用（避免把杂活丢给 GPT）。

### C. DeepSeek（工程与杂活 — 通过 Claude Code CLI 调用）
- **调用方式**：通过 `scripts/invoke_deepseek_claude.ps1` 非交互调用本地 `claude`（默认走用户已配置的 DeepSeek 模型，不改动 `~/.claude/settings.json`）。
- **核心职责**：
  1. 编写 `python/erdos23_tools/` 中的图枚举、随机搜索、SAT 编码、反例检验与统计脚本。
  2. 整理文献笔记、生成测试样例、清理构建/日志、编写或维护非核心辅助脚本与文档。
  3. **不负责**主证明文件的最终拍板，也不修改 `Spec.lean` 与公理门禁逻辑。

## 2. 标准任务闭环（一轮迭代）

1. **派单（Gemini）**：在 `docs/task_board.md` 登记任务，明确写入文件范围与验证命令。
2. **辅助探索（DeepSeek，可选）**：若需跑数值/小图验证、写 SAT 编码或整理数据，先由 DeepSeek 在 `python/` 中完成并输出结论。
3. **主证明实现（GPT）**：通过 `scripts/invoke_gpt_codex.ps1` 调用 `gpt-6.3-astra` 在指定 Lean 模块完成证明并自检 `lake build`。
4. **独立核验（Gemini）**：
   - 检查 `git diff`，确认未改动 `Spec.lean` 等冻结文件；
   - 运行 `pwsh -ExecutionPolicy Bypass -File scripts/verify_all.ps1`；
   - 核对 `#print axioms` 与人工逻辑复查；
   - 审核通过后更新 `docs/task_board.md` 并记录核验日志。

## 3. 安全与防作弊清单

- **禁止修改 TCB**：`lean/Erdos23/Spec.lean` 的定理陈述为冻结区。
- **禁止 `native_decide`**：`native_decide` 会引入 `Lean.ofReduceBool` 信任假定，绕过 Lean 内核检查，本项目的正式证明门禁明确禁止。
- **禁止 `sorry` / `admit` / 自定义 `axiom`**：任何未完成草稿必须放在 `lean/Erdos23/WIP/`（不纳入 `AuditAxioms.lean` 正式发布列表），合入正式模块前必须 100% 消除。
