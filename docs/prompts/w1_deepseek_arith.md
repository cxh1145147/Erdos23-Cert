# Wave 1 任务单（DeepSeek）：实现纯自然数算术模块 `lean/Erdos23/FlipArithmetic.lean`

你是本项目的工程与辅助证明助手（DeepSeek）。请在 `lean/Erdos23/FlipArithmetic.lean` 创建并验证一个**完全独立于图论的纯自然数算术模块**，严格按照 `docs/n3_proof_plan.md` 第 6.4 节的设计。

## 必须实现的定义与定理（命名与签名精确对齐）

放在 `namespace Erdos23` 下，文件尽量精简（50–100 行），可 import `Mathlib.Tactic`（或更轻量的 `Mathlib.Tactic.IntervalCases`, `Mathlib.Tactic.Omega`, `Mathlib.Data.Finset.Basic`）：

```lean
def flipTerm (r d : ℕ) : ℕ :=
  r * (2 * r - d)

theorem flip_le_four (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 4) :
    6 * r ≤ flipTerm r d + 2 * d + 4

theorem flip_le_five (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 5) :
    3 * r ≤ flipTerm r d + 6

theorem flip_le_five_indep (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 5) :
    6 * r ≤ flipTerm r d + 12 + (if 5 ≤ d then 3 else 0)

theorem flip_le_six_sharp (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 6) :
    4 * r + (r - 3) + (3 - r) ≤ flipTerm r d + 9 + (if 6 ≤ d then 3 else 0)

theorem flip_le_seven (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 7) :
    4 * r ≤ flipTerm r d + 9 + (if 6 ≤ d then 3 else 0)
```

此外，请额外补两条给 `CaseN3.lean` 用的极简偏差收口引理（同样纯自然数 / `Finset`）：

```lean
/-- 用于 D=6 分支：若对有限集 R (|R|=8)，∑ r x = 20 + 2*k 且 ∑ ((r x - 3) + (3 - r x)) ≤ 1，
则 k = 2 且对一切 x ∈ R 有 r x = 3。-/
theorem all_eq_three_of_sum_dev_le_one {α : Type*} (R : Finset α) (r : α → ℕ) (k : ℕ)
    (hcard : R.card = 8)
    (hsum : ∑ x ∈ R, r x = 20 + 2 * k)
    (hdev : ∑ x ∈ R, ((r x - 3) + (3 - r x)) ≤ 1) :
    k = 2 ∧ ∀ x ∈ R, r x = 3
```

## 严格约束
1. **只能创建/编辑 `lean/Erdos23/FlipArithmetic.lean`**，严禁触碰任何其他文件（尤其是 `Spec.lean`、`AuditAxioms.lean`、`Erdos23.lean` 及其他 `Erdos23/*.lean`）。
2. **严禁使用 `sorry`、`admit`、`axiom`、`native_decide`、`implemented_by`、`unsafe`**。
3. **验证方式**：由于 GPT 正在并行编译其他 Lean 模块，请**不要运行 `lake build`**（避免争抢构建锁），请在 `lean/` 目录下仅运行单文件内核检查：
   `lake env lean Erdos23/FlipArithmetic.lean`
   确保退出码为 0、无任何报错或告警即可结束。
