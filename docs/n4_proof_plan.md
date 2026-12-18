# Erdős Problem #23 ($n = 4$, $|V| = 20$, $D_2(G) \le 16$) 纯组合纸面全闭合总纲与 Stage 3 Lean 4 形式化路线图

> **当前状态**：纸面纯组合证明 **100% 全闭合（零剩余子情形、零图枚举、零 SAT/SDP、零旗代数）**，且所有算术证书与结构引理均已完成独立逐行复核与 Python 整数递归复算验证。下一步进入 **Stage 3：模块化 Lean 4 形式化与 TCB-0 五步门禁验收**。

---

## 一、全最大度分支闭合总表（$N = 20, b = 16$）

假设 $G = (V, E)$ 是 20 顶点无三角形简单图且 $\neg\,\mathrm{HasCut}(G, 16)$，记最大度 $D = \Delta(G)$。

| 最大度分支 | 纸面状态 | 归档证明位置 | 核心纯组合工具 |
| :--- | :---: | :--- | :--- |
| $D \le 4$ | ✅ 已闭合 | `docs/n4_theory_scan.md` §3.2 | 单步翻转临界斜率 $15r \le 2f + 27 + 6\mathbf{1}_{d \ge 4}$ |
| $D = 5$ | ✅ 已闭合 | `docs/n4_theory_scan.md` §4.1 | 三条点态翻转不等式（$k \ge 3,\ k \le 7,\ k \ge 9$ 矛盾） |
| $D = 6$（全情形） | ✅ 已闭合 | `docs/n4_stage2a_d9_d6.md` §5–§9 | 加权 Ramsey $R(3,3) \le 6, R(3,4) \le 9$、选根界 $\min k_v \le 7$、半权副本图 $S \in \{7,8\}$ + 两步翻转（$75 \le 71$） |
| $D = 7, \delta = 7$ | ✅ 已闭合 | `docs/n4_theory_scan.md` §6；`docs/n4_stage2a_d9_d6.md` §11.2 | 共邻点分类 + 两步翻转（$78 \le 77$ 一行秒杀） |
| $D = 7, \delta \le 6$ | ✅ 已闭合 | `docs/n4_stage2b_d7_d8.md` §2–§4, §6 | 联合 $(f,g)$ 点态证书（式 16–17）+ 局部加权 Ramsey + 七度贪心加强 + 最优选根（式 33）压缩至 7 类最优根 + 共邻点容量（引理 4.3–4.4） |
| $D = 8, \delta \ge 7$ | ✅ 已闭合 | `docs/n4_theory_scan.md` §5.4C | $P_8$ 独立且 $|P_8| \le 6 \implies q=6, m=73, k_v=0$；七度点 $b_x \le 3$ 双计数 $48 \le 42$ |
| $D = 8, \delta \le 6$ | ✅ 已闭合 | `docs/n4_stage2b_d7_d8.md` §2–§3, §5–§6 | 联合 $(f,g)$ 证书给出 $p \ge 1$ 与 $|N(h)\cap N(v)|\le 5$（式 32）+ 8-7 边平衡点（引理 5.1）+ **每七度点至多邻接一个八度点**（引理 5.2）+ 平衡点 $u_y \le 2$（引理 5.3）+ 六点子多重集约束（引理 5.6）压缩至唯一构型 $(q=4,m=67,n=7,U=(0,0,3,3))$ + 换根对称性 $r_x^{(v)} = r_v^{(x)}$（引理 5.8） |
| $D = 9$（全情形） | ✅ 已闭合 | `docs/n4_stage2a_d9_d6.md` §2–§4 | $r_x \le 5$、$p \in \{3,4\}$、$b \ge 1$ 排除、$b = 0$ 的 16 组整数候选经加强 8-7 边贪心与两步翻转（$12 \le 9$）全数排除 |
| $D = 10$ | ✅ 已闭合 | `docs/n4_theory_scan.md` §4.2 | $R$ 二分时每 $a \in N(v)$ 必有一侧邻数 $\le 1$（$D_2 \le 15$）；$R$ 非二分时最短奇圈 $g=5 \implies K_{2,2}$ 8-度边贪心（$D_2 \le 16$） |
| $D \ge 11$ | ✅ 已闭合 | `docs/n4_theory_scan.md` §2.1 | 已有小残余 Mantel（$|R| \le 8 \implies e(R) \le 16$） |

结合已通过 Lean 4 内核验证的 `Erdos23.erdos_23_tight_all 4`（及 `blowupC5_upper_exact 4`），完整确立 **$a(20) = 16$**。

---

## 二、Stage 3 模块化 Lean 4 形式化架构（保持 `Spec.lean` 冻结、0 `sorry`、0 `native_decide`）

复用已有模块 `Spec.lean`、`CutBasic.lean`、`GreedyCut.lean`、`NeighborhoodFlip.lean`、`FlipArithmetic.lean`，在 `feat/n4` 分支上按以下顺序增量开发并逐模块过 `lake build` 与 `leanchecker`：

1. **核心通用武器层（可独立复用，无分支耦合）**
   - `lean/Erdos23/TwoStepFlip.lean`：两步翻转引理（式 10–13）、多点两步翻转（式 49）与 `codegree_shift_flip_bound`。
   - `lean/Erdos23/GreedyRefined.lean`：单点优先贪心（式 8）、边数扣除贪心、以及带 `min(r_x, ⌊d_x/2⌋)` 收费的预染扩展引理。
   - `lean/Erdos23/WeightedRamsey.lean`：$R(3,3) \le 6$、$R(3,4) \le 9$、依赖和加权副本图 `Σ x : R, Fin (s x)` 及引理 3.1 / 9.2 / 9.3 / 9.4。
2. **算术证书与轻度分支层**
   - `lean/Erdos23/FlipArithmeticN4.lean`：所有有限网格 $(r, d)$ 点态自然数不等式（含 $D \le 5$、$D = 6$、$D = 9$ 及联合 $(f,g)$ 式 16–17，纯 `omega`/`decide`）。
   - `lean/Erdos23/CaseN4LowHigh.lean`：$D \le 5$、$D = 10$（含 9 点残余二分/奇圈引理）、$D \ge 11$（复用小残余 Mantel）。
   - `lean/Erdos23/CaseN4Nine.lean`：$D = 9$ 完整闭合定理。
   - `lean/Erdos23/CaseN4Six.lean`：$D = 6$ 完整闭合定理（含选根引理、$k \le 5, k = 7$ 与 $k = 6$）。
3. **重度非正则分支层（$D = 7, 8$）**
   - `lean/Erdos23/RootProfileN4.lean`：整数类型多重集 `(d, r)` 递归生成器 `genCheck` 的完备性归纳证明（纯内核归约检查 `D = 7` 域 `ValidProfile 7 + okBool 7` 共 172 组 / 附带根邻域边数上界为 171 组，及 `D = 8` 共 1,414 组，零图枚举、零 `native_decide`）。
   - `lean/Erdos23/CaseN4Seven.lean`：$D = 7$ 完整闭合（7-正则一行两步翻转 + 最优选根 + 共邻点容量引理 `seven_codegree_capacity`）。
   - `lean/Erdos23/CaseN4Eight.lean`：$D = 8$ 完整闭合（$\delta \ge 7$ + 平衡点引理 `eight_seven_edge_balanced` + 七度点唯一八度邻居 `seven_has_at_most_one_eight_neighbor` + 六点子多重集约束 + 换根对称性）。
4. **总装与审计门禁**
   - `lean/Erdos23/CaseN4.lean`：导出 `hasCut_of_card_twenty`、`erdos_23_n4 : Erdos23At 4`、`erdos_23_le_four : ∀ n ≤ 4, Erdos23At n` 与 `erdos_23_n4_tight : Erdos23TightAt 4`。
   - 更新 `lean/Erdos23.lean`、`lean/AuditAxioms.lean`、`scripts/verify_all.ps1`，全绿通过 5 步门禁（冻结 `Spec.lean` SHA-256 不变、禁用词扫描 0 违规、`lake build`、公理白名单严格为 `[propext, Classical.choice, Quot.sound]`、单线程 `leanchecker` 内核重放）。
