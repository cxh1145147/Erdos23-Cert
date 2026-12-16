# 任务单：构建 $n=4$（20 顶点无三角形图）高难图压力库与初等上界探测脚本

## 背景与范围限制
- 我们已经完成了 Erdős Problem #23 ($n \le 3$) 的纯组合 Lean 4 形式化，现在在 `feat/n4` 分支上开启 **$n = 4$（$N = 20$ 顶点，目标删边数 $D_2(G) \le 16$）** 的第一阶段探测。
- **严格禁止修改** `lean/`、`paper/`、`README.md` 或任何已有文件；本次仅新建：
  1. `python/erdos23_tools/probe_n4.py`（可参考已有 `python/erdos23_tools/probe_n3.py` 的代码风格与合法性审计逻辑）
  2. 运行该脚本生成 `docs/n4_probe_report.md`

## 核心任务要求

### 1. 高速精确 $D_2(G)$ 计算器（面向 $N = 20$）
- 20 个顶点的二分划有 $2^{19} = 524{,}288$ 种。
- 请使用高效算法确保单图精确计算 $D_2(G)$ 极快（例如 **10+10 分半查表 / Meet-in-the-Middle** 或 **Gray-code 增量位运算**；若环境有 `numpy` 可选向量化，但纯 Python 必须也能在单图 $\le 0.05$ 秒内完成，整个脚本总耗时控制在 **60 秒以内**）。
- 务必先用 2–3 个小图（如 $C_5[4,4,4,4,4]$ 应得 $D_2 = 16$，Petersen 应得 $3$，Clebsch 16 点应得 $8$）做自检断言，确保精确 $D_2(G)$ 计算 100% 准确！

### 2. 构造丰富的 20 顶点无三角形高难图库（去重后建议 250–400 个 20 顶点样本）
请覆盖以下全部家族（所有图必须严格断言 `is_triangle_free(G)`）：
1. **平衡与不平衡 $C_5$ 吹大**：$C_5[4,4,4,4,4]$（$m=80, D=8, D_2=16$）、各类不平衡 $C_5[a,b,c,d,e]$（$a+b+c+d+e=20$）；
2. **$C_5[4,4,4,4,4]$ 删边与局部扰动变体**：删去 1~6 条边，及删边后随机补边至极大无三角形图；
3. **经典高难无三角形基底图及其 20 顶点扩充/变体**：
   - **Andrásfai 图 $\mathrm{And}(7)$**（20 顶点、7-正则、70 边，循环图 $\mathrm{Cay}(\mathbb{Z}_{20}, \{\pm 1, \pm 4, \pm 7, 10\})$ — 请程序检查其确实无三角形且 7-正则！）及其删边/扰动变体；
   - **Mycielski(Petersen) 删 1 点**（21-1 = 20 顶点无三角形图）；
   - **Clebsch (16 点 5-正则) + 4 点** 并随机补边至极大无三角形图（多个随机种子）；
   - **Grötzsch (11 点) + 9 点** 并补边至极大无三角形图；
   - **Petersen 棱柱（Petersen $\square K_2$，20 顶点 4-正则）** 及其他 20 顶点无三角形循环图（如穷举所有 20 顶点无三角形 Cayley/circulant 图，尤其是 5/6/7 正则的！）；
   - **吹大 $C_7$**（如 $C_7[3,3,3,3,3,3,2]$ 等 20 顶点无三角形图）；
4. **中等密度随机极大无三角形图**（重点覆盖 $34 \le m \le 78$、最大度 $D \in \{5,6,7,8,9,10\}$）；
5. **局部搜索与模拟退火（注意修复 `best` 更新 bug）**：
   - 目标 1：最大化精确 $D_2(G)$（专门寻找 $D_2 \ge 13$ 的非吹大高难图）；
   - 目标 2：在 $34 \le m \le 78$ 内专门最大化 `min(B_greedy, D_greedy, A_flip1, I_exact)`，主动搜寻试图逃逸初等上界的反例线索！

### 3. 评测候选初等上界（必须对所有样本做 0 违规合法性审计：`b(G) >= D_2(G)`）
请实现并评测以下合法初等上界（对任何图都必须是数学上普遍成立的合法上界）：
1. `M_half`：$\lfloor m / 2 \rfloor$
2. `CS_avg`：$\lfloor m - 4m^2 / N^2 \rfloor$（全顶点平均 $e(R_v)$ 的 Cauchy–Schwarz 上界）
3. `EFPS_thm1`：$\lfloor \min(\frac{m}{2} - \frac{2m(2m^2-N^3)}{N^2(N^2-2m)},\; m - \frac{4m^2}{N^2}) \rfloor$（当 $2m < N^2$ 时）
4. `A_exact`：$\min_v e(R_v)$（单邻域割）
5. `A_flip1`：$\min_v \min_{y \in R_v} \mathrm{cost}(N(v) \cup J_{v,y})$，其中 $J_{v,y} = \{x \in N(y)\cap R_v : 2d_{R_v}(x) > d_G(x)\}$（单步残余邻域独立集翻转，直接对应我们已形式化的 `independent_gain_le`！）
6. `A_flip_opt`：$\min_v \min_{I \subseteq R_v\ \text{indep.}} \mathrm{cost}(N(v) \cup I)$（单邻域 + 残余集最优独立集翻转）
7. `I_exact`：$\min_{I\ \text{indep.}} e(G[V \setminus I])$（最大/最优独立集割）
8. `I_flip1`：$\min_{I\ \text{max indep.}} \min_{y \in V\setminus I} \mathrm{cost}(I \cup J_{I,y})$（极大独立集基底 + 单步残余邻域翻转）
9. `B_greedy`：$\min_{uv \in E}$ 固定 $N(u)$ 左、$N(v)$ 右，残余点按最优/自然顺序贪心二染色
10. `B_exact`：$\min_{uv \in E}$ 固定 $N(u)$ 左、$N(v)$ 右，残余集最优划分
11. `D_greedy`：$\min_v$ 固定 $N(v)$ 左、$\{v\}$ 右，残余集 $R_v$ 贪心二染色
12. `D_exact`：$\min_v$ 固定 $N(v)$ 左、$\{v\}$ 右，残余集 $R_v$ 最优划分
13. `Rec_15_deg`：$\min_{|S|=5} \bigl(9 + \text{按度数贪心回插 } S \text{ 到 } G-S \text{ 的最坏删边增量}\bigr)$（直接复用我们已在 Lean 证明的 $a(15)=9$！注意：合法性上界必须取 $\sum_{i=1}^5 \lfloor d_{G - \{s_1,\dots,s_{i-1}\}}(s_i) / 2 \rfloor$，即逐个删去 $s_1,\dots,s_5$ 的退化删点代价之和 $+ 9$！）
14. `Rec_19_diag`（**诊断指标**，报告中须注明 $a(19)=14$ 尚未在 Lean 形式化）：$\min_v (14 + \lfloor d(v)/2 \rfloor)$

### 4. 额外诊断统计（为 GPT 理论攻关提供数据支撑）
- 对所有满足 $34 \le m \le 78$ 且 $A_{\text{exact}} > 16$ 的 20 顶点图，按最大度 $D \in \{4..10\}$ 分组统计：
  - 精确 $D_2(G)$ 最大值；
  - `A_exact`, `A_flip1`, `I_exact`, `B_greedy`, `D_greedy`, `Rec_15_deg` 的最大值及 $> 16$ 的逃逸样本数；
  - 对 $D_2(G) \ge 13$ 或逃逸 `A_exact` 的代表图，记录其 $(m, \Delta, \delta, \alpha(G), D_2(G))$、各上界数值、以及 Lemma 2.3（`neighborhood_flip_bound`）在最大度顶点 $v$ 处的实际左边 $\sum_{x \in R_v} r_x w_x$ 与右边 $|R_v| k$。

### 5. 输出报告 `docs/n4_probe_report.md`
用清晰中文 Markdown 生成完整报告，包含：
1. 样本概况、合法性审计结果（违规数必须为 0）、精确 $D_2(G)$ 分布；
2. 重点经典图与最高难 Top-15 样本总表（含 `And(7)`、`C5[4,4,4,4,4]`、`Mycielski(Petersen)-v`、`Clebsch+4`、`Petersen prism` 等）；
3. 14 个候选上界的全局最大值与单界/双界覆盖能力（哪些单个界或 2-界组合能把全部 20 顶点样本压到 $\le 16$）；
4. 按最大度 $D \in \{4..10\}$ 分组统计表；
5. 逃逸分析（分别列出使 `A_exact > 16`、`A_flip1 > 16`、`B_greedy > 16`、`D_greedy > 16`、`I_exact > 16`、`EFPS_thm1 > 16` 的最硬样本，以及若存在使所有强上界仍逼近 16 的非吹大样本，给出其邻接矩阵/边表）。

完成后请实际运行 `python python/erdos23_tools/probe_n4.py` 验证脚本无报错且生成了 `docs/n4_probe_report.md`，并在回复中给出核心数据摘要。
