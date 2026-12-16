# 任务单（阶段 2A）：20 顶点四个未闭合非正则窗口的定向构型搜索

## 背景与目标
在阶段 1 中，你的 `probe_n4.py` 表现非常出色，同时 GPT 已经纸面闭合了 $D \le 5$、$D = 10$、$D \ge 11$、6-正则、7-正则、以及 $D = 8, \delta \ge 7$。
现在整个 $n = 4$（$N = 20, D_2 \le 16$）只剩下 **4 个非常窄的非正则子窗口** 尚未纸面闭合。我们需要一个**定向约束搜索脚本**，专门在这 4 个窗口内搜寻“最逼近反例约束”的真实 20 顶点无三角形图（而不再只是最大化全局 $D_2$），为阶段 2 的理论证明提供精确结构线索和反例排雷！

**严格限制**：禁止修改 `lean/`、`paper/`、`README.md` 或已有 `probe_n4.py`；本次仅新建：
1. `python/erdos23_tools/probe_n4_targeted.py`
2. 运行脚本生成 `docs/n4_targeted_report.md`（总耗时控制在 60 秒以内）

## 四个定向搜索窗口与必须记录的精确指标

对每个窗口，请结合“结构化构造 + 局部扰动 + 定向模拟退火（目标函数专门朝下述窗口约束与最小翻转余量优化）”生成足够多的去重 20 顶点无三角形样本（每个窗口至少采样 60–150 个有效样本，且全流程断言 `is_triangle_free(G)`）：

### 窗口 1：$D = 6$ 非正则关键构型（$k_v = 6$）
- **筛选条件**：$\Delta(G) = 6$，$54 \le m \le 59$，存在 6 度根 $v$ 满足 $e(R_v) = 23$（即 $k_v = 6$）。
- **核心问题**：是否存在满足上述条件的 20 顶点无三角形图，使得加权独立数 $\alpha_w(R_v) = \max_{I \subseteq R_v\,\text{ind.}} \sum_{x \in I} w_x \le 6$？（其中 $w_x = \max(0, 2r_x - d_G(x))$）
- **重点记录指标**：
  - $m, \delta, |P_6|, e(R_v), k_v$；
  - 总权重 $W = \sum_{x \in R_v} w_x$、半权和 $S = \sum_{x \in R_v} \lfloor w_x / 2 \rfloor$、加权独立数 $\alpha_w(R_v)$（精确计算！$|R_v|=13$ 很小，枚举全部独立集极快）、半权独立数 $\alpha_s(R_v)$；
  - 残余度数缺额 $\sum_{x \in R_v} (6 - d_x)$、$\sum_{x \in R_v} \lfloor (6 - d_x)/2 \rfloor$；
  - `A_flip_opt`、`B_greedy`、`D_greedy` 与精确 $D_2(G)$。
- 列出 $\alpha_w(R_v) - k_v$ 最小的前 10 个样本（特别报告是否找到任何 $\alpha_w(R_v) \le 6$ 或 $\le 7$ 的图；若有则打印其度数序列、$w_x$ 分布和边表）。

### 窗口 2：$D = 9$ 高残余构型
- **筛选条件**：$\Delta(G) = 9$，尽量最大化 $\min_{d(v)=9} e(R_v)$（目标是尽量迫近 $e(R_v) \ge 17$，且关注是否存在满足 $|P_8 \cap R_v| \in \{3, 4\}$ 且 $r_x \le 5$ 的 9 度图，以及是否存在低度点 $y \in R_v \setminus P_8$ 满足 $r_y = 5$）。
- **重点记录指标**：$m, \delta, |P_8|, p = |P_8 \cap R_v|, e(R_v), k_v, \max_{x \in R_v} r_x, b = |\{y \in L : r_y = 5\}|, z = |\{x \in H : r_x = 5\}|, \alpha_w(R_v), D_2(G)$。
- 列出 $e(R_v)$ 最大的前 10 个 $D=9$ 样本，特别报告：**在整个搜索中是否找到任何一张 $\Delta = 9$ 且 $\min_{v} e(R_v) \ge 17$（或任意 9 度点 $e(R_v) \ge 17$）的 20 顶点无三角形图！**

### 窗口 3：$D = 7$ 非正则构型（$\delta \le 6, m \le 69$）
- **筛选条件**：$\Delta(G) = 7, \delta(G) \le 6, 55 \le m \le 69$（特别关注对 7-正则图 `And(7)`、20 点 7-正则 circulant 删 1~6 条边/局部重连得到的近 7-正则扰动图！）。
- **定向优化目标**：同时最大化 $\min_{v} e(R_v)$（迫近 $\ge 17$）并最小化加权翻转余量 $\alpha_w(R_v) - k_v$ 及平均翻转余量 $\sum_{R_v} r_x w_x - 12 k_v$。
- **重点记录指标**：
  - $m, \delta, |P_7|, \min_v e(R_v)$，以及在最紧 7 度根 $v$ 处的 $e(R_v), k_v$、共邻点分布 $c_x = |N(x) \cap N(v)|$（统计各 $c$ 值的顶点数）、孪生点数 $z = |\{x \in R_v : N(x) = N(v)\}|$、$\alpha_w(R_v) - k_v$、$\sum r_x w_x - 12 k_v$、`A_flip_opt`、`I_flip1`、`B_greedy`、`D_greedy`、精确 $D_2$。
- 列出 $\min_{d(v)=7}(\alpha_w(R_v) - k_v)$ 最小（且 $e(R_v) \ge 17$）的前 12 个样本，对最硬前 2 个输出边表。

### 窗口 4：$D = 8, \delta \le 6$ 构型（$m \le 72, |P_8| \le 6$）
- **筛选条件**：$\Delta(G) = 8, \delta(G) \le 6, 55 \le m \le 72, |P_8| \le 6$（注意必须满足 $P_8$ 独立，否则已被相邻度数和 $\le 15$ 排除！）。
- **定向优化目标**：在满足 $P_8$ 独立且 $|P_8| \le 6$ 的前提下，最大化 $\min_{v \in P_8} e(R_v)$ 并最小化 $\min_{v \in P_8} (\alpha_w(R_v) - k_v)$（特别测试从 `Clebsch+4`、`And(7)` 扰动、`C5` 删边补边等出发的局部搜索）。
- **重点记录指标**：
  - $m, \delta, |P_8|, P_8$ 是否独立；
  - 对最紧 8 度根 $v \in P_8$ 记录：$e(R_v), k_v, |P_8 \cap R_v|, \sum_{u \sim v}(7 - d_u)$（并程序断言恒等式 $k_v = m - 73 + \sum_{u \sim v}(7 - d_u)$ 当 $N(v)$ 全是 $\le 7$ 度点时精确成立！）、$\alpha_w(R_v) - k_v$、$\sum r_x w_x - 11 k_v$、以及边锚定约束 $\min_{uv \in E} (k_u + k_v - 2\operatorname{MaxCut}(G[T_{uv}]))$（对应 GPT 报告式 (8)！）、`A_flip_opt`、`I_flip1`、`B_greedy`、`D_greedy`、精确 $D_2$。
- 列出最紧前 12 个样本（特别报告是否找到任何一张 $P_8$ 独立、$m \le 72$、且对所有 $v \in P_8$ 都有 $e(R_v) \ge 17$ 且 $\alpha_w(R_v) \le k_v$ 的图！对最硬前 2 个输出边表）。

## 交付要求
1. 写好 `python/erdos23_tools/probe_n4_targeted.py` 并实际运行，确保 0 报错且生成结构清晰、数据完整的中文 Markdown 报告 `docs/n4_targeted_report.md`。
2. 在最终回复中给出 4 个窗口各自的核心发现（特别是每个窗口是否存在满足反例必要条件的存活样本，以及最紧余量是多少）。
