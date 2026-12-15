# Erdős #23（n=3）Lean 4 证明架构方案

## 一、结论

**推荐路线 A。已经找到一条能够覆盖全部 15 顶点情形的纯组合证明，全程不需要枚举图、SAT 证书或小规模递推链。**

核心是从一个顶点的邻域割出发，利用剩余图中的独立集同时翻转若干顶点，再对所有局部翻转收益进行双重计数。

这条路线的预期规模如下。

| 项目 | 评估 |
|---|---|
| 数学证明 | 已推导闭合 |
| 需要枚举的剩余图 | **0 个** |
| 最强 Ramsey 引理 | \(R(3,3)\le 6\)，可直接证明 |
| 外部证书 | 无 |
| `native_decide` | 不需要 |
| 预计 Lean 代码量 | 约 650–1000 行 |
| 是否依赖 14 顶点定理 | 否 |
| 当前验证状态 | 数学推导及关键整数不等式复核完成，尚未进行 Lean 编译验证 |

以下给出完整证明及对应的 Lean 实现蓝图。

---

# 二、核心数学证明

设 \(G\) 是一个 15 顶点无三角形图，记

\[
m=e(G),\qquad D=\Delta(G).
\]

对于任意顶点集合 \(S\)，定义割的代价

\[
C(S)=e(S)+e(V\setminus S).
\]

目标是证明存在 \(S\) 满足 \(C(S)\le 9\)。

采用反证法，假设

\[
\boxed{\forall S\subseteq V,\quad C(S)\ge 10.}
\tag{H}
\]

后续所有推导均在此假设下进行。

## 2.1 基础引理一：部分二染色的贪心扩展

若 \(A,B\) 是两个不相交的独立集，则

\[
\boxed{
D_2(G)\le
\sum_{x\notin A\cup B}
\left\lfloor\frac{d(x)}2\right\rfloor.
}
\tag{1}
\]

证明很直接。先将 \(A,B\) 分别染成两种颜色，再逐个加入剩余顶点，每次选择产生较少同色边的颜色。

每条边只在后加入的端点处计数一次。

这个引理同时承担删点递推、边邻域归约和高度顶点集合归约三项工作。

### 推论一：最大度至多 7

若存在 \(d(v)\ge8\)，取

\[
A=N(v),\qquad R=V\setminus(N(v)\cup\{v\}).
\]

邻域独立，且 \(v\) 在另一侧没有内部边。因此

\[
C(A)=e(R)\le
\left\lfloor\frac{6^2}{4}\right\rfloor=9,
\]

矛盾。

故

\[
\boxed{D\le7.}
\]

### 推论二：任意边的端点度数和至多 11

对于 \(uv\in E(G)\)，由于无三角形，

\[
N(u)\cap N(v)=\varnothing,
\]

且两个邻域均独立。

如果 \(d(u)+d(v)\ge12\)，只剩至多三个顶点需要贪心扩展。由 (1)，

\[
D_2(G)\le3\left\lfloor\frac72\right\rfloor=9.
\]

故

\[
\boxed{uv\in E(G)\Longrightarrow d(u)+d(v)\le11.}
\tag{2}
\]

特别地，所有度数至少为 6 的顶点构成独立集。

这个结论将成为处理最大度 6、7 的关键。

---

## 2.2 核心引理：邻域割的局部翻转平均

这是整个方案最值得优先形式化的部分。

任选一个顶点 \(v\)，记

\[
A=N(v),\qquad R=V\setminus(A\cup\{v\}),
\]

以及

\[
t=|R|=14-d(v),\qquad h=e(R).
\]

由于 \(A\) 独立，邻域割的代价恰为 \(h\)。

依据反例假设，设

\[
h=10+k,\qquad k\ge0.
\]

对于 \(x\in R\)，定义

\[
r_x=|N(x)\cap R|,
\qquad
w_x=\max(0,2r_x-d(x)).
\]

其中 \(w_x\) 表示把 \(x\) 翻转至 \(A\) 一侧能够获得的非负收益。

### 独立集翻转

若 \(I\subseteq R\) 为独立集，则

\[
C(A\cup I)
=h-\sum_{x\in I}(2r_x-d(x)).
\]

只翻转其中收益为正的顶点，由 (H) 得

\[
\boxed{\sum_{x\in I}w_x\le k.}
\tag{3}
\]

特别地，每个顶点满足 \(w_x\le k\)。

### 对剩余图的邻域求和

对于每个 \(y\in R\)，集合 \(N(y)\cap R\) 都是独立集。因此

\[
\sum_{x\in N(y)\cap R}w_x\le k.
\]

对所有 \(y\in R\) 求和并交换求和顺序，得到

\[
\boxed{
\sum_{x\in R}r_x\max(0,2r_x-d(x))\le tk.
}
\tag{4}
\]

另一方面，握手定理给出

\[
\boxed{\sum_{x\in R}r_x=20+2k.}
\tag{5}
\]

这两个式子足以击穿后续全部中等密度分支。

为简化记号，定义

\[
f(r,d)=r\max(0,2r-d).
\]

下面将根据最大度，对 \(f\) 使用不同的线性下界。

---

# 三、逐个消灭最大度分支

## 3.1 第一类：\(D\le4\)

取最大度顶点 \(v\)，于是 \(t=14-D\)。

当 \(0\le r\le d\le4\) 时，有

\[
\boxed{f(r,d)\ge6r-2d-4.}
\tag{6}
\]

这是一个极小的整数不等式，直接分类即可证明。

另外，由邻域独立性，

\[
\sum_{x\in A}d(x)=m-h,
\]

从而

\[
\sum_{x\in R}d(x)=m+h-D.
\]

将 (6) 代入 (4)：

\[
\begin{aligned}
tk
&\ge6\sum_{x\in R}r_x
-2\sum_{x\in R}d(x)-4t\\
&=12h-2(m+h-D)-4t\\
&=10h-2m+2D-4t.
\end{aligned}
\]

代入 \(h=10+k,\ t=14-D\)，得到

\[
(4-D)k\ge44-2m+6D.
\]

又由于 \(2m\le15D\)，

\[
\boxed{(4-D)k\ge44-9D.}
\tag{7}
\]

逐项核算：

| \(D\) | 必须满足 | 实际上限 | 结果 |
|---:|---:|---:|---|
| 4 | \(0\ge8\) | — | 矛盾 |
| 3 | \(k\ge17\) | \(k\le12\) | 矛盾 |
| 2 | \(2k\ge26\) | \(k\le5\) | 矛盾 |
| ≤1 | \(m\ge10\) | \(m\le7\) | 矛盾 |

因此

\[
\boxed{D\le4\text{ 全部排除。}}
\]

特别地，用户重点关注的 **4-正则图也已直接排除**，无需单独分类。

---

## 3.2 第二类：\(D=5\)

这一类只需要一个非常小的 Ramsey 引理。

取任意度数为 5 的顶点 \(v\)。此时 \(t=9\)。

由于 \(d\le5\)，有

\[
f(r,d)\ge3r-6.
\]

代入 (4)：

\[
9k\ge3(20+2k)-54=6+6k.
\]

故

\[
\boxed{k\ge2,\quad h\ge12.}
\tag{8}
\]

### 分支 A：存在两个相邻的 5 度顶点

设 \(uv\) 是一条 \(5-5\) 边，分别记两个邻域割的代价为 \(h_u,h_v\)。

由于两个邻域不相交，

\[
\begin{aligned}
h_u+h_v
&=2m-\sum_{x\in N(u)\cup N(v)}d(x)\\
&=\sum_{x\notin N(u)\cup N(v)}d(x)\\
&\le5\cdot5=25.
\end{aligned}
\]

故至少一个邻域割满足 \(h\le12\)。

结合 (8)，必有

\[
h=12,\qquad k=2.
\]

接下来只需处理这个等号情形。

由单点翻转收益 \(w_x\le2\)，以及 \(d(x)\le5\)，得

\[
r_x\le3.
\]

而

\[
\sum_{x\in R}r_x=24,\qquad |R|=9.
\]

因此至少有六个顶点满足 \(r_x=3\)。每个这样的顶点均有

\[
w_x\ge6-5=1.
\]

在这六个顶点中，由 \(R(3,3)\le6\)，必然存在三个互不相邻的顶点。

同时翻转它们，收益至少为 3，与 \(k=2\) 矛盾。

**这里的 Ramsey 引理无需引用大型理论。** 任取六点中的一点，它要么有至少三个邻点，要么有至少三个非邻点。结合无三角形条件即可构造独立三元组。

### 分支 B：所有 5 度顶点构成独立集

记全部 5 度顶点集合为 \(P\)，取 \(v\in P\)。

由于 \(P\) 和 \(N(v)\) 是两个不相交的独立集，剩余顶点度数至多 4，应用贪心扩展引理：

\[
10\le2(15-5-|P|).
\]

故

\[
|P|\le5.
\]

记 \(p=|P\cap R|\)，则 \(p\le4\)。

此时使用更强的逐点下界

\[
f(r,d)\ge
6r-12-3\mathbf1_{d=5}.
\]

求和得到

\[
\begin{aligned}
9k
&\ge6(20+2k)-12\cdot9-3p\\
&=12+12k-3p\\
&\ge12k.
\end{aligned}
\]

因此 \(k=0\)，与 (8) 的 \(k\ge2\) 矛盾。

综上，

\[
\boxed{D=5\text{ 全部排除。}}
\]

---

## 3.3 第三类：\(D=6\)

这是整个证明最精细的分支，但仍然可以纯组合解决。

令

\[
P=\{x:d(x)\ge6\}.
\]

由 (2)，\(P\) 是独立集。

取 \(v\in P\)，此时

\[
|N(v)|=6,\qquad t=8.
\]

记

\[
p=|P\cap R|=|P|-1.
\]

先对 \(P\) 和 \(N(v)\) 分别染色。其余顶点度数至多 5，由贪心引理，

\[
10\le2(15-6-|P|).
\]

于是

\[
\boxed{|P|\le4,\quad p\le3.}
\tag{9}
\]

### 第一步：迫使剩余图为 3-正则图

对所有 \(0\le r\le d\le6\)，关键整数不等式为

\[
\boxed{
f(r,d)\ge
4r-9-3\mathbf1_{d\ge6}+|r-3|.
}
\tag{10}
\]

该式已对全部允许的整数参数逐项核算。

设

\[
L=\sum_{x\in R}|r_x-3|.
\]

代入 (4)：

\[
\begin{aligned}
8k
&\ge4(20+2k)-9\cdot8-3p+L\\
&=8+8k-3p+L.
\end{aligned}
\]

消去两侧的 \(8k\)，得到

\[
8+L\le3p\le9.
\]

故

\[
p=3,\qquad L\le1.
\]

但 \(\sum r_x=20+2k\) 是偶数，\(3|R|=24\) 也是偶数，因此 \(L\) 必须是偶数。

于是

\[
\boxed{L=0.}
\]

这意味着

\[
\boxed{\forall x\in R,\quad r_x=3.}
\]

从而

\[
2h=24,\qquad h=12,\qquad k=2.
\]

形式化时甚至可以省去绝对值的奇偶性证明，直接由

\[
-L\le\sum_{x\in R}(r_x-3)\le L
\]

推出

\[
|2k-4|\le1,
\]

所以 \(k=2\)。再结合 \(L\le1\) 和总和为零，排除唯一一个非零偏差。

### 第二步：一个高度顶点的邻域立即产生矛盾

因为 \(p=3\)，可取 \(y\in P\cap R\)。

它在 \(R\) 中恰好有三个邻点。

由于 \(P\) 独立，这三个邻点均不属于 \(P\)，故度数至多 5。

又因为它们均满足 \(r_x=3\)，所以

\[
w_x\ge1.
\]

而这三个邻点构成独立集，故

\[
\sum_{x\in N(y)\cap R}w_x\ge3>k=2.
\]

与 (3) 矛盾。

因此

\[
\boxed{D=6\text{ 全部排除。}}
\]

**特别值得注意的是，完全不需要分类 8 顶点的三正则无三角形图。**

---

## 3.4 第四类：\(D=7\)

仍令 \(P=\{x:d(x)\ge6\}\)。

取 \(d(v)=7\)，于是 \(t=7\)。

同样使用两个独立集 \(P,N(v)\) 贪心扩展，得到

\[
10\le2(15-7-|P|).
\]

所以

\[
|P|\le3,\qquad p\le2.
\]

此时只需较弱的逐点不等式

\[
f(r,d)\ge4r-9-3\mathbf1_{d\ge6},
\qquad d\le7.
\]

求和得

\[
\begin{aligned}
7k
&\ge4(20+2k)-9\cdot7-3p\\
&=17+8k-3p\\
&\ge11+8k.
\end{aligned}
\]

即

\[
0\ge11+k,
\]

矛盾。

故

\[
\boxed{D=7\text{ 全部排除。}}
\]

---

## 3.5 主定理闭合

所有可能的最大度均已排除。

| 最大度 | 排除方法 |
|---|---|
| \(D\le4\) | 翻转平均＋握手定理 |
| \(D=5\) | 翻转平均＋独立三元组 |
| \(D=6\) | 翻转平均的等号结构 |
| \(D=7\) | 高度独立集＋翻转平均 |
| \(D\ge8\) | 邻域割＋Mantel |

因此假设 (H) 不成立。

存在割 \(S\) 满足 \(C(S)\le9\)。保留所有跨割边即可得到所需的二分子图 \(H\le G\)。

\[
\boxed{D_2(G)\le9.}\qquad\square
\]

这条证明甚至不需要事先假设 \(\delta(G)\ge4\)。

---

# 四、数值边界与危险图核验

## 4.1 用户提出的初始归约

| 条件 | 核验结果 |
|---|---|
| \(\delta\le3\)，已知 \(D_2(14)\le8\) | \(8+\lfloor3/2\rfloor=9\)，正确 |
| \(\Delta\ge8\) | 剩余至多 6 点，Mantel 给出 9，正确 |
| \(4\le\delta\le\Delta\le7\) | \(30\le m\le52\)，正确 |
| 15 顶点 5-正则图 | 不存在，度数和 75 为奇数 |
| 15 顶点 4-正则图 | 30 边，已由 \(D\le4\) 分支覆盖 |
| 15 顶点 6-正则图 | 45 边，已由 \(D=6\) 分支覆盖 |

还可以再加强一次密度归约。假设存在反例，对所有邻域割求和可得

\[
\sum_v d(v)^2\le15(m-10).
\]

再由 Cauchy 不等式，

\[
4m^2\le225(m-10).
\]

整数解满足

\[
13\le m\le43.
\]

所以原先的中间区间实际上还能缩至 \(30\le m\le43\)。不过主证明无需引入这条额外不等式。

## 4.2 Clebsch 图删去一个顶点

本轮使用 Clebsch 图的折叠四维立方体表示，独立枚举了固定一个顶点颜色后的全部 \(2^{14}=16384\) 个割。

| 指标 | 结果 |
|---|---:|
| 顶点数 | 15 |
| 边数 | 35 |
| 度数分布 | \(4^5 5^{10}\) |
| 最大割 | 28 |
| **最小删边数** | **7** |
| 达到最优的割数（忽略颜色互换） | 5 |
| 最佳单邻域割代价 | 12 |

因此

\[
\boxed{D_2(\mathrm{Clebsch}-v)=7.}
\]

它很好地说明了单邻域割的局限性。即使最佳邻域割也需要删 12 条边，但通过独立集翻转可以继续改善。

本方案的 \(D=5\) 分支正是为这种障碍设计的。

## 4.3 均匀吹大的五环 \(C_5[3,3,3,3,3]\)

独立枚举结果如下。

| 指标 | 结果 |
|---|---:|
| 边数 | 45 |
| 度数 | 全部为 6 |
| 最大割 | 36 |
| **最小删边数** | **9** |
| 最佳邻域割代价 | 9 |

这个图说明目标界确实紧。

证明采用反例阈值 \(10\)，恰好保留了代价为 9 的等号情况，没有误排真正的极值图。

---

# 五、路线 B 与路线 C 的评估

## 5.1 路线 B：结构归约＋有限检查

本方案实际上只剩下几条单变量或双变量的整数不等式需要机械核验。

| 引理 | 参数范围 |
|---|---|
| 式 (6) | \(0\le r\le d\le4\) |
| 5 度下界第一式 | \(0\le r\le d\le5\) |
| 5 度下界第二式 | \(0\le r\le d\le5\) |
| 式 (10) | \(0\le r\le d\le6\) |
| 7 度下界 | \(0\le r\le d\le7\) |

最大的参数空间只有 36 对整数。

可以统一采用

```lean
interval_cases d <;> interval_cases r <;> norm_num
```

或按照 \(r\le2,\ r=3,\ r\ge4\) 分段证明。

因此即使将其称为路线 B，也只是极小的算术检查。

**剩余图枚举核为空。**

## 5.2 路线 C：14 顶点辅助定理

已有小图极值数据给出的精确值如下，见 [OEIS A389646](https://oeis.org/A389646) 和 [McKay 极值图数据库](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)。

| 顶点数 | 精确最大值 | 用户提出的辅助界 |
|---:|---:|---:|
| 12 | 5 | 6 |
| 13 | 6 | 7 |
| 14 | 7 | 8 |
| 15 | 9 | 9 |

这些外部数据只用于交叉核验，不进入形式化证明。

实际上，前述翻转平均法也能独立推出

\[
\boxed{D_2(14)\le8.}
\]

将反例阈值改为 9，使用

\[
h=9+k,\qquad t=13-D,
\]

则核心公式变为

\[
\sum f(r_x,d(x))\le tk,\qquad
\sum r_x=18+2k.
\]

各分支的关键数值如下。

| 最大度 | 核心矛盾 |
|---|---|
| \(D\le4\) | \((3-D)k\ge38-8D\)，结合 \(m\le7D\) 排除 |
| \(D=5\)，存在 5-5 边 | 平均给出 \(k\ge3\)，邻域对给出 \(k\le1\) |
| \(D=5\)，不存在 5-5 边 | \(p\le3\)，得到 \(8k\ge3+12k\) |
| \(D=6\) | \(p\le2\)，得到 \(7k\ge3+8k\) |
| \(D=7\) | 剩余 6 点，平均式直接矛盾 |
| \(D\ge8\) | 剩余至多 5 点，Mantel 给出 6 |

其中高度顶点集合依然独立，因为两个相邻的高度顶点只会留下至多两个点，贪心扩展代价至多 6。

所以，14 顶点辅助定理完全可以作为后续复用成果。

**本轮不建议先实现它。** 15 顶点的直接证明已经闭合，额外递推会增加诱导子图、顶点重编号、染色限制与延拓等 Lean 工程成本。

---

# 六、Lean 4 模块化架构

已对照仓库中 Mathlib v4.24.0 的本地源码。建议将证明拆成以下五个模块。

```text
lean/Erdos23/
├── Spec.lean                 -- 冻结
├── Sanity.lean               -- 保持现状
├── CutBasic.lean
├── GreedyCut.lean
├── NeighborhoodFlip.lean
├── FlipArithmetic.lean
└── CaseN3.lean
```

以下签名是建议接口，尚未通过编译检查。

## 6.1 `CutBasic.lean`

**预计 130–200 行。**

职责是建立割的计数模型及与冻结规格的桥接。

建议统一使用 `Finset V` 表示顶点集合，避免频繁构造诱导子图。

```lean
namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V]
variable (G : SimpleGraph V)

noncomputable def localDeg
    (S : Finset V) (x : V) : ℕ :=
  (G.neighborFinset x ∩ S).card

noncomputable def innerTwice
    (S : Finset V) : ℕ :=
  ∑ x ∈ S, localDeg G S x

noncomputable def costTwice
    (S : Finset V) : ℕ :=
  innerTwice G S + innerTwice G Sᶜ

def HasCut (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ S : Finset V, costTwice G S ≤ 2 * b
```

核心定理：

```lean
theorem hasCut_to_bipartite
    {b : ℕ} (hc : HasCut G b) :
    ∃ H : SimpleGraph V,
      H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ b
```

建议使用双倍边数作为内部计数，避免自然数除法。

但必须同时证明内部边数为偶数，或者通过精确边数等式恢复反例阈值。

特别注意

\[
\neg(\text{costTwice}\le18)
\]

单独只能推出 `costTwice ≥ 19`，要得到 `≥ 20` 还需要偶性。这是实施时必须处理的细节。

### 可直接复用的 Mathlib 引理

已在本地版本确认存在：

- `SimpleGraph.sum_degrees_eq_twice_card_edges`
- `SimpleGraph.isIndepSet_neighborSet_of_triangleFree`
- `SimpleGraph.IsBipartiteWith.isBipartite`
- `SimpleGraph.edgeFinset_mono`
- `SimpleGraph.edgeFinset_inf`
- `SimpleGraph.neighborFinset_eq_filter`

最终桥接只做一次，后续数学证明完全使用割的语言。

---

## 6.2 `GreedyCut.lean`

**预计 100–160 行。**

核心目标：

```lean
theorem greedy_extension
    (A B : Finset V)
    (hdisj : Disjoint A B)
    (hA : G.IsIndepSet ↑A)
    (hB : G.IsIndepSet ↑B) :
    HasCut G
      (∑ x ∈ (A ∪ B)ᶜ, G.degree x / 2)
```

实现时建议先证明更一般的部分染色延拓引理。

对未染色集合的基数归纳，每次加入一个顶点，分别计算加入左右两侧的代价，由两者较小值控制新增代价。

随后封装：

```lean
theorem edge_degree_sum_le_eleven
    (hn : Fintype.card V = 15)
    (ht : G.CliqueFree 3)
    (hbad : ¬ HasCut G 9)
    (hD : ∀ x, G.degree x ≤ 7)
    {u v : V} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ 11
```

以及高度独立集和剩余顶点数的界。

---

## 6.3 `NeighborhoodFlip.lean`

**预计 180–270 行。**

这是整个项目的核心数学模块，建议由 GPT 主写。

```lean
noncomputable def residual (v : V) : Finset V :=
  (insert v (G.neighborFinset v))ᶜ

noncomputable def gain
    (R : Finset V) (x : V) : ℕ :=
  2 * localDeg G R x - G.degree x
```

这里使用自然数截断减法，天然实现

\[
\max(0,2r-d).
\]

建议核心定理接口：

```lean
theorem independent_gain_le
    (ht : G.CliqueFree 3)
    (v : V) (b k : ℕ)
    (hbad : ¬ HasCut G b)
    (hh : innerTwice G (residual G v) =
      2 * (b + 1 + k))
    (I : Finset V)
    (hI : I ⊆ residual G v)
    (hi : G.IsIndepSet ↑I) :
    (∑ x ∈ I, gain G (residual G v) x) ≤ k
```

然后证明核心双重计数：

```lean
theorem weighted_neighbor_sum
    (R : Finset V) (w : V → ℕ) :
    (∑ y ∈ R,
      ∑ x ∈ G.neighborFinset y ∩ R, w x) =
    ∑ x ∈ R, localDeg G R x * w x
```

最终得到：

```lean
theorem neighborhood_flip_bound
    (ht : G.CliqueFree 3)
    (v : V) (b k : ℕ)
    (hbad : ¬ HasCut G b)
    (hh : innerTwice G (residual G v) =
      2 * (b + 1 + k)) :
    let R := residual G v
    (∑ x ∈ R, localDeg G R x * gain G R x)
      ≤ R.card * k
```

### 实现关键

证明 `independent_gain_le` 时，不能直接翻转整个 \(I\)。

必须先定义

```lean
let J := I.filter fun x =>
  G.degree x < 2 * localDeg G R x
```

只翻转正收益顶点，并证明

\[
\sum_{x\in J}(2r_x-d_x)
=\sum_{x\in I}w_x.
\]

这一步是整个形式化最容易产生自然数截断错误的地方。

---

## 6.4 `FlipArithmetic.lean`

**预计 50–100 行。**

完全独立于图论的算术模块。

建议在此模块中将不等式改写为无负数形式。

例如：

```lean
def flipTerm (r d : ℕ) : ℕ :=
  r * (2 * r - d)

theorem flip_le_four
    (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 4) :
    6 * r ≤ flipTerm r d + 2 * d + 4

theorem flip_le_five
    (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 5) :
    3 * r ≤ flipTerm r d + 6
```

最重要的 6 度不等式：

```lean
theorem flip_le_six_sharp
    (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 6) :
    4 * r + (r - 3) + (3 - r) ≤
      flipTerm r d + 9 +
        (if 6 ≤ d then 3 else 0)
```

这里

```lean
(r - 3) + (3 - r)
```

恰好等于 \(|r-3|\)，可以避免引入整数绝对值转换。

这组引理适合使用 `interval_cases`、`norm_num` 和 `omega`，无需任何外部求解器。

---

## 6.5 `CaseN3.lean`

**预计 190–270 行。**

负责将所有分支组合成最终定理。

建议拆成：

```lean
theorem no_counterexample_max_four ...
theorem no_counterexample_max_five ...
theorem no_counterexample_max_six ...
theorem no_counterexample_max_seven ...
theorem hasCut_of_large_degree ...
```

另加一个小型独立三元组引理：

```lean
theorem exists_indep_three
    (ht : G.CliqueFree 3)
    (S : Finset V)
    (hs : 6 ≤ S.card) :
    ∃ I : Finset V,
      I ⊆ S ∧ I.card = 3 ∧
      G.IsIndepSet ↑I
```

最终目标保持与冻结规格一致：

```lean
theorem erdos_23_n3 : Erdos23At 3 := by
  intro G ht
  apply hasCut_to_bipartite
  -- 调用已经证明的 15 点割定理
  exact hasCut_fifteen G ht
```

主定理本身应当非常短。

---

# 七、建议实施顺序与分工

| 顺序 | 工作内容 | 负责人 | 预计行数 |
|---:|---|---|---:|
| 1 | 割的定义、计数恒等式、规格桥接 | GPT | 130–200 |
| 2 | 贪心扩展引理 | GPT | 100–160 |
| 3 | 局部翻转与双重计数 | GPT | 180–270 |
| 4 | 有界整数不等式 | GPT，可由 DeepSeek 辅助生成草稿 | 50–100 |
| 5 | Ramsey 小引理及最大度分支 | GPT | 190–270 |
| 6 | 数值复核、测试图与回归脚本 | DeepSeek | Python |
| 7 | 独立检查与公理审计 | Gemini | — |

### 建议交给 DeepSeek 的工作

- 独立核验本文全部逐点算术不等式。
- 使用 Python 在随机无三角形图中检查翻转恒等式。
- 构造 Clebsch−1、均匀五环吹大图等测试样例。
- 整理 Mathlib 辅助引理和独立三元组证明草稿。

按照协作协议，正式 Lean 核心证明由 GPT 负责。

### 最值得优先攻克的三个 Lean 引理

1. `hasCut_to_bipartite`
2. `independent_gain_le`
3. `neighborhood_flip_bound`

完成这三个引理后，剩余工作的主要难度就是有限集合计数与线性整数算术。

---

# 八、验收门禁

当前仓库的 `AuditAxioms.lean` 和 `verify_all.ps1` 只要求检查已有的 `erdos_23_n1_tight`。

正式合入时，应由 Gemini 按协议登记新目标：

```lean
#print axioms Erdos23.erdos_23_n3
```

并将其加入 `verify_all.ps1` 的 `ExpectedTheorems` 列表。

最终运行：

```powershell
pwsh -ExecutionPolicy Bypass -File scripts/verify_all.ps1
```

验收要求保持不变：

- `Spec.lean` 不变。
- `lake build` 成功。
- 无 `sorry`、`admit`、`native_decide` 或自定义公理。
- 最终定理依赖公理仅限 `propext`、`Classical.choice`、`Quot.sound`。

---

# 九、最终建议

**建议直接启动这条纯组合路线的 Lean 实现，暂缓 SAT 与全图枚举方向。**

整个证明最有价值的部分是下面这个可复用的局部翻转界：

\[
\boxed{
\sum_{x\in R}
d_R(x)\bigl(2d_R(x)-d_G(x)\bigr)_+
\le
|R|\bigl(e(R)-10\bigr).
}
\]

它将原本需要讨论大量图结构的问题压缩成了少数整数不等式，并完整覆盖了 \(D=4,5,6,7\) 的中等密度区间。

本轮已完成只读分析，没有修改仓库文件。数学方案已闭合，下一阶段需要通过实际 Lean 编译和内核审计确认形式化实现。