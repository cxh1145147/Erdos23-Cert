# Erdős #23 · Stage 2B 最终证明稿

**两个目标分支均已取得纸面证明，没有剩余参数窗口。**

| 分支 | 结果 | 关键步骤 |
|---|---|---|
| \(D=7,\ \delta\le6\) | ✅ 闭合 | 联合翻转、最优选根、共邻点双计数 |
| \(D=8,\ \delta\le6\) | ✅ 闭合 | 联合翻转、八度点之间的共邻点限制、换根 |
| 剩余未解决分支 | **0** | — |

结合此前 Stage 1 和 Stage 2A 的结果，得到完整的纸面证明路线

\[
\boxed{\forall G,\quad |V(G)|=20,\quad G\text{ 无三角形}
\implies D_2(G)\le16.}
\]

本次证明使用初等组合论和有限整数参数检查。**没有枚举图，没有调用 SAT、SDP 或旗代数。** 文末附完整的整数检查程序，可以独立复算全部候选表。

需要说明的是，目前完成的是数学证明稿及整数算术验证，尚未通过 Lean 内核验证。我遵守了只读会话要求，没有修改仓库文件。

---

# 一、统一记号与基础引理

设 \(G=(V,E)\) 是一个20点无三角形简单图，边数为 \(m\)，最大度为 \(D\in\{7,8\}\)。

反设

\[
\neg\mathrm{HasCut}(G,16).
\]

即任何二染色都至少留下17条同色边。

固定最大度顶点 \(v\)，记

\[
A=N(v),\qquad R=V\setminus(A\cup\{v\}),
\]

以及

\[
\begin{aligned}
t&=19-D,\\
e(R)&=17+k,\\
d_x&=d_G(x),\\
r_x&=d_R(x),\\
c_x&=d_x-r_x,\\
w_x&=(2r_x-d_x)_+,\\
f_x&=r_xw_x,\\
g_x&=c_x(2r_x-d_x+2)_+.
\end{aligned}
\]

这里 \(z_+=\max(0,z)\)。

由于 \(A\) 独立，直接计数得到

\[
\sum_R r_x=34+2k,
\tag{1}
\]

\[
\sum_R d_x=m+17+k-D,
\tag{2}
\]

\[
\sum_A d_a=m-17-k.
\tag{3}
\]

## 引理 1.1　统一翻转约束

对任意独立集 \(I\subseteq R\)，有

\[
\sum_{x\in I}w_x\le k.
\tag{4}
\]

因此

\[
\boxed{\sum_Rf_x\le(19-D)k.}
\tag{5}
\]

对任意 \(a\in A\)，有

\[
\boxed{
\sum_{x\in N_R(a)}(2r_x-d_x+2)_+
\le k+d_a.
}
\tag{6}
\]

因此

\[
\boxed{\sum_Rg_x\le(D-1)k+m-17.}
\tag{7}
\]

**证明。** 从割 \(A\mid V\setminus A\) 出发，其同色边数为 \(17+k\)。

同时翻转独立集中的所有正收益顶点，得到式 (4)。对每个独立邻域 \(N_R(y)\) 求和得到式 (5)。

先将 \(a\) 翻转到另一侧，增加 \(d_a\) 条同色边。此时 \(N_R(a)\) 中每个顶点的翻转收益增加2。由于该邻域独立，可以同时翻转全部正收益顶点，得到式 (6)。

对 \(a\in A\) 求和并使用式 (3)，得到式 (7)。\(\square\)

多点两步翻转同样成立：

\[
\boxed{
\sum_{x\in I}(2r_x-d_x)
+\sum_{a\in A}(2|N(a)\cap I|-d_a)_+
\le k.
}
\tag{8}
\]

证明只需先翻转 \(I\)，再翻转 \(A\) 内所有正收益点。

---

## 引理 1.2　贪心延拓

若 \(X,Y\) 是不相交的独立集，分别预染为两色，剩余集合为 \(T\)，则

\[
17\le\sum_{x\in T}\left\lfloor d_x/2\right\rfloor.
\tag{9}
\]

进一步，

\[
17\le
\left\lfloor
\frac{\sum_{x\in T}d_x-e(T)}2
\right\rfloor.
\tag{10}
\]

每个顶点着色时选择已着色邻居较少的一侧即可。第二式利用了 \(T\) 内部的每条边恰好只在后一个端点着色时计费。

特别地，若 \(X=A\)，剩余顶点 \(x\in R\) 的费用始终至多

\[
\min\left(r_x,\left\lfloor d_x/2\right\rfloor\right).
\tag{11}
\]

因为选择与 \(A\) 相反的颜色时，费用至多为 \(r_x\)。

若 \(x\) 第一个着色，还可以将其费用限制在 \(c_x\) 以内。

---

## 引理 1.3　边锚定约束

对任意边 \(uv\)，令

\[
T_{uv}=V\setminus(N(u)\cup N(v)).
\]

则

\[
\boxed{2\operatorname{MaxCut}(G[T_{uv}])\le k_u+k_v.}
\tag{12}
\]

**证明。**

两个邻域分别独立且互不相交。

预染两个邻域，再给 \(T=T_{uv}\) 取一个最大割。考虑该割的两种整体颜色方向。

两种方向的同色边数之和为

\[
e(T,N(u)\cup N(v))+2e(T)-2\operatorname{MaxCut}(G[T]).
\]

前两项之和为

\[
\sum_{x\in T}d_x
=e(R_u)+e(R_v)
=34+k_u+k_v.
\]

两种方向的代价均至少17，故结论成立。\(\square\)

---

## 引理 1.4　统一的局部限制

两个目标分支均满足

\[
\boxed{r_x\le6.}
\tag{13}
\]

因为 \(A\) 和 \(\{v\}\cup N_R(x)\) 是不相交的独立集。

当 \(D=7\) 时，

\[
17\le3(12-r_x),
\]

当 \(D=8\) 时，

\[
17\le4(11-r_x).
\]

均得到 \(r_x\le6\)。

此外，对任意残余边 \(xy\)，有

\[
\boxed{c_x+c_y\le D.}
\tag{14}
\]

这是因为 \(x,y\) 在 \(A\) 中的邻域必须不相交。

因此集合

\[
\{x\in R:2c_x>D\}
\]

独立，进而满足

\[
\sum_{2c_x>D}r_x\le17+k.
\tag{15}
\]

---

# 二、联合 \(f+g\) 点态不等式

这是本次两个分支共同的算术基础。

## 引理 2.1　两条联合线性证书

对所有整数 \(0\le r\le d\le8\)，令

\[
f=r(2r-d)_+,\qquad g=(d-r)(2r-d+2)_+.
\]

则

\[
\boxed{11r\le f+4d+12+\mathbf1_{d=8}}
\tag{16}
\]

以及

\[
\boxed{
31r\le4f+3g+6d+39+13\mathbf1_{d=8}.
}
\tag{17}
\]

### 有限网格证书

固定 \(d\)，分别计算右侧减左侧在 \(r=0,\ldots,d\) 上的最小值。

| \(d\) | 式 (16) 最小差值 | 式 (17) 最小差值 |
|---:|---:|---:|
| 0 | 12 | 39 |
| 1 | 6 | 18 |
| 2 | 2 | 5 |
| 3 | 0 | 0 |
| 4 | 0 | 3 |
| 5 | 0 | 6 |
| 6 | 0 | 0 |
| 7 | 0 | 0 |
| 8 | 0 | 0 |

全部非负，故成立。\(\square\)

Lean 中可以直接用有限自然数类型和 `decide` 验证这两条算术引理。

---

## 推论 2.2　七度根的精确算术边界

当 \(D=7\) 时，对式 (16)、(17) 求和得到

\[
11(34+2k)
\le12k+4(m+10+k)+144,
\]

\[
31(34+2k)
\le48k+3(6k+m-17)+6(m+10+k)+468.
\]

即

\[
\boxed{190+6k\le4m,}
\tag{18}
\]

\[
\boxed{577\le9m+10k.}
\tag{19}
\]

消去 \(k\)，得到

\[
2681\le47m,
\]

故

\[
\boxed{m\ge58.}
\]

另一方面，式 (2) 给出 \(m+k\le74\)。联立式 (18)，得到

\[
\boxed{0\le k\le10.}
\tag{20}
\]

---

## 推论 2.3　八度根的精确算术边界

设

\[
P=\{x:d_x=8\},\quad q=|P|,\quad p=q-1.
\]

相邻顶点的度数和至多15。否则两个邻域预染后至多剩四点，费用至多16。

所以 \(P\) 独立。

预染 \(A,P\) 后，其余顶点度数至多7，故

\[
17\le3(20-8-q).
\]

因此 \(q\le6\)，即 \(p\le5\)。

对式 (16)、(17) 求和得到

\[
\boxed{206+7k\le4m+p,}
\tag{21}
\]

\[
\boxed{622\le9m+9k+13p.}
\tag{22}
\]

由残余度数上界又有

\[
\boxed{m+k\le68+p.}
\tag{23}
\]

所以

\[
622\le612+22p.
\]

立即推出

\[
\boxed{p\ge1.}
\tag{24}
\]

这意味着**只有一个八度点的整个分支已经闭合**。

进一步，利用 \(p\le5\) 消元可得

\[
\boxed{58\le m,\qquad 0\le k\le8.}
\tag{25}
\]

具体地，

\[
557\le9(m+k),\qquad201+7k\le4m,
\]

因此

\[
5708\le99m.
\]

再将式 (23) 代入式 (21)，得到

\[
11k\le66+5p\le91.
\]

---

## 推论 2.4　一般独立集的额外限制

取任意独立集 \(X\)，令 \(s=|X|\)，残余集为 \(V\setminus X\)，其边数为 \(17+k\)。记残余八度点数为 \(p'\)。

同样的翻转证明给出

\[
\sum f\le(20-s)k,\qquad
\sum g\le(s-1)k+m-17.
\]

代入联合不等式得到

\[
223+39s\le(21-s)k+9m+13p'.
\tag{26}
\]

同时

\[
m+17+k\le7(20-s)+p'.
\]

当 \(D=7,s=9\) 时，有 \(m+k\le60\)，且 \(m\ge58\)，故 \(k\le2\)。于是

\[
574\le9(m+k)+3k\le546,
\]

矛盾。

当 \(D=8,s=10\) 时，有 \(m+k\le59\)，故 \(k\le1\)。于是

\[
613\le9(m+k)+2k+13p'\le611,
\]

矛盾。

因此反例还必须满足

\[
\boxed{
D=7\Rightarrow\alpha(G)\le8,\qquad
D=8\Rightarrow\alpha(G)\le9.
}
\]

后面的证明甚至不需要完整使用这一加强。

---

# 三、统一的有限算术归约

本节将一个根的全部信息压缩为一个整数多重集

\[
Z_v=\{\!\{(d_x,r_x):x\in R_v\}\!\}.
\]

它不记录任何邻接矩阵。

## 引理 3.1　局部加权 Ramsey 限制

令

\[
W=\sum_Rw_x,\qquad (C_0,C_1,C_2,C_3)=(0,2,5,8).
\]

若 \(k\le3\)，则

\[
W\le C_k.
\tag{27}
\]

对任意 \(x\in R\)，若 \(k-w_x\le3\)，则

\[
\boxed{W-w_x-k\le C_{k-w_x}.}
\tag{28}
\]

此外，

\[
\boxed{|\{x:2w_x>k\}|\le2.}
\tag{29}
\]

**证明。**

将每个点替换成 \(w_x\) 个相互独立的副本，原来相邻的两组副本之间完全连接。得到的图仍然无三角形，独立数至多 \(k\)。

利用

\[
R(3,2)\le3,\quad R(3,3)\le6,\quad R(3,4)\le9
\]

即得式 (27)。

其中 \(R(3,3)\le6\) 可由任取一点、考察其邻居或非邻居证明。

对于 \(R(3,4)\le9\)，若有度数至少4的点，则其邻域给出独立四元组。若有度数至多2的点，则其至少六个非邻居包含独立三元组。否则九点全部三正则，违反握手定理。

再固定 \(x\)。其邻域权重至多 \(k\)。其非邻居中的独立集权重至多 \(k-w_x\)。对非邻居使用相同的副本论证，得到式 (28)。

满足 \(2w_x>k\) 的顶点两两必须相邻，故最多两个。\(\square\)

---

## 引理 3.2　可用邻居权重限制

对每个 \(x\in R\)，定义

\[
J_x=\{y\in R\setminus\{x\}:
r_y>0,\ c_x+c_y\le D,\ 
(d_x,d_y)\ne(8,8)\}.
\]

则

\[
|J_x|\ge r_x,
\]

且 \(J_x\) 中最小的 \(r_x\) 个权重之和至多 \(k\)。

**证明。** 真实邻域满足

\[
N_R(x)\subseteq J_x.
\]

而 \(N_R(x)\) 独立，权重和至多 \(k\)。\(\square\)

该限制只比较整数权重，没有搜索任何邻接关系。

---

## 引理 3.3　七度根的贪心加强

当 \(D=7\) 时，定义

\[
b=(m-59-k)_+.
\]

则 \(A\) 中至少有 \(b\) 个七度点。

进一步，

\[
\boxed{c_x\ge\min(b,2)\quad(x\in R),}
\tag{30}
\]

\[
\boxed{
\sum_R(b-c_x)_+(3-r_x)_+\le b.
}
\tag{31}
\]

**证明。**

由式 (3)，若 \(A\) 中有 \(b'\) 个七度点，则

\[
m-17-k\le42+b'.
\]

故 \(b'\ge b\)。任选其中 \(b\) 个构成 \(A'\)。

对每个 \(a\in A'\)，预染 \(N(v),N(a)\)，剩余六点，每点费用至多3。

如果某个剩余点 \(x\) 满足 \(c_x\le1\)，先给它着色便可使总费用至多

\[
1+5\cdot3=16.
\]

故 \(c_x\le1\) 时，\(x\) 必须邻接 \(A'\) 中全部顶点，得到式 (30)。

另外，每个剩余点的费用至多 \(\min(3,r_x)\)，总节省量至多1。

一个点 \(x\in R\) 至少在 \(b-c_x\) 个这样的剩余集合中出现。对全部 \(a\in A'\) 求和即得式 (31)。\(\square\)

---

## 有限算术表 A

对所有满足以下条件的整数多重集进行检查：

- 式 (1)–(3)、(5)、(7)；
- 式 (13)、(15)–(25) 中适用的限制；
- 式 (27)–(31)；
- 引理 3.2；
- 八度点的总翻转权重至多 \(k\)。

得到下表。

| \(D\) | \(p\) | 保留的 \((m,k,Z_v)\) 数 | 八度点最小残余度 |
|---:|---:|---:|---:|
| 7 | 0 | 171 | — |
| 8 | 1 | 3 | 4 |
| 8 | 2 | 8 | 3 |
| 8 | 3 | 63 | 3 |
| 8 | 4 | 317 | 3 |
| 8 | 5 | 1023 | 3 |

完整的有限递归及复算代码见第六节。

这里最重要的八度结论是

\[
\boxed{
h,v\in P,\ h\ne v
\Longrightarrow
|N(h)\cap N(v)|\le5.
}
\tag{32}
\]

因为每个八度点在另一个八度根的残余图中的度数至少为3。

---

# 四、完整闭合 \(D=7,\ \delta\le6\)

## 定理 4

任意20点无三角形简单图，若

\[
D=7,\qquad\delta\le6,
\]

则 \(\mathrm{HasCut}(G,16)\)。

以下继续反设存在反例。

---

## 引理 4.1　最优选根

设

\[
P_7=\{x:d_x=7\},\qquad q=|P_7|,
\]

定义度数缺额

\[
t_x=7-d_x.
\]

则

\[
\sum_Vt_x=140-2m,
\qquad
q\ge2m-120.
\]

对每个七度根定义

\[
L_v=\sum_{a\sim v}t_a=66+k_v-m.
\]

在全部七度根中，选择 \(L_v\) 最小者。

则

\[
\boxed{
q(66+k_v-m)
\le6(140-2m)-2(120+q-2m).
}
\tag{33}
\]

**证明。**

双计数得到

\[
\begin{aligned}
q\min_{v\in P_7}L_v
&\le\sum_{v\in P_7}L_v\\
&=\sum_{x\notin P_7}t_x|N(x)\cap P_7|\\
&\le\sum_{x\notin P_7}t_x(7-t_x).
\end{aligned}
\]

对每个正整数 \(t\)，

\[
t(7-t)\le6t-2(t-1),
\]

因为差值为 \((t-1)(t-2)\ge0\)。

求和得到式 (33)。\(\square\)

对于任意七度根，若 \(R\) 中恰有 \(j\) 个七度点，则 \(A\) 中非七度点数是

\[
a=8-q+j.
\]

所以还必须满足

\[
\boxed{0\le a\le7,\qquad a\le66+k-m\le7a.}
\tag{34}
\]

---

## 引理 4.2　最后七类根参数

将式 (33)、(34) 加入算术表 A 的七度候选，得到：

| \(m\) | \(q\) | 任意根候选数 | 最优根候选数 | 七度点最大共邻点数 | 共邻点数为5的七度点最多个数 |
|---:|---:|---:|---:|---:|---:|
| 67 | 14 | 18 | 1 | 5 | 1 |
| 67 | 15 | 19 | 1 | 5 | 1 |
| 68 | 16 | 17 | 3 | 5 | 2 |
| 69 | 18 | 9 | 3 | 4 | 0 |

其他 \((m,q)\) 全部没有最优根候选。

最后两列来自**任意七度根**的候选，未要求该根满足式 (33)。

特别地，最优根全部满足

\[
\boxed{k=3.}
\tag{35}
\]

将残余类型改写为 \((d,c)\)，记

\[
H=\{x\in R:d_x=7,\ c_x=4\}.
\]

全部最优根候选如下。上标表示重数。

| 编号 | \(m\) | 七度点的 \(c\) 分布 | 六度点的 \(c\) 分布 |
|---|---:|---|---|
| A | 67 | \(4^6,2^2\) | \(3^4\) |
| B | 68 | \(4^5,3^3,2^1\) | \(4^1,3^2\) |
| C | 68 | \(4^4,3^5\) | \(4^2,2^1\) |
| D | 68 | \(4^6,3^3\) | \(4^1,2^2\) |
| E | 69 | \(4^6,3^3,2^1\) | \(4^1,3^1\) |
| F | 69 | \(4^4,3^6\) | \(4^2\) |
| G | 69 | \(4^6,3^4\) | \(4^1,2^1\) |

其中 A 同时覆盖 \(q=14,15\)。

以下用一个统一的共邻点计数排除七类。

---

## 引理 4.3　共邻点容量

记

\[
h=|H|,\qquad U_i=\{x\in R:c_x=i\},
\]

以及

\[
M=
\begin{cases}
1&m=67,\\
2&m=68,\\
0&m=69.
\end{cases}
\]

则

\[
\boxed{e(H,U_3)\le |U_3|+\lfloor hM/2\rfloor.}
\tag{36}
\]

**证明。**

任取 \(x\in U_3\)。若 \(y\in H\cap N(x)\)，则

\[
|N_A(x)|=3,\qquad |N_A(y)|=4.
\]

由无三角形性，两者不相交，所以

\[
N_A(y)=A\setminus N_A(x).
\]

因此 \(x\) 的任意两个 \(H\) 邻居 \(y,z\) 在 \(A\) 内有四个共同邻居，加上 \(x\)，总共至少五个共同邻居。

由引理 4.2，它们恰好有五个共同邻居。

同一对 \(y,z\) 不可能共同邻接两个不同的 \(U_3\) 顶点，否则共邻点数至少为6。

令

\[
s_x=|N(x)\cap H|.
\]

对每个 \(y\in H\)，至多有 \(M\) 个其他七度点和它有五个共同邻居。这里使用了以 \(y\) 为根的换根结论。

因此

\[
\sum_{x\in U_3}\binom{s_x}{2}
\le\lfloor hM/2\rfloor.
\]

再用整数不等式

\[
s_x\le1+\binom{s_x}{2}
\]

求和，即得式 (36)。\(\square\)

另一方面，\(H\) 中每个点残余度恰为3。

所有 \(c\ge4\) 的顶点构成独立集，而最后七类只有 \(c=2,3,4\)。

故

\[
\boxed{3h=e(H,U_2)+e(H,U_3).}
\tag{37}
\]

---

## 引理 4.4　排除全部七类

下面先建立 \(e(H,U_2)\) 的上界。

### 类型 A、D

两个 \(U_2\) 顶点的权重分别是

- A 中为 \(3,3\)；
- D 中为 \(2,2\)。

由于 \(k=3\)，两点必须相邻。

它们不能有共同的 \(H\) 邻居，因此

\[
e(H,U_2)\le h.
\]

### 类型 B、E

唯一的 \(U_2\) 顶点 \(x\) 是七度点，权重为3，残余度为5。

三个七度的 \(U_3\) 顶点权重均为1，必须全部邻接 \(x\)，否则产生权重4的独立集。

所以

\[
e(H,U_2)\le5-3=2.
\]

### 类型 C

唯一的 \(U_2\) 顶点 \(x\) 是六度点，权重为2，残余度为4。

五个七度的 \(U_3\) 顶点权重均为1。

其中与 \(x\) 不相邻的顶点必须两两相邻，否则可以与 \(x\) 组成权重4的独立集。

无三角形性保证这样的顶点至多两个。因此 \(x\) 至少邻接三个 \(U_3\) 顶点，故

\[
e(H,U_2)\le1.
\]

### 类型 F、G

F 没有 \(U_2\) 顶点。

G 中唯一的 \(U_2\) 顶点残余度为4，直接得到

\[
e(H,U_2)\le4.
\]

### 最终矛盾表

结合式 (36)、(37)：

| 类型 | \(3h\) | \(e(H,U_2)\) 上界 | \(e(H,U_3)\) 上界 | 矛盾 |
|---|---:|---:|---:|---|
| A | 18 | 6 | \(4+3=7\) | \(18\le13\) |
| B | 15 | 2 | \(5+5=10\) | \(15\le12\) |
| C | 12 | 1 | \(5+4=9\) | \(12\le10\) |
| D | 18 | 6 | \(3+6=9\) | \(18\le15\) |
| E | 18 | 2 | 4 | \(18\le6\) |
| F | 12 | 0 | 6 | \(12\le6\) |
| G | 18 | 4 | 4 | \(18\le8\) |

全部矛盾。

由此得到

\[
\boxed{
D=7,\quad\delta\le6
\Longrightarrow\mathrm{HasCut}(G,16).
}
\qquad\square
\]

**七度非正则分支完整闭合。**

---

# 五、完整闭合 \(D=8,\ \delta\le6\)

## 定理 5

任意20点无三角形简单图，若

\[
D=8,\qquad\delta\le6,
\]

则 \(\mathrm{HasCut}(G,16)\)。

记

\[
P=\{x:d_x=8\},\qquad q=|P|=p+1.
\]

已经证明

\[
2\le q\le6.
\]

由于至少有一个度数至多6的点，

\[
2m\le140+q-1\le145,
\]

故 \(m\le72\)。

对每个八度根 \(v\)，记

\[
H=P\setminus\{v\},\qquad L=R\setminus H.
\]

于是

\[
|H|=p,\qquad |L|=11-p.
\]

---

## 引理 5.1　八度—七度边的平衡结构

设 \(a\) 是七度点且邻接八度点 \(v\)。

令

\[
T=V\setminus(N(v)\cup N(a)).
\]

则 \(|T|=5\)。

**至少存在两个八度点 \(y\in T\)，同时满足**

\[
\boxed{
|N(y)\cap N(v)|=|N(y)\cap N(a)|=4.
}
\tag{38}
\]

称满足式 (38) 的顶点为该边的平衡点。

**证明。**

预染两个邻域，随后首先着色 \(T\) 中全部八度点。

八度点相互独立，因此可以分别选择最优颜色。

对八度点 \(y\in T\)，其代价为

\[
\min\{|N(y)\cap N(v)|,\ |N(y)\cap N(a)|\}.
\]

只有当两个数均为4时，费用才可能为4。

其他八度点费用至多3，所有七度以下顶点费用也至多3。

如果平衡点不足两个，总代价至多

\[
4+4\cdot3=16,
\]

矛盾。\(\square\)

注意每个平衡点满足

\[
N(y)\subseteq N(v)\cup N(a).
\]

---

## 引理 5.2　每个七度点至多邻接一个八度点

这是八度分支最关键的新结构引理。

\[
\boxed{
d_a=7\Longrightarrow |N(a)\cap P|\le1.
}
\tag{39}
\]

**证明。**

反设存在七度点 \(a\)，令

\[
X=N(a)\cap P,\qquad b=|X|\ge2,
\]

\[
Y=P\setminus X.
\]

任取 \(v\in X\)。

由引理 5.1，至少有两个八度点属于 \(Y\)，因此

\[
q-b\ge2.
\tag{40}
\]

另取 \(h\in X\setminus\{v\}\)。

由于 \(N(a)\) 独立，且 \(P\) 独立，\(h\) 在 \(R_v\) 中的邻居全部属于

\[
T\setminus P,\qquad
T=V\setminus(N(v)\cup N(a)).
\]

该集合大小为

\[
5-(q-b).
\]

而式 (32) 保证 \(r_h\ge3\)，故

\[
3\le5-q+b.
\]

结合式 (40)，得到

\[
\boxed{q-b=2.}
\]

写 \(Y=\{y,z\}\)。

对每个 \(v\in X\)，恰好只有 \(y,z\) 两个八度点位于相应的 \(T\) 中，因此它们都必须是平衡点。

于是

\[
|N(y)\cap N(a)|=|N(z)\cap N(a)|=4.
\]

并且

\[
C_y=N(y)\setminus N(a),
\qquad
C_z=N(z)\setminus N(a)
\]

均有四个顶点，且对所有 \(v\in X\) 都有

\[
C_y,C_z\subseteq N(v).
\]

任取不同的 \(v,h\in X\)。

由于 \(a\) 是它们的共同邻居，且 \(a\notin C_y\cup C_z\)，有

\[
1+|C_y\cup C_z|
\le|N(v)\cap N(h)|\le5.
\]

故两个四点集合必须相同：

\[
C_y=C_z.
\]

另一方面，\(N(y)\cap N(a)\) 和 \(N(z)\cap N(a)\) 都只能位于 \(N(a)\setminus X\) 中。

这个集合大小为 \(7-b\)，因此

\[
|N(y)\cap N(z)\cap N(a)|
\ge8-(7-b)=1+b\ge3.
\]

连同公共的四点集合 \(C_y=C_z\)，得到

\[
|N(y)\cap N(z)|\ge4+3=7.
\]

违反式 (32)。\(\square\)

---

## 引理 5.3　平衡点至多拥有两个七度邻居

对 \(v\in P\)，记

\[
u_v=|N(v)\cap P_7|.
\]

若 \(a\) 是 \(v\) 的七度邻居，则在该边至少两个平衡点 \(y,z\) 中，二者均满足

\[
\boxed{u_y,u_z\le2.}
\tag{41}
\]

**证明。**

由式 (39)，七度点不能同时邻接两个八度点。

平衡点 \(y\) 的四个 \(N(v)\) 内邻居均不是七度点。因此它的全部七度邻居都属于

\[
B=N(a)\setminus\{v\},
\qquad |B|=6.
\]

同样结论适用于 \(z\)。

两个集合

\[
N(y)\cap B,\qquad N(z)\cap B
\]

各有四个顶点，且其交集不包含七度点。

所以第二个集合在第一个集合之外至少有 \(u_z\) 个点。于是

\[
4+u_z\le6.
\]

交换 \(y,z\) 即得结论。\(\square\)

---

## 引理 5.4　全局七度点计数

设

\[
n=|P_7|,\qquad
U=\{\!\{u_v:v\in P\}\!\},\qquad
s=\sum_{v\in P}u_v.
\]

则

\[
\boxed{
\max(0,2m-120-2q)\le n\le20-q,\qquad s\le n.
}
\tag{42}
\]

其中第一项来自

\[
2m\le8q+7n+6(20-q-n),
\]

第二项来自式 (39)。

由于 \(P\) 独立，割 \(P\mid V\setminus P\) 的代价为

\[
m-8q=17+K,\qquad K=m-17-8q.
\]

因此

\[
K\ge0.
\]

固定一个八度点 \(v\)。它的 \(u_v\) 个七度邻居构成独立集，且每个点恰有一个八度邻居。因此从上述割同时翻转这些点，每点收益为5。

故

\[
\boxed{5u_v\le K.}
\tag{43}
\]

此外，恰有 \(n-s\) 个七度点没有八度邻居。

令

\[
j=\min(n-s,4).
\]

任选其中 \(j\) 个组成集合 \(J\)。

同时翻转它们，收益为

\[
7j-2e(J).
\]

由 Mantel 上界 \(e(J)\le\lfloor j^2/4\rfloor\)，得到

\[
\boxed{7j-\lfloor j^2/2\rfloor\le K.}
\tag{44}
\]

这里也可以只检查 \(j=0,1,2,3,4\) 的五个整数情形。

---

## 引理 5.5　八度根的局部一致性

固定八度根 \(v\)，记 \(u=u_v\)，并令

\[
\mathcal H=\{\!\{r_h:h\in H\}\!\}.
\]

必须满足

\[
\boxed{u=n-|\{x\in L:d_x=7\}|.}
\tag{45}
\]

对任意 \(h\in H\)，\(v\) 的七度邻居都不能邻接 \(h\)，所以

\[
\boxed{u\le\min\mathcal H.}
\tag{46}
\]

由根的缺额恒等式

\[
\sum_{a\sim v}(7-d_a)=73+k-m
\]

得到

\[
\boxed{8-u\le73+k-m.}
\tag{47}
\]

若 \(u>0\)，则引理 5.1 保证

\[
\boxed{|\{h\in H:r_h=4\}|\ge2.}
\tag{48}
\]

另外，预染 \(A,P\) 后只剩 \(L\)，贪心给出

\[
\boxed{
17\le\sum_{x\in L}\min(3,r_x,\lfloor d_x/2\rfloor).
}
\tag{49}
\]

最后，由式 (39)，\(L\) 内恰有 \(s-u\) 个七度点邻接某个八度点，其余低度点至多有 \(\min(p,r_x)\) 个八度邻居。

故

\[
\boxed{
\sum_{h\in H}r_h
\le s-u+\sum_{\substack{x\in L\\d_x<7}}\min(p,r_x).
}
\tag{50}
\]

上述结论全由计数得到。

---

## 引理 5.6　七度邻居提供的六点约束

若 \(u>0\)，固定一个七度邻居 \(a\in N(v)\)。

由式 (39)，

\[
B=N(a)\setminus\{v\}\subseteq L,\qquad |B|=6.
\]

令

\[
T=L\setminus B,\qquad |T|=5-p.
\]

以下所有条件必须同时成立。

### ① 两步翻转

由式 (6)，

\[
\boxed{
\sum_{x\in B}(2r_x-d_x+2)_+\le k+7.
}
\tag{51}
\]

### ② 边锚定贪心

先预染 \(N(v),N(a)\)，再首先着色 \(H\)。

每个 \(h\in H\) 的费用至多为 \(\min(r_h,8-r_h)\)。

剩余 \(T\) 中各点费用至多为 \(\min(3,r_x)\)。

所以

\[
\boxed{
17\le\sum_{h\in H}\min(r_h,8-r_h)
+\sum_{x\in T}\min(3,r_x).
}
\tag{52}
\]

### ③ 七度点的残余度限制

若 \(x\in B\) 为七度点，因 \(B\) 独立，且 \(x\) 至多邻接一个八度点，故

\[
\boxed{r_x\le1+|T|=6-p.}
\tag{53}
\]

### ④ 低度子图内部边数

由于 \(H\) 独立，

\[
e(L)=17+k-\sum_{h\in H}r_h.
\]

每个七度的 \(B\) 顶点至少有 \(r_x-1\) 个邻居位于 \(T\)。

故

\[
\boxed{
\sum_{\substack{x\in B\\d_x=7}}(r_x-1)\le e(L).
}
\tag{54}
\]

另一方面，\(B\) 独立，故每条 \(L\) 内部边至少有一个端点位于 \(T\)。

记 \(b_7=|B\cap P_7|\)，则 \(T\) 中至少有

\[
(s-u-b_7)_+
\]

个七度点具有八度邻居。

这些边不属于 \(G[L]\)。因此

\[
\boxed{
e(L)\le\sum_{x\in T}r_x-(s-u-b_7)_+.
}
\tag{55}
\]

### ⑤ 达到上界的七度点

令

\[
F=\{x\in B:d_x=7,\ r_x=6-p\},
\qquad f_0=|F|.
\]

由式 (53) 的等号条件，\(F\) 中每个顶点必须恰好邻接一个八度点，并邻接全部 \(T\) 顶点。

所以

\[
\boxed{
f_0\le s-u,\qquad r_x\ge f_0\quad(x\in T).
}
\tag{56}
\]

若 \(x\in T\) 为七度点且 \(r_x=f_0\)，其残余邻居已经全部属于 \(F\)，因而没有八度邻居。

因此

\[
\boxed{
s-u\le
|L\cap P_7|-|\{x\in T:d_x=7,\ r_x=f_0\}|.
}
\tag{57}
\]

引理得证。\(\square\)

---

## 引理 5.7　唯一剩余整数构型

对算术表 A 的八度候选加入上述约束：

1. 式 (42)–(44) 的全局计数；
2. 式 (45)–(50) 的局部一致性；
3. 每个有七度邻居的八度点必须具有两个满足式 (41) 的其他八度点；
4. 当 \(u>0\) 时，存在一个六元素类型子多重集满足式 (51)–(57)；
5. 对 \(U\) 中的每一种 \(u\)，必须存在相应的根参数。

完整有限检查产生如下结果。

| \(p\) | \(q\) | 初步候选数 | 最终全局整数构型 |
|---:|---:|---:|---:|
| 1 | 2 | 3 | 0 |
| 2 | 3 | 8 | 0 |
| 3 | 4 | 63 | **1** |
| 4 | 5 | 317 | 0 |
| 5 | 6 | 1023 | 0 |

唯一剩余构型是

\[
\boxed{
q=4,\quad m=67,\quad n=7,\quad U=(0,0,3,3).
}
\tag{58}
\]

它允许的八度根类型恰有两种：

| 根的七度邻居数 \(u\) | \(k\) | 其余三个八度点的残余度 |
|---:|---:|---|
| 0 | 3 | \(3,3,3\) |
| 3 | 0 | \(3,4,4\) |

---

## 引理 5.8　共邻点对称性排除最后构型

取两个 \(u=0\) 的八度点 \(v_1,v_2\)，另两个 \(u=3\) 的八度点 \(v_3,v_4\)。

以 \(v_1,v_2\) 中任意一个为根，其他八度点残余度全部为3。

由于八度点之间不相邻，

\[
r_x^{(v)}=8-|N(x)\cap N(v)|.
\]

因此残余度具有对称性

\[
\boxed{r_x^{(v)}=r_v^{(x)}\qquad(v,x\in P,\ v\ne x).}
\tag{59}
\]

于是以 \(v_3\) 为根时，

\[
r_{v_1}^{(v_3)}=r_{v_2}^{(v_3)}=3.
\]

但引理 5.7 表明，\(u=3\) 的八度根只有一个其他八度点的残余度可以等于3。

矛盾。\(\square\)

因此

\[
\boxed{
D=8,\quad\delta\le6
\Longrightarrow\mathrm{HasCut}(G,16).
}
\]

**八度非正则分支完整闭合。**

---

# 六、完整整数算术复算程序

下面的程序是上述三个候选表的可执行证书。

它只处理：

- \((d,r)\) 整数类型的重数；
- 总度数、总残余度、翻转费用；
- 七度邻居数量；
- 六元素类型子多重集。

没有生成顶点之间的边，没有搜索邻接矩阵，也没有使用任何外部数学求解器。

### 完备性说明

`gen` 按固定次序生成类型多重集。每次选择一个类型，扣除它贡献的度数、残余度、\(f,g\) 和八度点数量。

递归参数分别为

\[
(n,h,s,y,F,G,i),
\]

其中前六项是剩余点数、八度点数、度数和、残余度和、两种翻转预算，最后一项保证多重集按固定次序生成。

剪枝仅使用非负性、残余度上界、度数上界及已经证明的式 (16)、(17)。

因此任何满足必要条件的真实根类型都不会被递归遗漏。对剩余点数归纳即可证明这一性质。

以下为本次实际复算使用的代码，按顺序合并运行即可。

## 6.1 通用候选生成器

```python
from itertools import combinations, combinations_with_replacement as rep


def rows(D, p):
    t = 19 - D

    def gen(n, h, s, y, F, G, i):
        if min(h, n-h, s, y, F, G) < 0 or y > 6*n:
            return

        if 11*y > F + 4*s + 12*n + h:
            return

        if 31*y > 4*F + 3*G + 6*s + 39*n + 13*h:
            return

        if n == 0:
            if s == 0:
                yield ()
            return

        for j in range(i, len(types)):
            d, r = types[j]

            if n*d < s:
                break
            if d == 8 and not h:
                continue
            if d < 8 and h:
                break

            f = r * max(0, 2*r-d)
            g = (d-r) * max(0, 2*r-d+2)

            for tail in gen(
                n-1, h-(d == 8), s-d, y-r, F-f, G-g, j
            ):
                yield ((d, r),) + tail

    for k in range(11):
        types = [
            (d, r)
            for d in range(D, -1, -1)
            for r in range(min(6, d)+1)
            if 2*r-d <= k
        ]

        for m in range(58, 70 if D == 7 else 73):
            if m > 17+k+7*D:
                continue

            for z in gen(
                t, p, m+17+k-D, 34+2*k,
                t*k, (D-1)*k+m-17, 0
            ):
                if ok(D, k, m, z):
                    yield m, k, z


def ok(D, k, m, z):
    w = [max(0, 2*r-d) for d, r in z]
    W = sum(w)
    C = [0, 2, 5, 8]

    if k <= 3 and W > C[k]:
        return False

    if any(k-x <= 3 and W-x-k > C[k-x] for x in w):
        return False

    if sum(2*x > k for x in w) > 2:
        return False

    if sum(x for x, (d, r) in zip(w, z) if d == 8) > k:
        return False

    if sum(r for d, r in z if 2*(d-r) > D) > 17+k:
        return False

    if D == 7:
        b = max(0, m-59-k)

        if any(d-r < min(b, 2) for d, r in z):
            return False

        if sum(
            max(0, b-d+r)*max(0, 3-r)
            for d, r in z
        ) > b:
            return False

    for i, (d, r) in enumerate(z):
        Y = sorted(
            w[j]
            for j, (e, s) in enumerate(z)
            if j != i and s > 0
            and d-r+e-s <= D
            and min(d, e) < 8
        )

        if len(Y) < r or sum(Y[:r]) > k:
            return False

    return True
```

## 6.2 七度分支复算

```python
L7 = list(rows(7, 0))
print("D7", len(L7))

for m in range(58, 70):
    for q in range(max(1, 2*m-120), 20):
        S = []
        M = []

        for mm, k, z in L7:
            a = 8-q+sum(d == 7 for d, r in z)

            if mm != m or not 0 <= a <= 7:
                continue

            if not a <= 66+k-m <= 7*a:
                continue

            S.append(z)

            if q*(66+k-m) <= 6*(140-2*m)-2*(120+q-2*m):
                M.append((k, z))

        if M:
            print(
                m, q, len(S), len(M),
                max(d-r for z in S for d, r in z if d == 7),
                max(z.count((7, 2)) for z in S)
            )

            for k, z in M:
                print(k, z)
```

实际复算的计数输出为

```text
D7 171
67 14 18 1 5 1
67 15 19 1 5 1
68 16 17 3 5 2
69 18 9 3 4 0
```

类型输出正好是引理 4.2 的七类。

## 6.3 八度分支复算

```python
def checkB(p, k, H, L, active):
    for B in set(combinations(L, 6)):
        T = list(L)

        for x in B:
            T.remove(x)

        if sum(max(0, 2*r-d+2) for d, r in B) > k+7:
            continue

        if (
            sum(min(3, r) for d, r in T)
            + sum(min(r, 8-r) for r in H)
            < 17
        ):
            continue

        if any(r > 6-p for d, r in B if d == 7):
            continue

        eL = 17+k-sum(H)

        if sum(r-1 for d, r in B if d == 7) > eL:
            continue

        if eL > (
            sum(r for d, r in T)
            - max(0, active-sum(d == 7 for d, r in B))
        ):
            continue

        forced = sum(d == 7 and r == 6-p for d, r in B)

        if any(r < forced for d, r in T):
            continue

        if forced > active:
            continue

        if active > (
            sum(d == 7 for d, r in L)
            - sum(d == 7 and r == forced for d, r in T)
        ):
            continue

        return True

    return False


def verify8(p, candidates):
    q = p+1

    for m in sorted(set(m for m, k, z in candidates)):
        K = m-17-8*q

        if K < 0:
            continue

        for n in range(max(0, 2*m-120-2*q), 21-q):
            S = []

            for mm, k, z in candidates:
                if mm != m:
                    continue

                H = [r for d, r in z if d == 8]
                L = [(d, r) for d, r in z if d < 8]
                u = n-sum(d == 7 for d, r in L)

                if u < 0 or u > min(H):
                    continue

                if 8-u > 73+k-m:
                    continue

                if u > 0 and H.count(4) < 2:
                    continue

                if 5*u > K:
                    continue

                if sum(min(r, 3, d//2) for d, r in L) < 17:
                    continue

                S.append((u, k, H, L))

            for U in rep(sorted(set(u for u, k, H, L in S)), q):
                if sum(U) > n:
                    continue

                t = min(n-sum(U), 4)

                if 7*t-t*t//2 > K:
                    continue

                M = []

                for u, k, H, L in S:
                    if u not in U:
                        continue

                    active = sum(U)-u

                    if sum(H) > (
                        sum(min(p, r) for d, r in L if d < 7)
                        + active
                    ):
                        continue

                    if u and sum(w <= 2 for w in U) < 2+(u <= 2):
                        continue

                    if u and not checkB(p, k, H, L, active):
                        continue

                    M.append((u, k, H, L))

                if set(U) <= set(u for u, k, H, L in M):
                    print(
                        p, m, n, U, len(M),
                        sorted(set(
                            (u, k, tuple(H))
                            for u, k, H, L in M
                        ))
                    )


for p in range(1, 6):
    candidates = list(rows(8, p))

    print(
        p,
        len(candidates),
        min(
            r for m, k, z in candidates
            for d, r in z if d == 8
        )
    )

    verify8(p, candidates)
```

复算结果为

```text
1 3 4
2 8 3
3 63 3
3 67 7 (0, 0, 3, 3) 2
    [(0, 3, (3, 3, 3)), (3, 0, (3, 4, 4))]
4 317 3
5 1023 3
```

唯一剩余构型由引理 5.8 排除。

两套分别实现的整数递归检查产生了相同结论。整个检查不依赖浮点运算或第三方库。

---

# 七、DeepSeek Window 3、4 独立交叉验证

我直接读取了 `docs/n4_targeted_report.md` 中公开的四份完整边表，重新构造样本并检查了无三角形性、根计数、单步翻转、两步翻转及式 (8) 的实际割代价。

## 7.1 联合翻转验证

| 样本 | 根 | \(m\) | \(k\) | \(\sum f\) | 允许上界 | \(\sum g\) | 允许上界 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3-1 | 17 | 66 | 6 | 40 | 72 | **102** | 85 |
| 3-2 | 11 | 69 | 5 | 32 | 60 | **88** | 82 |
| 4-1 | 11 | 62 | 5 | 48 | 55 | **98** | 80 |
| 4-2 | 11 | 62 | 5 | 48 | 55 | **98** | 80 |

四张图全部通过指定根的单步平均翻转约束，但全部违反两步翻转约束。

尤其是窗口3的第一张图，两步翻转不等式直接产生

\[
102\le85,
\]

整整相差17。

## 7.2 实际构造割

对式 (6) 选取收益最大的邻居 \(a\)，再使用式 (8) 优化整个根邻域的颜色。

| 样本 | \(a\) | 两步翻转后同色边数 | 多点两步翻转后同色边数 |
|---|---:|---:|---:|
| 3-1 | 19 | 13 | **3** |
| 3-2 | 19 | 15 | **6** |
| 4-1 | 18 | 13 | **9** |
| 4-2 | 18 | 13 | **9** |

这些数字是直接对构造出的染色逐边计数得到的。

## 7.3 边锚定验证

甚至不需要计算 \(T\) 的精确最大割。

任选 \(x\in T\)，将 \(x\) 与其余顶点分开，便有

\[
\operatorname{MaxCut}(G[T])\ge d_T(x).
\]

四份样本分别存在以下违反式 (12) 的见证：

| 样本 | 锚定边 | \(x\) | \(2d_T(x)-k_u-k_v\) |
|---|---|---:|---:|
| 3-1 | \((18,19)\) | 6 | 5 |
| 3-2 | \((16,17)\) | 13 | 2 |
| 4-1 | \((9,13)\) | 3 | 3 |
| 4-2 | \((3,18)\) | 9 | 3 |

全部严格大于零。

报告中窗口4的11张单步翻转存活图均只有一个八度点，因此仅凭式 (24) 就已经全部排除。其中报告表格显示的 \(k\) 实际包括4和5两种。

其余未公开完整边表的样本，我没有声称逐图独立复算。上述普遍证明不依赖实验样本的覆盖率。

---

# 八、Lean 4 形式化建议

建议将证明拆成以下模块。

| 模块 | 核心内容 |
|---|---|
| `TwoStepFlip.lean` | 式 (6)–(8) |
| `GreedyRefined.lean` | 式 (9)–(12) |
| `WeightedRamsey.lean` | 引理 3.1 |
| `FlipArithmeticN4.lean` | 两条联合点态不等式及消元 |
| `RootProfileN4.lean` | 整数类型多重集、候选生成完备性 |
| `CaseN4Seven.lean` | 最优选根及共邻点容量 |
| `CaseN4Eight.lean` | 平衡点、七度点唯一八度邻居、换根 |
| `CaseN4.lean` | 合并全部最大度分支 |

形式化时最值得优先处理的是三个纯结构引理：

```lean
seven_codegree_capacity
eight_seven_edge_balanced
seven_has_at_most_one_eight_neighbor
```

有限参数检查则建议使用 Lean 内部定义的递归函数，证明生成器完备性，再通过内核可验证的计算归约检查候选表。

这样可以维持项目原有的 TCB-0 目标。Python 只承担发现和复核算术证书的工作。

---

# 九、最终结论

结合此前证明，当前纸面状态为：

| 最大度分支 | 状态 |
|---|---|
| \(D\le5\) | ✅ Stage 1 |
| \(D=6\) | ✅ Stage 2A |
| \(D=7,\delta=7\) | ✅ Stage 1 |
| \(D=7,\delta\le6\) | ✅ **Stage 2B** |
| \(D=8,\delta\ge7\) | ✅ Stage 1 |
| \(D=8,\delta\le6\) | ✅ **Stage 2B** |
| \(D=9\) | ✅ Stage 2A |
| \(D=10\) | ✅ Stage 1 |
| \(D\ge11\) | ✅ Mantel |

因此，在此前各分支证明成立的基础上，

\[
\boxed{
\begin{gathered}
|V(G)|=20,\qquad G\text{ 为无三角形简单图}\\[2mm]
\Longrightarrow\\[2mm]
\mathrm{HasCut}(G,16).
\end{gathered}
}
\]

结合已有的平衡五圈吹大图下界，即得到

\[
\boxed{a(20)=16.}
\]

**Stage 2B 没有遗留需要 Stage 2C 攻克的数学参数窗口。**

下一阶段应转入独立数学审查和 Lean 形式化，重点复核有限参数归约的完备性。在 Lean 内核验收之前，这一结果应标记为完整纸面证明稿。