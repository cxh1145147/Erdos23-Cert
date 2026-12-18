#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Erdős Problem #23, n=4（20 顶点无三角形图）初等上界探测脚本。

仅使用 Python 标准库。核心特性：
  1. 用“按位切片 + 大整数位并行”的精确最大割计算器计算任意 N<=20 图的
     D2(G)=|E|-MaxCut(G)，并用同一组位平面快速回答约束最大割；
  2. 构造 20 顶点无三角形高难图库（C5 吹大、Andrasfai、Mycielski(Petersen)、
     Clebsch+4、Grötzsch+9、Petersen 棱柱、全部无三角形循环图、C7 吹大、
     随机极大图以及局部搜索/模拟退火样本）；
  3. 评测 14 个候选上界并对全部样本做 b(G)>=D2(G) 合法性审计；
  4. 输出中文报告 docs/n4_probe_report.md 并在终端打印摘要。

运行：
    python python/erdos23_tools/probe_n4.py
"""

from __future__ import annotations

import math
import random
import time
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# 基础图工具（邻接表用 int 位掩码：adj[v] 的第 u 位为 1 表示边 vu）
# ---------------------------------------------------------------------------

Adj = List[int]
N_TARGET = 20
TARGET_B = 16


def make_adj(n: int, edges: Iterable[Tuple[int, int]]) -> Adj:
    adj = [0] * n
    for u, v in edges:
        if u == v:
            raise ValueError(f"自环: {u}")
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError(f"顶点越界: {(u, v)}")
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def edge_list_simple(adj: Adj) -> List[Tuple[int, int]]:
    n = len(adj)
    out: List[Tuple[int, int]] = []
    for u in range(n):
        a = adj[u] & ~((1 << (u + 1)) - 1)
        while a:
            lsb = a & -a
            v = lsb.bit_length() - 1
            out.append((u, v))
            a ^= lsb
    return out


def num_edges(adj: Adj) -> int:
    return sum(a.bit_count() for a in adj) // 2


def degrees(adj: Adj) -> List[int]:
    return [a.bit_count() for a in adj]


def is_triangle_free(adj: Adj) -> bool:
    n = len(adj)
    for u in range(n):
        if adj[u] & (1 << u):
            return False
        if adj[u] >> n:
            return False
    for u, v in edge_list_simple(adj):
        if adj[u] & adj[v]:
            return False
    return True


def induced_edges(adj: Adj, mask: int) -> int:
    """诱导子图 G[mask] 的边数。"""
    total = 0
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        total += (adj[u] & mask).bit_count()
        m ^= lsb
    return total // 2


def edges_between(adj: Adj, mask_a: int, mask_b: int) -> int:
    """两个点集之间的边数（按 mask_a 侧计数）。"""
    total = 0
    m = mask_a
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        total += (adj[u] & mask_b).bit_count()
        m ^= lsb
    return total


def bits_of(mask: int) -> List[int]:
    out: List[int] = []
    while mask:
        lsb = mask & -mask
        out.append(lsb.bit_length() - 1)
        mask ^= lsb
    return out


def induced_adj(adj: Adj, keep_vertices: Sequence[int]) -> Adj:
    """取诱导子图并按 keep_vertices 顺序重新编号。"""
    k = len(keep_vertices)
    pos = {v: i for i, v in enumerate(keep_vertices)}
    new_adj = [0] * k
    for i, u in enumerate(keep_vertices):
        out = 0
        a = adj[u]
        while a:
            lsb = a & -a
            v = lsb.bit_length() - 1
            a ^= lsb
            if v in pos:
                out |= 1 << pos[v]
        new_adj[i] = out
    return new_adj


def delete_vertex(adj: Adj, v: int) -> Adj:
    keep = [u for u in range(len(adj)) if u != v]
    return induced_adj(adj, keep)


def delete_edges(adj: Adj, es: Sequence[Tuple[int, int]]) -> Adj:
    a = list(adj)
    for u, v in es:
        a[u] &= ~(1 << v)
        a[v] &= ~(1 << u)
    return a


def cut_size(adj: Adj, left_mask: int) -> int:
    """二部划分 (left_mask, V\\left_mask) 保留的跨部边数。"""
    n = len(adj)
    full = (1 << n) - 1
    left_mask &= full
    right_mask = full ^ left_mask
    if left_mask.bit_count() <= right_mask.bit_count():
        side, other = left_mask, right_mask
    else:
        side, other = right_mask, left_mask
    total = 0
    m = side
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        total += (adj[u] & other).bit_count()
        m ^= lsb
    return total


def bipart_cost(adj: Adj, left_mask: int) -> int:
    """划分 (left, V\\left) 的内部边/需删边数 e(L)+e(V\\L)。"""
    return num_edges(adj) - cut_size(adj, left_mask)


def degree_sequence_str(degs: Sequence[int]) -> str:
    return "[" + ",".join(str(d) for d in degs) + "]"


def adjacency_matrix_lines(adj: Adj) -> List[str]:
    n = len(adj)
    return [
        "".join("1" if (adj[i] >> j) & 1 else "0" for j in range(n))
        for i in range(n)
    ]


# ---------------------------------------------------------------------------
# 1. 高速精确最大割：按位切片（bit-sliced）大整数位并行
# ---------------------------------------------------------------------------
# 固定顶点 19 在右部，枚举前 19 个顶点的 2^19 个分划。
# 每个顶点 i 的“在左部”指示向量是一个 2^19 位的大整数 patterns[i]；
# 每条边的割指示向量为 patterns[u] ^ patterns[v]。
# 把这些 0/1 指示向量当作逐位并行的二进制数做位切片加法，得到 MaxCut
# 在每个分划上的取值的各个二进制位平面（planes）。
# 求最大值时从高位到低位用 bitset AND 筛选候选分划即可。

_CUT_L = 1 << 19
_CUT_ALL = 0
_CUT_PAT: List[int] = []
_CUT_NPAT: List[int] = []


def init_cut_tables() -> None:
    global _CUT_ALL, _CUT_PAT, _CUT_NPAT
    if _CUT_PAT:
        return
    L = _CUT_L
    all_ones = (1 << L) - 1
    pats: List[int] = []
    for i in range(19):
        period = 1 << (i + 1)
        block = ((1 << (1 << i)) - 1) << (1 << i)
        repunit = all_ones // ((1 << period) - 1)
        pats.append(block * repunit)
    pats.append(0)  # 顶点 19 固定右部
    _CUT_ALL = all_ones
    _CUT_PAT = pats
    _CUT_NPAT = [all_ones ^ p for p in pats]


class GraphCutEngine:
    """单张 N<=20 图的精确/约束最大割引擎。"""

    __slots__ = ("adj", "n", "m", "deg", "full", "planes", "plane_zeros")

    def __init__(self, adj: Adj) -> None:
        init_cut_tables()
        if len(adj) > 20:
            raise ValueError("GraphCutEngine 仅支持 N <= 20")
        self.adj = list(adj)
        self.n = len(adj)
        self.m = num_edges(self.adj)
        self.deg = [a.bit_count() for a in self.adj]
        self.full = (1 << self.n) - 1
        self.planes = self._build_planes()
        self.plane_zeros = [_CUT_ALL ^ p for p in self.planes]

    def _build_planes(self) -> List[int]:
        planes: List[int] = []
        n = self.n
        pat = _CUT_PAT
        for u in range(n):
            a = self.adj[u] & ~((1 << (u + 1)) - 1)
            while a:
                lsb = a & -a
                v = lsb.bit_length() - 1
                a ^= lsb
                carry = pat[u] ^ pat[v]
                k = 0
                while carry:
                    if k == len(planes):
                        planes.append(carry)
                        break
                    nxt = planes[k] & carry
                    planes[k] ^= carry
                    carry = nxt
                    k += 1
        return planes

    def _maxcut_from_candidate(self, cand: int) -> int:
        planes = self.planes
        pzeros = self.plane_zeros
        val = 0
        for b in range(len(planes) - 1, -1, -1):
            ones = cand & planes[b]
            if ones:
                cand = ones
                val |= 1 << b
            else:
                cand &= pzeros[b]
        return val

    def max_cut(self) -> int:
        if not self.planes:
            return 0
        return self._maxcut_from_candidate(_CUT_ALL)

    def exact_D2(self) -> int:
        return self.m - self.max_cut()

    def _consistent(self, left: int, right: int) -> int:
        """前 19 位中强制 left 在左、right 在右的分划位集。"""
        cand = _CUT_ALL
        x = left & ((1 << 19) - 1)
        pat = _CUT_PAT
        npat = _CUT_NPAT
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            cand &= pat[v]
            if not cand:
                return 0
            x ^= lsb
        x = right & ((1 << 19) - 1)
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            cand &= npat[v]
            if not cand:
                return 0
            x ^= lsb
        return cand

    def constrained_max_cut(self, left_mask: int, right_mask: int) -> int:
        """固定 left_mask 在左、right_mask 在右时的最大割边数。"""
        if left_mask & right_mask:
            raise ValueError("约束左右集合相交")
        if self.n <= 19:
            cand = self._consistent(left_mask, right_mask)
        else:
            b19 = 1 << 19
            has_left_19 = bool(left_mask & b19)
            has_right_19 = bool(right_mask & b19)
            if has_left_19 and has_right_19:
                raise ValueError("顶点 19 同时被约束到左右两侧")
            if has_right_19:
                cand = self._consistent(left_mask, right_mask)
            elif has_left_19:
                # 全局补色对称：把“19 在左”转为补色后的“19 在右”
                cand = self._consistent(right_mask, left_mask)
            else:
                cand = self._consistent(left_mask, right_mask) | self._consistent(
                    right_mask, left_mask
                )
        if not cand:
            return 0
        if not self.planes:
            return 0
        return self._maxcut_from_candidate(cand)

    def constrained_min_cost(self, left_mask: int, right_mask: int) -> int:
        return self.m - self.constrained_max_cut(left_mask, right_mask)


# ---------------------------------------------------------------------------
# 2. 图构造器
# ---------------------------------------------------------------------------


def cycle_blowup(cycle_len: int, parts: Sequence[int]) -> Adj:
    """奇/偶圈 C_k 的 blow-up：parts 按圈上顺序给各部大小。"""
    if len(parts) != cycle_len:
        raise ValueError("parts 长度必须等于 cycle_len")
    offsets = [0]
    for p in parts:
        offsets.append(offsets[-1] + p)
    n = offsets[-1]
    edges: List[Tuple[int, int]] = []
    for i in range(cycle_len):
        j = (i + 1) % cycle_len
        for a in range(offsets[i], offsets[i + 1]):
            for b in range(offsets[j], offsets[j + 1]):
                edges.append((a, b))
    return make_adj(n, edges)


def c5_blowup(parts: Sequence[int]) -> Adj:
    return cycle_blowup(5, parts)


def petersen_graph() -> Adj:
    edges: List[Tuple[int, int]] = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, 5 + (i + 2) % 5))
        edges.append((i, 5 + i))
    return make_adj(10, edges)


def groetzsch_graph() -> Adj:
    """Mycielski(C5)：11 顶点、20 边、无三角形、4-色。"""
    edges: List[Tuple[int, int]] = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
    for i in range(5):
        for j in ((i - 1) % 5, (i + 1) % 5):
            edges.append((5 + i, j))
    for i in range(5):
        edges.append((10, 5 + i))
    return make_adj(11, edges)


def clebsch_graph() -> Adj:
    """Clebsch 图：16 个 [5] 的偶子集，两顶点相邻当对称差大小为 4。"""
    verts = [m for m in range(32) if m.bit_count() % 2 == 0]
    edges: List[Tuple[int, int]] = []
    for i in range(16):
        for j in range(i + 1, 16):
            if (verts[i] ^ verts[j]).bit_count() == 4:
                edges.append((i, j))
    return make_adj(16, edges)


def mycielski(adj: Adj) -> Adj:
    """图的 Mycielski 构造（顶点数 2n+1）。"""
    n = len(adj)
    edges = edge_list_simple(adj)
    new_edges = list(edges)
    # 复制点 n+i 连到原图 i 的所有邻点
    for i in range(n):
        a = adj[i]
        while a:
            lsb = a & -a
            j = lsb.bit_length() - 1
            a ^= lsb
            new_edges.append((n + i, j))
    # 顶点 2n 连到所有复制点
    for i in range(n):
        new_edges.append((2 * n, n + i))
    return make_adj(2 * n + 1, new_edges)


def andrasfai7_graph() -> Adj:
    """Andrásfai 图 And(7)=Cay(Z_20,{±1,±4,±7,10})。"""
    S = {1, 19, 4, 16, 7, 13, 10}
    edges: List[Tuple[int, int]] = []
    for i in range(20):
        for j in range(i + 1, 20):
            if (j - i) % 20 in S:
                edges.append((i, j))
    return make_adj(20, edges)


def petersen_prism() -> Adj:
    """Petersen □ K_2：20 顶点 4-正则无三角形图。"""
    pet = petersen_graph()
    edges: List[Tuple[int, int]] = []
    for u, v in edge_list_simple(pet):
        edges.append((u, v))
        edges.append((u + 10, v + 10))
    for i in range(10):
        edges.append((i, i + 10))
    return make_adj(20, edges)


def circulant20_from_mask(mask: int) -> Adj:
    """Z_20 上按 10 个对称生成元选项构造 circulant/Cayley 图。"""
    opts: List[Tuple[int, ...]] = [(d, 20 - d) for d in range(1, 10)]
    opts.append((10,))
    S = set()
    for i, opt in enumerate(opts):
        if (mask >> i) & 1:
            S.update(opt)
    edges: List[Tuple[int, int]] = []
    for i in range(20):
        for s in S:
            j = (i + s) % 20
            if i < j:
                edges.append((i, j))
    return make_adj(20, edges)


def integer_partitions(total: int, k: int, maxv: Optional[int] = None):
    if k == 0:
        if total == 0:
            yield ()
        return
    if maxv is None:
        maxv = total
    for x in range(min(maxv, total - k + 1), 0, -1):
        for rest in integer_partitions(total - x, k - 1, x):
            yield (x,) + rest


# ---------------------------------------------------------------------------
# 随机极大无三角形图与局部扰动
# ---------------------------------------------------------------------------


def refill_random_maximal(adj: Adj, rng: random.Random) -> Adj:
    n = len(adj)
    a = list(adj)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    while True:
        cands = [
            (i, j)
            for i, j in pairs
            if not ((a[i] >> j) & 1) and (a[i] & a[j]) == 0
        ]
        if not cands:
            break
        i, j = rng.choice(cands)
        a[i] |= 1 << j
        a[j] |= 1 << i
    return a


def random_maximal_triangle_free(
    n: int,
    rng: random.Random,
    base_adj: Optional[Adj] = None,
    restrict_new_only: bool = False,
    base_n: int = 0,
) -> Adj:
    if base_adj is None:
        adj = [0] * n
        base_n = 0
    else:
        adj = list(base_adj)
        if len(adj) < n:
            adj += [0] * (n - len(adj))
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    while True:
        cands = []
        for i, j in pairs:
            if restrict_new_only and i < base_n and j < base_n:
                continue
            if (adj[i] >> j) & 1:
                continue
            if adj[i] & adj[j]:
                continue
            cands.append((i, j))
        if not cands:
            break
        i, j = rng.choice(cands)
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def extend_maximally(adj: Adj, total_n: int, rng: random.Random, trials: int = 1) -> List[Adj]:
    base_n = len(adj)
    out = []
    for _ in range(trials):
        out.append(
            random_maximal_triangle_free(
                total_n, rng, base_adj=adj, restrict_new_only=True, base_n=base_n
            )
        )
    return out


def biased_random_maximal(n: int, rng: random.Random, noise: float = 1.2) -> Adj:
    """偏向加入高度数端点的随机极大无三角形图，用于拉宽密度/度数分布。"""
    adj = [0] * n
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    while True:
        cands = []
        for i, j in pairs:
            if (adj[i] >> j) & 1 or (adj[i] & adj[j]):
                continue
            sc = adj[i].bit_count() + adj[j].bit_count() + rng.random() * noise
            cands.append((sc, i, j))
        if not cands:
            break
        cands.sort(reverse=True)
        rank = min(len(cands) - 1, int(rng.expovariate(1.0 / (0.35 * len(cands)))))
        _, i, j = cands[rank]
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def mutate_maximal(adj: Adj, rng: random.Random) -> Adj:
    """随机删 1~3 条边，再随机补边至极大无三角形图。"""
    a = list(adj)
    es = edge_list_simple(a)
    if not es:
        return a
    r = rng.random()
    k = 1 if r < 0.55 else (2 if r < 0.88 else 3)
    k = min(k, len(es))
    for u, v in rng.sample(es, k):
        a[u] &= ~(1 << v)
        a[v] &= ~(1 << u)
    return refill_random_maximal(a, rng)


def anneal_max_score(
    start: Adj,
    rng: random.Random,
    score_fn,
    iterations: int,
    t0: float = 1.0,
    t_min: float = 0.03,
    min_m: Optional[int] = None,
    max_m: Optional[int] = None,
) -> Tuple[Adj, int]:
    """模拟退火；注意 best 在每一次候选评测后都独立更新（修复 best bug）。"""
    cur = list(start)
    cur_val = score_fn(cur)
    best = list(cur)
    best_val = cur_val
    temp = t0
    decay = (t_min / max(t0, 1e-9)) ** (1.0 / max(1, iterations))
    for _ in range(iterations):
        nxt = mutate_maximal(cur, rng)
        if not is_triangle_free(nxt):
            continue
        m = num_edges(nxt)
        if min_m is not None and max_m is not None and not (min_m <= m <= max_m):
            # 不在目标密度窗口内：小幅惩罚，仍允许退火穿越，但不作为 best
            nv = -100
        else:
            nv = score_fn(nxt)
        # 修复版：无论是否接受，只要候选更优就更新 best
        if nv > best_val:
            best = list(nxt)
            best_val = nv
        delta = nv - cur_val
        if delta >= 0 or (temp > 1e-9 and rng.random() < math.exp(delta / temp)):
            cur = nxt
            cur_val = nv
        temp = max(t_min, temp * decay)
    return best, best_val


def anneal_D2_track(
    start: Adj,
    rng: random.Random,
    iterations: int,
    t0: float = 1.15,
    t_min: float = 0.08,
) -> Tuple[Adj, int, Optional[Adj], int]:
    """
    目标 1 专用退火：同时追踪 (全局最优 D2) 与 (非 C5 吹大的最优 D2)。
    仅在候选刷新非吹大最佳时才做 C5 吹大识别，开销很小。
    """
    cur = list(start)
    cur_val = GraphCutEngine(cur).exact_D2()
    best = list(cur)
    best_val = cur_val

    start_mis = maximal_independent_sets(cur)
    if not is_c5_blowup_from_mis(cur, start_mis):
        best_nb: Optional[Adj] = list(cur)
        best_nb_val = cur_val
    else:
        best_nb = None
        best_nb_val = -1

    temp = t0
    decay = (t_min / max(t0, 1e-9)) ** (1.0 / max(1, iterations))
    for _ in range(iterations):
        nxt = mutate_maximal(cur, rng)
        if not is_triangle_free(nxt):
            continue
        nv = GraphCutEngine(nxt).exact_D2()
        # 修复版：best 独立于是否接受而更新
        if nv > best_val:
            best = list(nxt)
            best_val = nv
        if nv > best_nb_val:
            mis_nxt = maximal_independent_sets(nxt)
            if not is_c5_blowup_from_mis(nxt, mis_nxt):
                best_nb = list(nxt)
                best_nb_val = nv
        delta = nv - cur_val
        if delta >= 0 or (temp > 1e-9 and rng.random() < math.exp(delta / temp)):
            cur = nxt
            cur_val = nv
        temp = max(t_min, temp * decay)
    return best, best_val, best_nb, best_nb_val


# ---------------------------------------------------------------------------
# 3. 精确/启发式辅助：MWIS、极大独立集、贪心二染色、递推界
# ---------------------------------------------------------------------------


def mwis_mitm(
    adj: Adj,
    verts: Sequence[int],
    weights: Sequence[int],
    want_card: bool = False,
):
    """
    10+10 Meet-in-the-Middle 最大权独立集。
    verts 为候选顶点表（<=20），weights 对应权重；返回最大权值，
    want_card=True 时返回 (最大权值, 最大基数)。
    """
    k = len(verts)
    if k == 0:
        return (0, 0) if want_card else 0
    mid = k // 2
    lv = list(verts[:mid])
    rv = list(verts[mid:])
    ll = len(lv)
    rl = len(rv)
    lw = list(weights[:mid])
    rw = list(weights[mid:])

    r_adj = [0] * rl
    for i, v in enumerate(rv):
        av = adj[v]
        m = 0
        for j, w in enumerate(rv):
            if (av >> w) & 1:
                m |= 1 << j
        r_adj[i] = m

    l_adj = [0] * ll
    cross = [0] * ll
    for i, v in enumerate(lv):
        av = adj[v]
        m = 0
        for j, w in enumerate(lv):
            if (av >> w) & 1:
                m |= 1 << j
        l_adj[i] = m
        cr = 0
        for j, w in enumerate(rv):
            if (av >> w) & 1:
                cr |= 1 << j
        cross[i] = cr

    size_r = 1 << rl
    wr = [0] * size_r
    cr = [0] * size_r
    ind_r = bytearray(size_r)
    ind_r[0] = 1
    for mask in range(1, size_r):
        lsb = mask & -mask
        i = lsb.bit_length() - 1
        prev = mask ^ lsb
        if ind_r[prev] and (r_adj[i] & prev) == 0:
            ind_r[mask] = 1
            wr[mask] = wr[prev] + rw[i]
            cr[mask] = cr[prev] + 1

    neg = -10**9
    best_rw = [wr[m] if ind_r[m] else neg for m in range(size_r)]
    best_rc = [cr[m] if ind_r[m] else neg for m in range(size_r)] if want_card else None
    for bit in range(rl):
        step = 1 << bit
        jump = step << 1
        for base in range(0, size_r, jump):
            for off in range(step):
                lo = base + off
                hi = lo + step
                if best_rw[lo] > best_rw[hi]:
                    best_rw[hi] = best_rw[lo]
                if want_card:
                    if best_rc[lo] > best_rc[hi]:
                        best_rc[hi] = best_rc[lo]

    size_l = 1 << ll
    ind_l = bytearray(size_l)
    ind_l[0] = 1
    wl = [0] * size_l
    block = [0] * size_l
    full_r = size_r - 1
    best_w = best_rw[full_r]
    best_c = best_rc[full_r] if want_card else 0

    for mask in range(1, size_l):
        lsb = mask & -mask
        i = lsb.bit_length() - 1
        prev = mask ^ lsb
        block[mask] = block[prev] | cross[i]
        if ind_l[prev] and (l_adj[i] & prev) == 0:
            ind_l[mask] = 1
            val = wl[prev] + lw[i]
            wl[mask] = val
            allowed = full_r & ~block[mask]
            cand = val + best_rw[allowed]
            if cand > best_w:
                best_w = cand
            if want_card:
                cc = mask.bit_count() + best_rc[allowed]
                if cc > best_c:
                    best_c = cc
    return (best_w, best_c) if want_card else best_w


def is_c5_blowup_from_mis(adj: Adj, mis: Sequence[int]) -> bool:
    """
    判断图是否同构于某个 5 个非空独立部的 C5 吹大。
    对正部 C5 吹大，恰好有 5 个极大独立集（相邻两非邻部的并）；
    两两相交可恢复 5 个部，再检查完全二部邻接与 C5 商图。
    """
    n = len(adj)
    full = (1 << n) - 1
    if len(mis) != 5:
        return False
    part_set = set()
    for i in range(5):
        for j in range(i + 1, 5):
            x = mis[i] & mis[j]
            if x:
                part_set.add(x)
    parts = list(part_set)
    if len(parts) != 5:
        return False
    union = 0
    for q in parts:
        if union & q:
            return False
        union |= q
        if induced_edges(adj, q) != 0:
            return False
    if union != full:
        return False
    qadj = [0] * 5
    for i in range(5):
        pi = parts[i]
        for j in range(i + 1, 5):
            pj = parts[j]
            e = edges_between(adj, pi, pj)
            sz = pi.bit_count() * pj.bit_count()
            if e not in (0, sz):
                return False
            if e == sz:
                qadj[i] |= 1 << j
                qadj[j] |= 1 << i
    if any(q.bit_count() != 2 for q in qadj):
        return False
    # 5 个顶点的简单 2-正则连通图只能是 C5
    seen = 1
    stack = [0]
    while stack:
        u = stack.pop()
        q = qadj[u]
        while q:
            l = q & -q
            v = l.bit_length() - 1
            q ^= l
            if not ((seen >> v) & 1):
                seen |= 1 << v
                stack.append(v)
    return seen == (1 << 5) - 1


def maximal_independent_sets(adj: Adj) -> List[int]:
    """Bron–Kerbosch 在补图上枚举全部极大独立集（bitmask 列表）。"""
    n = len(adj)
    full = (1 << n) - 1
    comp = [full & ~adj[v] & ~(1 << v) for v in range(n)]
    out: List[int] = []

    def bk(R: int, P: int, X: int) -> None:
        if P == 0 and X == 0:
            out.append(R)
            return
        ux = P | X
        if ux:
            best_u = -1
            best_c = -1
            t = ux
            while t:
                lsb = t & -t
                u = lsb.bit_length() - 1
                t ^= lsb
                c = (P & comp[u]).bit_count()
                if c > best_c:
                    best_c = c
                    best_u = u
            cand = P & ~comp[best_u]
        else:
            cand = P
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            bk(R | (1 << v), P & comp[v], X & comp[v])
            P &= ~(1 << v)
            X |= 1 << v

    bk(0, full, 0)
    return out


def greedy_place_cost(
    adj: Adj,
    left: int,
    right: int,
    free: int,
    order: Sequence[int],
) -> int:
    m = num_edges(adj)
    lmask = left
    rmask = right
    for v in order:
        gl = (adj[v] & rmask).bit_count()  # 放左部可得跨边
        gr = (adj[v] & lmask).bit_count()  # 放右部可得跨边
        if gl >= gr:
            lmask |= 1 << v
        else:
            rmask |= 1 << v
    return m - cut_size(adj, lmask)


ORDER_KEYS = ("index", "deg_desc", "deg_asc", "res_deg_desc", "res_deg_asc")


def ordered_free_vertices(
    adj: Adj,
    free: int,
    key: str,
    global_deg_desc: Sequence[int],
    global_deg_asc: Sequence[int],
) -> List[int]:
    if key == "index":
        return bits_of(free)
    if key == "deg_desc":
        return [v for v in global_deg_desc if (free >> v) & 1]
    if key == "deg_asc":
        return [v for v in global_deg_asc if (free >> v) & 1]
    verts = bits_of(free)
    if key == "res_deg_desc":
        verts.sort(key=lambda v: (-(adj[v] & free).bit_count(), v))
        return verts
    if key == "res_deg_asc":
        verts.sort(key=lambda v: ((adj[v] & free).bit_count(), v))
        return verts
    raise ValueError(key)


# ---------------------------------------------------------------------------
# 4. 14 个候选上界
# ---------------------------------------------------------------------------

BOUND_NAMES = [
    "M_half",
    "CS_avg",
    "EFPS_thm1",
    "A_exact",
    "A_flip1",
    "A_flip_opt",
    "I_exact",
    "I_flip1",
    "B_greedy",
    "B_exact",
    "D_greedy",
    "D_exact",
    "Rec_15_deg",
    "Rec_19_diag",
]

BOUND_DESC = {
    "M_half": r"$\lfloor m/2\rfloor$",
    "CS_avg": r"$\lfloor m-4m^2/N^2\rfloor$",
    "EFPS_thm1": r"EFPS 定理 1（$2m<N^2$）",
    "A_exact": r"$\min_v e(R_v)$",
    "A_flip1": r"$\min_v\min_{y\in R_v}\mathrm{cost}(N(v)\cup J_{v,y})$",
    "A_flip_opt": r"$\min_v\min_{I\subseteq R_v\,\mathrm{ind.}}\mathrm{cost}(N(v)\cup I)$",
    "I_exact": r"$\min_{I\,\mathrm{ind.}} e(G[V\setminus I])$",
    "I_flip1": r"$\min_{I\,\mathrm{max.\ ind.}}\min_{y\in V\setminus I}\mathrm{cost}(I\cup J_{I,y})$",
    "B_greedy": r"边 $uv$ 固定 $N(u)$ 左、$N(v)$ 右，残余贪心二染色",
    "B_exact": r"边 $uv$ 固定 $N(u)$ 左、$N(v)$ 右，残余最优划分",
    "D_greedy": r"点 $v$ 固定 $N(v)$ 左、$\{v\}$ 右，残余贪心二染色",
    "D_exact": r"点 $v$ 固定 $N(v)$ 左、$\{v\}$ 右，残余最优划分",
    "Rec_15_deg": r"$9+\min_{|S|=5}\sum_{i=1}^5\lfloor d_{G_i}(s_i)/2\rfloor$",
    "Rec_19_diag": r"诊断：$\min_v(13+\lfloor d(v)/2\rfloor)$（引用外部目录 $a(19)=13$，未 Lean 化）",
}


def bound_A_exact(adj: Adj) -> int:
    n = len(adj)
    full = (1 << n) - 1
    best = num_edges(adj)
    for v in range(n):
        rem = full & ~(adj[v] | (1 << v))
        val = induced_edges(adj, rem)
        if val < best:
            best = val
    return best


def bound_A_flip1(adj: Adj) -> int:
    n = len(adj)
    deg = degrees(adj)
    full = (1 << n) - 1
    m = num_edges(adj)
    best = m
    for v in range(n):
        N = adj[v]
        R = full & ~(N | (1 << v))
        ybits = R
        while ybits:
            ly = ybits & -ybits
            y = ly.bit_length() - 1
            ybits ^= ly
            J = 0
            xy = adj[y] & R
            while xy:
                lx = xy & -xy
                x = lx.bit_length() - 1
                xy ^= lx
                r_x = (adj[x] & R).bit_count()
                if 2 * r_x > deg[x]:
                    J |= lx
            val = bipart_cost(adj, N | J)
            if val < best:
                best = val
    return best


def bound_A_flip_opt(adj: Adj) -> int:
    n = len(adj)
    deg = degrees(adj)
    full = (1 << n) - 1
    best = num_edges(adj)
    for v in range(n):
        N = adj[v]
        R = full & ~(N | (1 << v))
        eR = induced_edges(adj, R)
        act_verts: List[int] = []
        act_w: List[int] = []
        xbits = R
        while xbits:
            lx = xbits & -xbits
            x = lx.bit_length() - 1
            xbits ^= lx
            r_x = (adj[x] & R).bit_count()
            w = 2 * r_x - deg[x]
            if w > 0:
                act_verts.append(x)
                act_w.append(w)
        if act_verts:
            gain = mwis_mitm(adj, act_verts, act_w)
            val = eR - gain
        else:
            val = eR
        if val < best:
            best = val
    return best


def bound_I_exact_and_alpha(adj: Adj) -> Tuple[int, int]:
    n = len(adj)
    deg = degrees(adj)
    verts = list(range(n))
    maxw, alpha = mwis_mitm(adj, verts, deg, want_card=True)
    return num_edges(adj) - maxw, alpha


def bound_I_flip1(adj: Adj, maximal_is: Sequence[int]) -> int:
    n = len(adj)
    deg = degrees(adj)
    full = (1 << n) - 1
    m = num_edges(adj)
    best = m
    for I in maximal_is:
        R = full ^ I
        degsum_I = 0
        t = I
        while t:
            l = t & -t
            v = l.bit_length() - 1
            t ^= l
            degsum_I += deg[v]
        base_cost = m - degsum_I
        if base_cost < best:
            best = base_cost
        ybits = R
        while ybits:
            ly = ybits & -ybits
            y = ly.bit_length() - 1
            ybits ^= ly
            J = 0
            xy = adj[y] & R
            while xy:
                lx = xy & -xy
                x = lx.bit_length() - 1
                xy ^= lx
                r_x = (adj[x] & R).bit_count()
                if 2 * r_x > deg[x]:
                    J |= lx
            # I 与 J 之间可能有边，不能把 I∪J 当作独立集；直接算二部划分代价
            val = m - cut_size(adj, I | J)
            if val < best:
                best = val
    return best


def bound_B_greedy(adj: Adj) -> int:
    n = len(adj)
    m = num_edges(adj)
    full = (1 << n) - 1
    deg = degrees(adj)
    gdesc = sorted(range(n), key=lambda v: (-deg[v], v))
    gasc = sorted(range(n), key=lambda v: (deg[v], v))
    best = m
    for u, v in edge_list_simple(adj):
        left = adj[u]
        right = adj[v]
        free = full & ~(left | right)
        for key in ORDER_KEYS:
            order = ordered_free_vertices(adj, free, key, gdesc, gasc)
            val = greedy_place_cost(adj, left, right, free, order)
            if val < best:
                best = val
    return best


def bound_D_greedy(adj: Adj) -> int:
    n = len(adj)
    m = num_edges(adj)
    full = (1 << n) - 1
    deg = degrees(adj)
    gdesc = sorted(range(n), key=lambda v: (-deg[v], v))
    gasc = sorted(range(n), key=lambda v: (deg[v], v))
    best = m
    for v in range(n):
        left = adj[v]
        right = 1 << v
        free = full & ~(left | right)
        for key in ORDER_KEYS:
            order = ordered_free_vertices(adj, free, key, gdesc, gasc)
            val = greedy_place_cost(adj, left, right, free, order)
            if val < best:
                best = val
    return best


def bound_B_exact(engine: GraphCutEngine) -> int:
    adj = engine.adj
    m = engine.m
    best = m
    for u, v in edge_list_simple(adj):
        val = engine.constrained_min_cost(adj[u], adj[v])
        if val < best:
            best = val
    return best


def bound_D_exact(engine: GraphCutEngine) -> int:
    adj = engine.adj
    best = engine.m
    for v in range(engine.n):
        val = engine.constrained_min_cost(adj[v], 1 << v)
        if val < best:
            best = val
    return best


def bound_Rec_15_deg(adj: Adj) -> int:
    """
    9 + min_{有序删点序列 s1..s5} sum_i floor(deg_{G-{s1..s_{i-1}}}(s_i)/2)。
    等价于 min_{|S|=5} 的最优删点次序（对每个 5 元子集及所有次序取最小）。
    对任意顺序该和都是合法上界；取最小值只会更紧。
    """
    n = len(adj)
    if n < 5:
        return num_edges(adj) // 2
    full = (1 << n) - 1
    deg = degrees(adj)
    # cur[T] = 删去集合 T 的最小累计代价（仅保留 |T|<=4 的层）
    cur: Dict[int, int] = {0: 0}
    for _ in range(4):
        nxt: Dict[int, int] = {}
        for T, val in cur.items():
            rem = full ^ T
            x = rem
            while x:
                l = x & -x
                v = l.bit_length() - 1
                x ^= l
                T2 = T | l
                c = val + ((deg[v] - (adj[v] & T).bit_count()) // 2)
                old = nxt.get(T2)
                if old is None or c < old:
                    nxt[T2] = c
        cur = nxt
    best = 10**9
    for T, val in cur.items():
        rem = full ^ T
        x = rem
        while x:
            l = x & -x
            v = l.bit_length() - 1
            x ^= l
            c = val + ((deg[v] - (adj[v] & T).bit_count()) // 2)
            if c < best:
                best = c
    return 9 + best


def bound_M_half(adj: Adj) -> int:
    return num_edges(adj) // 2


def bound_CS_avg(adj: Adj) -> int:
    n = len(adj)
    m = num_edges(adj)
    return (m * n * n - 4 * m * m) // (n * n)


def bound_EFPS_thm1(adj: Adj) -> int:
    n = len(adj)
    m = num_edges(adj)
    if 2 * m >= n * n:
        # 本题无三角形图 m<=n^2/4，不会触发此分支；退化为平凡上界 m
        return m
    term1 = Fraction(m, 2) - Fraction(
        2 * m * (2 * m * m - n**3), n * n * (n * n - 2 * m)
    )
    term2 = Fraction(m) - Fraction(4 * m * m, n * n)
    v = min(term1, term2)
    return v.numerator // v.denominator


def bound_Rec_19_diag(adj: Adj) -> int:
    deg = degrees(adj)
    return min(13 + d // 2 for d in deg)


def evaluate_graph(adj: Adj, cache: Dict[Tuple[int, ...], Dict] | None = None) -> Dict:
    key = tuple(adj)
    if cache is not None and key in cache:
        return cache[key]
    n = len(adj)
    m = num_edges(adj)
    deg = degrees(adj)
    engine = GraphCutEngine(adj)
    d2 = engine.exact_D2()
    ev: Dict = {
        "n": n,
        "m": m,
        "adj": list(adj),
        "deg_seq": sorted(deg, reverse=True),
        "delta": max(deg) if n else 0,
        "min_deg": min(deg) if n else 0,
        "D2": d2,
        "M_half": bound_M_half(adj),
        "CS_avg": bound_CS_avg(adj),
        "EFPS_thm1": bound_EFPS_thm1(adj),
        "A_exact": bound_A_exact(adj),
        "A_flip1": bound_A_flip1(adj),
        "A_flip_opt": bound_A_flip_opt(adj),
    }
    i_exact, alpha = bound_I_exact_and_alpha(adj)
    ev["I_exact"] = i_exact
    ev["alpha"] = alpha
    maximal_is = maximal_independent_sets(adj)
    ev["is_c5_blowup"] = is_c5_blowup_from_mis(adj, maximal_is)
    ev["I_flip1"] = bound_I_flip1(adj, maximal_is)
    ev["B_greedy"] = bound_B_greedy(adj)
    ev["B_exact"] = bound_B_exact(engine)
    ev["D_greedy"] = bound_D_greedy(adj)
    ev["D_exact"] = bound_D_exact(engine)
    ev["Rec_15_deg"] = bound_Rec_15_deg(adj)
    ev["Rec_19_diag"] = bound_Rec_19_diag(adj)
    ev["min_bound"] = min(ev[b] for b in BOUND_NAMES)
    ev["strong_min"] = min(
        ev[b]
        for b in (
            "A_exact",
            "A_flip1",
            "A_flip_opt",
            "I_exact",
            "I_flip1",
            "B_greedy",
            "B_exact",
            "D_greedy",
            "D_exact",
            "Rec_15_deg",
        )
    )
    if cache is not None:
        cache[key] = ev
    return ev


def lemma_23_diag(adj: Adj, b: int = TARGET_B) -> Dict:
    """
    Lemma 2.3 / neighborhood_flip_bound 在最大度顶点 v 处的实际左右两边：
      左边 = sum_{x in R_v} r_x * max(0, 2 r_x - d_G(x))  （r_x = d_{R_v}(x)）
      右边 = |R_v| * k，其中 e(R_v) = b + 1 + k（b=16）。
    最大度顶点可能有多个，这里取度数最大、其次 e(R_v) 最大者。
    """
    n = len(adj)
    full = (1 << n) - 1
    deg = degrees(adj)
    D = max(deg)
    eR_by_v = {}
    for v in range(n):
        if deg[v] != D:
            continue
        R = full & ~(adj[v] | (1 << v))
        eR_by_v[v] = induced_edges(adj, R)
    v = max(eR_by_v, key=lambda x: (eR_by_v[x], -x))
    R = full & ~(adj[v] | (1 << v))
    eR = eR_by_v[v]
    left = 0
    xbits = R
    while xbits:
        lx = xbits & -xbits
        x = lx.bit_length() - 1
        xbits ^= lx
        r_x = (adj[x] & R).bit_count()
        w_x = max(0, 2 * r_x - deg[x])
        left += r_x * w_x
    k = eR - (b + 1)
    return {
        "v": v,
        "Delta": D,
        "R_size": R.bit_count(),
        "eR": eR,
        "k": k,
        "left": left,
        "right": R.bit_count() * k,
    }


# ---------------------------------------------------------------------------
# 5. 自检
# ---------------------------------------------------------------------------


def run_self_tests() -> None:
    init_cut_tables()
    c5b = c5_blowup([4, 4, 4, 4, 4])
    assert is_triangle_free(c5b)
    assert num_edges(c5b) == 80
    assert max(degrees(c5b)) == 8
    assert GraphCutEngine(c5b).exact_D2() == 16, "C5[4^5] 自检失败"

    pet = petersen_graph()
    assert is_triangle_free(pet)
    assert GraphCutEngine(pet).exact_D2() == 3, "Petersen 自检失败"

    cleb = clebsch_graph()
    assert is_triangle_free(cleb)
    assert GraphCutEngine(cleb).exact_D2() == 8, "Clebsch 自检失败"

    and7 = andrasfai7_graph()
    assert is_triangle_free(and7), "And(7) 不是无三角形图"
    assert all(d == 7 for d in degrees(and7)), "And(7) 不是 7-正则"
    assert num_edges(and7) == 70, "And(7) 边数不是 70"
    and7_d2 = GraphCutEngine(and7).exact_D2()
    assert and7_d2 == 12, f"And(7) D2 自检失败: {and7_d2}"

    # 小图约束最大割与暴力枚举交叉验证
    rng = random.Random(123)
    for n in (8, 10):
        for _ in range(3):
            a = random_maximal_triangle_free(n, rng)
            eng = GraphCutEngine(a)
            for _ in range(5):
                L = 0
                R = 0
                for v in range(n):
                    r = rng.random()
                    if r < 0.2:
                        L |= 1 << v
                    elif r < 0.4:
                        R |= 1 << v
                if L & R:
                    continue
                got = eng.constrained_max_cut(L, R)
                # 暴力枚举全部 2^n 个分划（n<=10）
                best = -1
                for mask in range(1 << n):
                    if (mask & L) != L:
                        continue
                    if mask & R:
                        continue
                    cut = 0
                    for u in range(n):
                        bu = (mask >> u) & 1
                        for v2 in range(u + 1, n):
                            if (a[u] >> v2) & 1:
                                bv = (mask >> v2) & 1
                                if bu != bv:
                                    cut += 1
                    if cut > best:
                        best = cut
                assert got == best, f"约束最大割交叉验证失败 n={n}: {got} vs {best}"
    print("[自检] C5[4^5]=16, Petersen=3, Clebsch=8, And(7)=12, 约束最大割交叉验证通过")


# ---------------------------------------------------------------------------
# 6. 构造图库与局部搜索
# ---------------------------------------------------------------------------


def build_graph_library(rng: random.Random):
    """
    返回 (constructions, search_notes)。constructions 为 (name, adj, family) 列表。
    """
    constructions: List[Tuple[str, Adj, str]] = []

    def add(name: str, adj: Adj, family: str) -> None:
        if len(adj) == N_TARGET:
            assert is_triangle_free(adj), f"{name} 不是无三角形图"
        constructions.append((name, adj, family))

    # ---- 经典重点图（先加入，确保关键名称保留） ----
    c5_balanced = c5_blowup([4, 4, 4, 4, 4])
    add("C5[4,4,4,4,4]", c5_balanced, "C5_blowup")

    and7 = andrasfai7_graph()
    add("And(7)", and7, "classical")

    pet = petersen_graph()
    mpet = mycielski(pet)
    assert len(mpet) == 21 and is_triangle_free(mpet)
    mp_apex = delete_vertex(mpet, 20)
    add("Mycielski(Petersen)-v", mp_apex, "classical")
    mp_orig = delete_vertex(mpet, 0)
    add("Mycielski(Petersen)-orig0", mp_orig, "classical")
    mp_copy = delete_vertex(mpet, 10)
    add("Mycielski(Petersen)-copy10", mp_copy, "classical")

    cleb = clebsch_graph()
    prism = petersen_prism()
    assert is_triangle_free(prism) and num_edges(prism) == 40
    add("Petersen_prism", prism, "classical")

    gro = groetzsch_graph()

    # ---- C5 吹大：全部 20 的 5 部正整数分拆（按降序绕圈） ----
    for part in integer_partitions(20, 5):
        name = "C5[" + ",".join(str(x) for x in part) + "]"
        if name == "C5[4,4,4,4,4]":
            continue
        add(name, cycle_blowup(5, part), "C5_blowup")

    # ---- C5[4^5] 删边 / 删边后随机补至极大 ----
    c5b_edges = edge_list_simple(c5_balanced)
    for k in range(1, 7):
        for t in range(3):
            chosen = rng.sample(c5b_edges, k)
            add(f"C5[4^5]-del{k}_{t}", delete_edges(c5_balanced, chosen), "C5_variant")
    # 删去 1~6 条边后补满至极大；k=4~6 可打开新的兼容边，产生非平凡扰动图
    for k in range(1, 7):
        for t in range(3):
            chosen = rng.sample(c5b_edges, k)
            g = refill_random_maximal(delete_edges(c5_balanced, chosen), rng)
            add(f"C5[4^5]-refill_k{k}_{t}", g, "C5_variant")
    # 定向删去某顶点到其一个相邻部的全部 4 条边（再附带删 0~2 条边），
    # 使其与距离 2 的部之间出现新的兼容边；随机补满可得到真正不同的极大图
    targets = [
        (0, range(4, 8)),     # part0 顶点 0 到 part1 -> 可改连 part2
        (0, range(16, 20)),   # part0 顶点 0 到 part4 -> 可改连 part3
        (4, range(0, 4)),     # part1 顶点 4 到 part0 -> 可改连 part4
        (8, range(12, 16)),   # part2 顶点 8 到 part3 -> 可改连 part4
    ]
    for ti, (u, nbr_vertices) in enumerate(targets):
        target_edges = [(u, v) for v in nbr_vertices]
        rest_edges = [e for e in c5b_edges if e not in set(target_edges)]
        for extra in range(3):
            for t in range(3):
                chosen = list(target_edges) + rng.sample(rest_edges, extra)
                g = refill_random_maximal(delete_edges(c5_balanced, chosen), rng)
                add(f"C5[4^5]-refill_t{ti}_e{extra}_{t}", g, "C5_variant")

    # ---- And(7) 删边 / 扰动 ----
    and_edges = edge_list_simple(and7)
    for k in (1, 2, 3):
        for t in range(2):
            chosen = rng.sample(and_edges, k)
            add(f"And(7)-del{k}_{t}", delete_edges(and7, chosen), "And_variant")
    for t in range(6):
        k = rng.choice([1, 2, 3])
        chosen = rng.sample(and_edges, k)
        g = refill_random_maximal(delete_edges(and7, chosen), rng)
        add(f"And(7)-perturb_{t}", g, "And_variant")

    # ---- Mycielski(Petersen)-v 变体 ----
    for base_tag, base_g in (
        ("v", mp_apex),
        ("orig0", mp_orig),
        ("copy10", mp_copy),
    ):
        es = edge_list_simple(base_g)
        for t in range(2):
            chosen = rng.sample(es, rng.choice([1, 2]))
            add(f"Mycielski(Petersen)-{base_tag}-del_{t}", delete_edges(base_g, chosen), "Mycielski_variant")
        for t in range(2):
            chosen = rng.sample(es, rng.choice([1, 2, 3]))
            g = refill_random_maximal(delete_edges(base_g, chosen), rng)
            add(f"Mycielski(Petersen)-{base_tag}-pert_{t}", g, "Mycielski_variant")

    # ---- Clebsch + 4 点随机极大扩展 ----
    for t in range(20):
        g = extend_maximally(cleb, 20, rng, trials=1)[0]
        name = "Clebsch+4" if t == 0 else f"Clebsch+4_{t}"
        add(name, g, "Clebsch+4")

    # ---- Grötzsch + 9 点随机极大扩展 ----
    for t in range(15):
        g = extend_maximally(gro, 20, rng, trials=1)[0]
        name = "Groetzsch+9" if t == 0 else f"Groetzsch+9_{t}"
        add(name, g, "Groetzsch+9")

    # ---- Petersen 棱柱删边/扰动变体 ----
    prism_edges = edge_list_simple(prism)
    for t in range(4):
        chosen = rng.sample(prism_edges, rng.choice([1, 2]))
        add(f"Petersen_prism-del_{t}", delete_edges(prism, chosen), "prism_variant")
    for t in range(5):
        chosen = rng.sample(prism_edges, rng.choice([1, 2, 3]))
        g = refill_random_maximal(delete_edges(prism, chosen), rng)
        add(f"Petersen_prism-pert_{t}", g, "prism_variant")

    # ---- 穷举全部 20 顶点无三角形 circulant/Cayley 图 ----
    circ_count = 0
    for mask in range(1 << 10):
        g = circulant20_from_mask(mask)
        if is_triangle_free(g):
            deg0 = degrees(g)[0]
            add(f"Circ20_d{deg0}_{circ_count}", g, "circulant")
            circ_count += 1
    assert circ_count == 106, f"20 点无三角形 circulant 数量异常: {circ_count}"

    # ---- C7 吹大（挑选平衡/近平衡与若干不同分拆） ----
    c7_added = 0
    for part in integer_partitions(20, 7):
        if max(part) <= 4 and c7_added < 14:
            name = "C7[" + ",".join(str(x) for x in part) + "]"
            add(name, cycle_blowup(7, part), "C7_blowup")
            c7_added += 1
    # 再加几组 C9 / C11 奇圈吹大，覆盖低最大度(4~6)的中等密度区域
    for part in [(3, 3, 2, 2, 2, 2, 2, 2, 2), (3, 2, 3, 2, 2, 2, 2, 2, 2),
                 (3, 2, 2, 3, 2, 2, 2, 2, 2), (3, 2, 2, 2, 3, 2, 2, 2, 2)]:
        name = "C9[" + ",".join(str(x) for x in part) + "]"
        add(name, cycle_blowup(9, part), "odd_cycle_blowup")
    for part in [(2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1), (2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1),
                 (2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1)]:
        name = "C11[" + ",".join(str(x) for x in part) + "]"
        add(name, cycle_blowup(11, part), "odd_cycle_blowup")

    # ---- 中等密度随机极大无三角形图 ----
    rand_added = 0
    attempts = 0
    while rand_added < 35 and attempts < 250:
        attempts += 1
        g = random_maximal_triangle_free(20, rng)
        m = num_edges(g)
        D = max(degrees(g))
        if 34 <= m <= 78 and 5 <= D <= 10:
            add(f"RandMax_{rand_added}", g, "random_maximal")
            rand_added += 1
    biased_added = 0
    attempts = 0
    while biased_added < 20 and attempts < 500:
        attempts += 1
        g = biased_random_maximal(20, rng, noise=rng.choice([1.0, 1.5, 2.0]))
        m = num_edges(g)
        D = max(degrees(g))
        if 34 <= m <= 78 and 5 <= D <= 10:
            add(f"RandBiasedMax_{biased_added}", g, "random_maximal")
            biased_added += 1

    # ---- 局部搜索 / 模拟退火 ----
    search_notes: List[str] = []
    # 目标 1：最大化精确 D2(G)，寻找非吹大高难图
    cleb4_0 = next(g for nm, g, fam in constructions if nm == "Clebsch+4")
    rand0 = next(g for nm, g, fam in constructions if nm == "RandMax_0")
    starts_d2: List[Tuple[str, Adj]] = [
        ("And(7)", and7),
        ("Mycielski(Petersen)-v", mp_apex),
        ("Petersen_prism", prism),
        ("Clebsch+4", cleb4_0),
        ("RandMax_0", rand0),
        ("And(7) 重启", and7),
        ("Clebsch+4 重启", cleb4_0),
    ]
    for idx, (sname, sg) in enumerate(starts_d2):
        g, val, g_nb, val_nb = anneal_D2_track(
            sg, rng, iterations=100, t0=1.15, t_min=0.08
        )
        add(f"HC_D2_{idx}", g, "search_D2")
        # 若非吹大最佳与全局最佳不同，也单独加入样本库
        msg = (
            f"SA_D2 起点 {sname} -> 全局最优 D2={val} "
            f"(m={num_edges(g)}, D={max(degrees(g))})"
        )
        if g_nb is not None:
            if tuple(g_nb) != tuple(g):
                add(f"HC_D2_nonblowup_{idx}", g_nb, "search_D2")
            msg += (
                f"；非吹大最优 D2={val_nb} "
                f"(m={num_edges(g_nb)}, D={max(degrees(g_nb))})"
            )
        else:
            msg += "；未找到非吹大候选"
        search_notes.append(msg)

    # 目标 2：在 34<=m<=78 内最大化 min(B_greedy,D_greedy,A_flip1,I_exact)
    def score_escape(adj: Adj) -> int:
        # 复用引擎仅用于? 这里四个界都不需要引擎，但 I_exact 走 MWIS MITM
        a1 = bound_A_flip1(adj)
        ie, _ = bound_I_exact_and_alpha(adj)
        bg = bound_B_greedy(adj)
        dg = bound_D_greedy(adj)
        return min(bg, dg, a1, ie)

    # 挑中等密度/低度数起点
    starts_escape: List[Tuple[str, Adj]] = []
    for nm, g, fam in constructions:
        m = num_edges(g)
        D = max(degrees(g))
        if 34 <= m <= 78 and 5 <= D <= 10 and fam in (
            "circulant",
            "C7_blowup",
            "odd_cycle_blowup",
            "random_maximal",
            "And_variant",
            "prism_variant",
        ):
            starts_escape.append((nm, g))
    # 每个最大度取精确 D2 较高的代表作起点（避免从二分图等平凡图出发）
    best_by_deg: Dict[int, Tuple[int, str, Adj]] = {}
    for nm, g in starts_escape:
        D = max(degrees(g))
        d2 = GraphCutEngine(g).exact_D2()
        if d2 < 8:
            continue
        old = best_by_deg.get(D)
        if old is None or d2 > old[0]:
            best_by_deg[D] = (d2, nm, g)
    picked_list = sorted(
        best_by_deg.values(), key=lambda x: (x[0], -x[2][0]), reverse=True
    )
    picked: List[Tuple[str, Adj]] = [(nm, g) for _, nm, g in picked_list[:6]]
    if len(picked) < 3:
        picked = starts_escape[:3]

    for idx, (sname, sg) in enumerate(picked):
        g, val = anneal_max_score(
            sg,
            rng,
            score_escape,
            iterations=120 if idx < 3 else 90,
            t0=1.4,
            t_min=0.08,
            min_m=34,
            max_m=78,
        )
        add(f"HC_escape_{idx}", g, "search_escape")
        search_notes.append(
            f"SA_escape 起点 {sname} -> min(B_gr,D_gr,A_f1,I_ex)={val}, "
            f"m={num_edges(g)}, D={max(degrees(g))}"
        )

    return constructions, search_notes


# ---------------------------------------------------------------------------
# 7. 统计辅助与报告生成
# ---------------------------------------------------------------------------


def find_min_cover_subsets(
    evaluations: Sequence[Dict], bounds: Sequence[str], threshold: int
) -> Tuple[int, List[List[str]]]:
    k = len(bounds)
    for r in range(1, k + 1):
        sols: List[List[str]] = []
        for comb in combinations(range(k), r):
            ok = True
            for ev in evaluations:
                if min(ev[bounds[i]] for i in comb) > threshold:
                    ok = False
                    break
            if ok:
                sols.append([bounds[i] for i in comb])
        if sols:
            return r, sols
    return k + 1, []


def top_by_bound(
    evaluations: Sequence[Tuple[str, Dict]], bound: str, top_n: int = 10
) -> Tuple[List[Tuple[str, Dict]], int]:
    esc = [(nm, ev) for nm, ev in evaluations if ev[bound] > TARGET_B]
    esc.sort(key=lambda x: (x[1][bound], x[1]["D2"], -x[1]["m"]), reverse=True)
    return esc[:top_n], len(esc)


def main() -> None:
    t0 = time.time()
    init_cut_tables()
    run_self_tests()
    rng = random.Random(20261216)

    constructions, search_notes = build_graph_library(rng)

    # 严格去掉非 20 顶点与重复邻接表
    seen: Dict[Tuple[int, ...], str] = {}
    unique: List[Tuple[str, Adj, str]] = []
    for name, g, fam in constructions:
        if len(g) != N_TARGET:
            continue
        assert is_triangle_free(g), f"{name} 不是无三角形图"
        key = tuple(g)
        if key in seen:
            continue
        seen[key] = name
        unique.append((name, g, fam))

    # 全量评测（精确去重后）
    cache: Dict[Tuple[int, ...], Dict] = {}
    evaluations: List[Tuple[str, Dict]] = []
    families: Dict[str, str] = {}
    for name, g, fam in unique:
        ev = evaluate_graph(g, cache)
        evaluations.append((name, ev))
        families[name] = fam
    ev_by_name = {name: ev for name, ev in evaluations}

    # 合法性审计
    violations: List[Tuple[str, str, int, int]] = []
    for name, ev in evaluations:
        for b in BOUND_NAMES:
            if ev[b] < ev["D2"]:
                violations.append((name, b, ev[b], ev["D2"]))

    n20 = len(evaluations)
    all_ev = [ev for _, ev in evaluations]

    # 分布
    d2_hist: Dict[int, int] = {}
    for ev in all_ev:
        d2_hist[ev["D2"]] = d2_hist.get(ev["D2"], 0) + 1
    family_hist: Dict[str, int] = {}
    for _, _, fam in unique:
        family_hist[fam] = family_hist.get(fam, 0) + 1

    # 上界全局最大值 / 逃逸数量 / 单独覆盖
    bound_max = {b: max(ev[b] for ev in all_ev) for b in BOUND_NAMES}
    bound_gt16 = {b: sum(1 for ev in all_ev if ev[b] > TARGET_B) for b in BOUND_NAMES}
    single_covers = [b for b in BOUND_NAMES if bound_max[b] <= TARGET_B]

    min_cover_size, min_cover_sols = find_min_cover_subsets(all_ev, BOUND_NAMES, TARGET_B)
    pair_covers: List[List[str]] = []
    for i in range(len(BOUND_NAMES)):
        for j in range(i + 1, len(BOUND_NAMES)):
            b1, b2 = BOUND_NAMES[i], BOUND_NAMES[j]
            if all(min(ev[b1], ev[b2]) <= TARGET_B for ev in all_ev):
                pair_covers.append([b1, b2])

    # 难度排序 Top-15
    top15 = sorted(
        evaluations,
        key=lambda x: (x[1]["D2"], x[1]["strong_min"], -x[1]["m"]),
        reverse=True,
    )[:15]

    key_names = [
        "C5[4,4,4,4,4]",
        "And(7)",
        "Mycielski(Petersen)-v",
        "Clebsch+4",
        "Petersen_prism",
        "C7[3,3,3,3,3,3,2]",
        "Groetzsch+9",
    ]

    # 分组诊断：34<=m<=78 且 A_exact>16
    diagnostic_set = [
        (nm, ev)
        for nm, ev in evaluations
        if 34 <= ev["m"] <= 78 and ev["A_exact"] > TARGET_B
    ]
    diag_bounds = [
        "A_exact",
        "A_flip1",
        "I_exact",
        "B_greedy",
        "D_greedy",
        "Rec_15_deg",
    ]
    by_degree_diag: Dict[int, List[Tuple[str, Dict]]] = {D: [] for D in range(4, 11)}
    for nm, ev in diagnostic_set:
        D = ev["delta"]
        if 4 <= D <= 10:
            by_degree_diag[D].append((nm, ev))

    # 也给出全部样本按最大度分组（补充）
    by_degree_all: Dict[int, List[Dict]] = {D: [] for D in range(4, 11)}
    for ev in all_ev:
        if 4 <= ev["delta"] <= 10:
            by_degree_all[ev["delta"]].append(ev)

    # 代表图：D2>=13 或每个 D 组中的逃逸 A_exact 代表
    rep_names: List[str] = []
    for nm, ev in sorted(
        evaluations, key=lambda x: (x[1]["D2"], x[1]["A_exact"]), reverse=True
    ):
        if ev["D2"] >= 13 and nm not in rep_names:
            rep_names.append(nm)
    for D in range(4, 11):
        grp = by_degree_diag[D]
        if grp:
            nm, ev = max(grp, key=lambda x: (x[1]["A_exact"], x[1]["D2"]))
            if nm not in rep_names:
                rep_names.append(nm)
    reps = [(nm, ev_by_name[nm]) for nm in rep_names]

    # 非吹大最逼近 16 的样本（用图同构判定识别 C5 吹大，而非只看名称）
    non_blowup = [
        (nm, ev) for nm, ev in evaluations if not ev.get("is_c5_blowup", False)
    ]
    strongest = sorted(
        non_blowup, key=lambda x: (x[1]["strong_min"], x[1]["D2"], -x[1]["m"]), reverse=True
    )[:12]
    worst_non_blowup = strongest[0] if strongest else None

    # 再区分“非 C5 家族”（排除所有 C5 吹大与 C5 删边变体）
    non_c5_family = [(nm, ev) for nm, ev in non_blowup if not nm.startswith("C5")]
    strongest_non_c5 = sorted(
        non_c5_family,
        key=lambda x: (x[1]["strong_min"], x[1]["D2"], -x[1]["m"]),
        reverse=True,
    )[:12]
    worst_non_c5 = strongest_non_c5[0] if strongest_non_c5 else None

    # 搜索来源的非吹大高难图（D2>=13）
    search_high = sorted(
        [
            (nm, ev)
            for nm, ev in non_c5_family
            if families.get(nm) in ("search_D2", "search_escape") and ev["D2"] >= 13
        ],
        key=lambda x: (x[1]["D2"], x[1]["strong_min"]),
        reverse=True,
    )

    # 终端及报告生成
    lines: List[str] = []
    elapsed = time.time() - t0
    lines.append("# n=4（20 顶点无三角形图）初等上界探测报告\n")
    lines.append(
        f"- 生成脚本：`python/erdos23_tools/probe_n4.py`\n"
        f"- 生成时间：{time.strftime('%Y-%m-%d %H:%M:%S')}\n"
        f"- 目标：$N=20$ 顶点无三角形图，目标界 $D_2(G)\\le {TARGET_B}$\n"
        f"- 去重后 20 顶点样本总数：**{n20}**\n"
        f"- 精确 $D_2(G)$ 计算方式：纯 Python 按位切片大整数位并行（复用 $2^{{19}}$ 分划位平面；"
        f"约束最大割也直接复用该位平面，无需逐次枚举）\n"
        f"- 运行耗时：{elapsed:.2f} 秒\n"
    )

    lines.append("\n## 1. 样本概况、合法性审计与 $D_2(G)$ 分布\n")
    lines.append("### 1.1 家族构成\n")
    lines.append("| 家族 | 去重后样本数 |")
    lines.append("| :--- | :---: |")
    fam_labels = {
        "C5_blowup": "C5 吹大（含平衡/不平衡）",
        "C5_variant": "C5[4^5] 删边/补满扰动",
        "classical": "经典基底图（And(7)、Mycielski(Petersen)-v、Petersen 棱柱等）",
        "And_variant": "And(7) 删边/扰动",
        "Mycielski_variant": "Mycielski(Petersen) 变体",
        "Clebsch+4": "Clebsch+4 随机极大扩展",
        "Groetzsch+9": "Grötzsch+9 随机极大扩展",
        "prism_variant": "Petersen 棱柱变体",
        "circulant": "20 点无三角形 circulant/Cayley（全部穷举）",
        "C7_blowup": "C7 吹大",
        "odd_cycle_blowup": "C9/C11 奇圈吹大",
        "random_maximal": "随机极大无三角形图",
        "search_D2": "局部搜索/退火：最大化 D2",
        "search_escape": "局部搜索/退火：最大化四界最小值",
    }
    for fam, cnt in sorted(family_hist.items(), key=lambda x: (-x[1], x[0])):
        lines.append(f"| {fam_labels.get(fam, fam)} | {cnt} |")
    lines.append("")
    lines.append(
        f"- 全部 {n20} 个样本均严格通过 `is_triangle_free(G)` 断言。\n"
        f"- **合法性审计**：检查 14 个候选上界是否满足 $b(G)\\ge D_2(G)$，"
        f"违规记录数 = **{len(violations)}**。\n"
    )
    if violations:
        for nm, b, val, d2 in violations[:20]:
            lines.append(f"  - 违规：`{nm}` 的 `{b}` = {val} < $D_2$ = {d2}")
        lines.append("")

    lines.append("### 1.2 精确 $D_2(G)$ 分布\n")
    lines.append("| $D_2(G)$ | 图数量 |")
    lines.append("| :---: | :---: |")
    for d in sorted(d2_hist):
        lines.append(f"| {d} | {d2_hist[d]} |")
    lines.append("")
    lines.append(
        f"- $D_2(G)=16$ 样本数：{d2_hist.get(16, 0)}；"
        f"$D_2(G)=15$：{d2_hist.get(15, 0)}；"
        f"$D_2(G)\\ge 13$：{sum(v for k, v in d2_hist.items() if k >= 13)}\n"
        f"- 全部样本最大精确 $D_2(G)$ = **{max(ev['D2'] for ev in all_ev)}**"
        f"（目标阈值 16）。\n"
    )

    # 重点经典图
    lines.append("\n## 2. 重点经典图与最高难 Top-15 样本\n")
    lines.append("### 2.1 重点经典图核查\n")
    lines.append(
        "| 图 | $m$ | $\\Delta$ | $\\delta$ | $\\alpha$ | $D_2(G)$ | minB | "
        "A_exact | A_flip1 | I_exact | B_greedy | D_greedy | Rec_15_deg | EFPS_thm1 |"
    )
    lines.append(
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: | "
        + " | ".join([":---:"] * 8)
        + " |"
    )
    for nm in key_names:
        if nm not in ev_by_name:
            continue
        ev = ev_by_name[nm]
        lines.append(
            f"| {nm} | {ev['m']} | {ev['delta']} | {ev['min_deg']} | {ev['alpha']} | "
            f"**{ev['D2']}** | {ev['min_bound']} | {ev['A_exact']} | {ev['A_flip1']} | "
            f"{ev['I_exact']} | {ev['B_greedy']} | {ev['D_greedy']} | "
            f"{ev['Rec_15_deg']} | {ev['EFPS_thm1']} |"
        )
    lines.append("")

    lines.append("### 2.2 最高难 Top-15 样本总表（按 $D_2$ 降序、强上界最小值降序）\n")
    lines.append(
        "| 排名 | 图 | $m$ | $\\Delta$ | $\\delta$ | $\\alpha$ | $D_2$ | minB | "
        + " | ".join(BOUND_NAMES)
        + " |"
    )
    lines.append(
        "| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | "
        + " | ".join([":---:"] * len(BOUND_NAMES))
        + " |"
    )
    for rank, (nm, ev) in enumerate(top15, 1):
        vals = " | ".join(str(ev[b]) for b in BOUND_NAMES)
        lines.append(
            f"| {rank} | {nm} | {ev['m']} | {ev['delta']} | {ev['min_deg']} | "
            f"{ev['alpha']} | **{ev['D2']}** | {ev['min_bound']} | {vals} |"
        )
    lines.append("")

    # 上界表与覆盖
    lines.append("\n## 3. 14 个候选上界的全局表现与覆盖能力\n")
    lines.append(
        "| 上界 | 定义（简述） | 全集最大值 | $>16$ 样本数 | 单独覆盖全部（$\\le 16$） |"
    )
    lines.append("| :--- | :--- | :---: | :---: | :---: |")
    for b in BOUND_NAMES:
        extra = "（诊断，未 Lean 化）" if b == "Rec_19_diag" else ""
        lines.append(
            f"| `{b}`{extra} | {BOUND_DESC[b]} | {bound_max[b]} | "
            f"{bound_gt16[b]} | {'是' if bound_max[b] <= TARGET_B else '否'} |"
        )
    lines.append("")
    if single_covers:
        lines.append(
            "**单个即可把全部 20 顶点样本压到 $\\le16$ 的上界：** "
            + "、".join(f"`{b}`" for b in single_covers)
            + "\n"
        )
    else:
        lines.append("**没有任何单个候选上界能把全部 20 顶点样本压到 $\\le16$。**\n")
    if pair_covers:
        lines.append(
            f"**2-界组合可覆盖全部样本的组合数：{len(pair_covers)}**（列出全部）：\n"
        )
        for pair in pair_covers:
            lines.append("- `" + "` + `".join(pair) + "`")
        lines.append("")
    else:
        lines.append("**没有任何 2-界组合能把全部 20 顶点样本压到 $\\le16$。**\n")
    lines.append(
        f"14 个上界的最小覆盖组合大小（针对本样本集）= **{min_cover_size}**；"
        f"满足覆盖的最小组合共有 {len(min_cover_sols)} 个，列出前 30 个：\n"
    )
    for sol in min_cover_sols[:30]:
        lines.append("- " + " + ".join(f"`{b}`" for b in sol))
    if len(min_cover_sols) > 30:
        lines.append(f"- ...（其余 {len(min_cover_sols) - 30} 个略）")
    lines.append("")
    lines.append(
        "> 说明：以上覆盖结论仅针对本次构建的 20 顶点样本集，不替代对所有 20 顶点"
        "无三角形图的普遍证明；`Rec_19_diag` 依赖外部目录值 $a(19)=13$（OEIS A389646 / McKay，未在 Lean 形式化），"
        "仅作诊断指标。\n"
    )
    lines.append(
        "> `I_flip1` 中的 `max indep.` 按极大（inclusion-maximal）独立集枚举，"
        "覆盖所有极大独立集（从而也覆盖所有最大独立集）；`J_{I,y}` 取 "
        "$\\{x\\in N(y)\\cap(V\\setminus I):2d_{V\\setminus I}(x)>d_G(x)\\}$。"
        "`B_greedy`/`D_greedy` 对 5 种自然顺序（index、全局度降序/升序、残余度降序/升序）"
        "取最小，平局放左部；每种贪心结果本身就是一个显式二部划分，取最小仍为合法上界。\n"
    )

    # 按最大度分组
    lines.append("\n## 4. 按最大度 $D\\in\\{4,\\dots,10\\}$ 分组统计\n")
    lines.append(
        "### 4.1 诊断筛选集：$34\\le m\\le 78$ 且 `A_exact > 16`\n"
    )
    lines.append(
        f"符合筛选条件的 20 顶点样本数：**{len(diagnostic_set)}**。"
        "表中“$>16$ 数”为该上界在此组中严格大于 16 的样本数。\n"
    )
    lines.append(
        "| $D$ | 样本数 | max $D_2$ | "
        + " | ".join(f"{b} max / >16数" for b in diag_bounds)
        + " |"
    )
    lines.append(
        "| :---: | :---: | :---: | "
        + " | ".join([":---:"] * len(diag_bounds))
        + " |"
    )
    for D in range(4, 11):
        grp = by_degree_diag[D]
        if not grp:
            cells = [str(D), "0", "-"] + ["- / 0"] * len(diag_bounds)
            lines.append("| " + " | ".join(cells) + " |")
            continue
        evs = [ev for _, ev in grp]
        maxd2 = max(ev["D2"] for ev in evs)
        bs = []
        for b in diag_bounds:
            mx = max(ev[b] for ev in evs)
            cnt = sum(1 for ev in evs if ev[b] > TARGET_B)
            bs.append(f"{mx} / {cnt}")
        lines.append(
            f"| {D} | {len(grp)} | {maxd2} | " + " | ".join(bs) + " |"
        )
    lines.append("")

    # 补充：全部样本按 D 分组
    lines.append("### 4.2 补充：全部 20 顶点样本按 $D$ 分组（$4\\le D\\le10$）\n")
    lines.append(
        "| $D$ | 样本数 | max $D_2$ | max A_exact | max A_flip1 | max I_exact | max B_greedy | max D_greedy | max Rec_15_deg |"
    )
    lines.append("| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |")
    for D in range(4, 11):
        evs = by_degree_all[D]
        if not evs:
            lines.append(f"| {D} | 0 | - | - | - | - | - | - | - |")
            continue
        cols = [
            len(evs),
            max(ev["D2"] for ev in evs),
            max(ev["A_exact"] for ev in evs),
            max(ev["A_flip1"] for ev in evs),
            max(ev["I_exact"] for ev in evs),
            max(ev["B_greedy"] for ev in evs),
            max(ev["D_greedy"] for ev in evs),
            max(ev["Rec_15_deg"] for ev in evs),
        ]
        lines.append(f"| {D} | " + " | ".join(str(c) for c in cols) + " |")
    lines.append("")

    # 代表图诊断 + Lemma 2.3
    lines.append("### 4.3 代表图（$D_2\\ge13$ 或各 $D$ 组 A_exact 逃逸代表）与 Lemma 2.3 诊断\n")
    lines.append(
        "Lemma 2.3（`neighborhood_flip_bound`）在最大度顶点 $v$ 处（若多个取 $e(R_v)$ 最大者）"
        "记录实际左边 $\\sum_{x\\in R_v} r_x w_x$（$r_x=d_{R_v}(x)$，"
        "$w_x=\\max(0,2r_x-d_G(x))$）与右边 $|R_v|k$，其中按目标 $b=16$ 取 "
        "$e(R_v)=17+k$（若 $k<0$ 则 $\\neg\\mathrm{HasCut}(16)$ 假设下的该关系不触发，仅列数值）。"
        "各代表图的 14 个上界逐项数值见本小节末表。\n"
    )
    lines.append(
        "| 图 | $m$ | $\\Delta$ | $\\delta$ | $\\alpha$ | $D_2$ | A_ex | A_f1 | A_fopt | I_ex | I_f1 | B_gr | B_ex | D_gr | D_ex | Rec15 | Rec19 | Lemma左 | Lemma右 | $k$ | $v$ |"
    )
    lines.append(
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |"
    )
    for nm, ev in reps:
        ld = lemma_23_diag(ev["adj"])
        lines.append(
            f"| {nm} | {ev['m']} | {ev['delta']} | {ev['min_deg']} | {ev['alpha']} | "
            f"{ev['D2']} | {ev['A_exact']} | {ev['A_flip1']} | {ev['A_flip_opt']} | "
            f"{ev['I_exact']} | {ev['I_flip1']} | {ev['B_greedy']} | {ev['B_exact']} | "
            f"{ev['D_greedy']} | {ev['D_exact']} | {ev['Rec_15_deg']} | {ev['Rec_19_diag']} | "
            f"{ld['left']} | {ld['right']} | {ld['k']} | {ld['v']} |"
        )
    lines.append("")

    # 代表图各 14 上界完整值
    lines.append("#### 代表图 14 个上界完整数值\n")
    lines.append("| 图 | " + " | ".join(BOUND_NAMES) + " |")
    lines.append("| :--- | " + " | ".join([":---:"] * len(BOUND_NAMES)) + " |")
    for nm, ev in reps:
        lines.append(
            f"| {nm} | " + " | ".join(str(ev[b]) for b in BOUND_NAMES) + " |"
        )
    lines.append("")

    # 逃逸分析
    lines.append("\n## 5. 逃逸分析\n")
    escape_bounds = [
        "A_exact",
        "A_flip1",
        "B_greedy",
        "D_greedy",
        "I_exact",
        "EFPS_thm1",
    ]
    for b in escape_bounds:
        top, total = top_by_bound(evaluations, b, top_n=10)
        lines.append(f"\n### `{b} > 16`（共 {total} 个样本；列出最硬前 10 个）\n")
        if not top:
            lines.append("无满足 `>16` 的样本。\n")
            continue
        lines.append(
            "| 图 | " + b + " | $D_2$ | $m$ | $\\Delta$ | $\\delta$ | $\\alpha$ |"
        )
        lines.append("| :--- | :---: | :---: | :---: | :---: | :---: | :---: |")
        for nm, ev in top:
            lines.append(
                f"| {nm} | **{ev[b]}** | {ev['D2']} | {ev['m']} | {ev['delta']} | "
                f"{ev['min_deg']} | {ev['alpha']} |"
            )
        lines.append("")

    # 所有强上界仍逼近 16 的非吹大样本
    lines.append("### 5.1 非同构于 C5 吹大样本中最逼近 16 的强上界表现\n")
    lines.append(
        "强上界集合取 {A_exact, A_flip1, A_flip_opt, I_exact, I_flip1, "
        "B_greedy, B_exact, D_greedy, D_exact, Rec_15_deg}。"
        "C5 吹大按图同构判定识别（包括两个与 C5[4^5] 同构的 8-正则 circulant 标号副本）。"
        "下表列出非同构于 C5 吹大的样本中 `strong_min` 最大的前 12 个（按 strong_min、D2 降序）：\n"
    )
    lines.append(
        "| 图 | strong_min | $D_2$ | $m$ | $\\Delta$ | $\\delta$ | $\\alpha$ | minB |"
    )
    lines.append("| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |")
    for nm, ev in strongest:
        lines.append(
            f"| {nm} | **{ev['strong_min']}** | {ev['D2']} | {ev['m']} | "
            f"{ev['delta']} | {ev['min_deg']} | {ev['alpha']} | {ev['min_bound']} |"
        )
    lines.append("")
    if worst_non_blowup is not None:
        wname, wev = worst_non_blowup
        lines.append(
            f"在全部非同构于 C5 吹大的样本中，最逼近 16 的是 `{wname}`："
            f"strong_min = **{wev['strong_min']}**，$D_2={wev['D2']}$，"
            f"$m={wev['m']}$，$\\Delta={wev['delta']}$，$\\delta={wev['min_deg']}$，"
            f"$\\alpha={wev['alpha']}$。\n"
        )
        if wev["strong_min"] > TARGET_B:
            lines.append("它使上述全部强上界均仍 $>16$。\n")
        else:
            lines.append(
                "没有非同构于 C5 吹大的样本使全部强上界均 $>16$；"
                "但该样本已把所有强上界压到不低于 "
                f"{wev['strong_min']}（最接近 16），仍给出其边表与邻接矩阵供参考：\n"
            )
        lines.append(
            "- 边表：`" + ", ".join(f"({u},{v})" for u, v in edge_list_simple(wev["adj"])) + "`\n"
        )
        lines.append("\n邻接矩阵：\n")
        lines.append("```text")
        lines.extend(adjacency_matrix_lines(wev["adj"]))
        lines.append("```\n")

    if worst_non_c5 is not None:
        wname, wev = worst_non_c5
        lines.append(
            f"若严格排除所有名称以 `C5` 开头的吹大/删边变体（即真正的非 C5 家族样本），"
            f"最逼近 16 的是 `{wname}`：strong_min = **{wev['strong_min']}**，"
            f"$D_2={wev['D2']}$，$m={wev['m']}$，$\\Delta={wev['delta']}$，"
            f"$\\alpha={wev['alpha']}$。\n"
        )
        if wev["strong_min"] > TARGET_B:
            lines.append("它使全部强上界均仍 $>16$。\n")
        else:
            lines.append(
                "没有任何非 C5 家族样本使全部强上界均 $>16$。"
                "下面给出其边表与邻接矩阵供后续理论分析：\n"
            )
        lines.append(
            "- 边表：`" + ", ".join(f"({u},{v})" for u, v in edge_list_simple(wev["adj"])) + "`\n"
        )
        lines.append("\n邻接矩阵：\n")
        lines.append("```text")
        lines.extend(adjacency_matrix_lines(wev["adj"]))
        lines.append("```\n")

    lines.append("### 5.2 搜索找到的非 C5 家族高难图（$D_2\\ge13$）\n")
    if search_high:
        lines.append(
            "| 图 | $D_2$ | strong_min | $m$ | $\\Delta$ | $\\delta$ | $\\alpha$ | 来源 |"
        )
        lines.append("| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |")
        for nm, ev in search_high:
            lines.append(
                f"| {nm} | **{ev['D2']}** | {ev['strong_min']} | {ev['m']} | "
                f"{ev['delta']} | {ev['min_deg']} | {ev['alpha']} | {families.get(nm, '')} |"
            )
        lines.append("")
        # 为首个搜索高难图也给出边表
        snm, sev = search_high[0]
        lines.append(f"`{snm}` 的边表：\n")
        lines.append(
            "`" + ", ".join(f"({u},{v})" for u, v in edge_list_simple(sev["adj"])) + "`\n"
        )
    else:
        lines.append("本次搜索未找到 $D_2\\ge13$ 的非 C5 家族样本。\n")

    # 搜索记录与策略
    lines.append("\n## 6. 搜索与构造说明\n")
    lines.append(
        "- **精确 $D_2$ 计算**：将 19 个自由顶点的 $2^{19}=524288$ 个分划编码为大整数"
        "位索引，对每条边生成割指示大整数，位切片加法得到所有分划割值的二进制位平面；"
        "最大值查询通过从高到低筛选位集完成。约束最大割通过同一组位平面加约束位集过滤，"
        "并利用全局左右补色对称处理固定顶点 19。\n"
        "- **爆炸/删边变体**：平衡与全部 5 部正整数分拆的 $C_5$ 吹大、$C_5[4^5]$ 删 1~6 条边、"
        "删边后随机补满至极大；And(7)、Mycielski(Petersen)、Petersen 棱柱类似扰动；"
        "Clebsch+4 与 Grötzsch+9 随机极大扩展；穷举全部 106 个 20 点无三角形 circulant 图；"
        "C7/C9/C11 奇圈吹大；随机极大与带偏置随机极大图。\n"
        "- **模拟退火**：状态空间为极大无三角形图，邻域为随机删 1~3 条边后随机补至极大；"
        "目标 1 最大化精确 $D_2(G)$；目标 2 在 $34\\le m\\le78$ 内最大化 "
        "`min(B_greedy, D_greedy, A_flip1, I_exact)`。实现中无论候选是否被接受，"
        "只要其得分优于历史最优就立即更新 `best`（修复 `best` 更新 bug）。\n"
    )
    for note in search_notes:
        lines.append(f"- {note}")
    lines.append("")

    repo_root = Path(__file__).resolve().parents[2]
    report_path = repo_root / "docs" / "n4_probe_report.md"
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text("\n".join(lines), encoding="utf-8")

    # ---------------- 终端摘要 ----------------
    print("=" * 78)
    print("Erdős #23 n=4 探测摘要")
    print("=" * 78)
    print(f"20 顶点样本数（去重后）：{n20}，总耗时 {time.time()-t0:.2f}s")
    print("家族构成：", dict(sorted(family_hist.items(), key=lambda x: (-x[1], x[0]))))
    print("D2 分布：", dict(sorted(d2_hist.items())))
    print(f"合法性审计违规数：{len(violations)}")
    if violations:
        print("  前 5 个违规：", violations[:5])
    print("重点经典图：")
    for nm in key_names:
        if nm in ev_by_name:
            ev = ev_by_name[nm]
            print(
                f"  {nm:24s} m={ev['m']:3d} D={ev['delta']} d={ev['min_deg']} "
                f"alpha={ev['alpha']} D2={ev['D2']} minB={ev['min_bound']}"
            )
    print("14 个上界最大值 / >16 样本数：")
    for b in BOUND_NAMES:
        print(f"  {b:14s} max={bound_max[b]:3d}  >16:{bound_gt16[b]:3d}")
    print("单独覆盖全部样本(<=16)：", single_covers)
    print(f"2-界组合覆盖数：{len(pair_covers)}；最小覆盖组合大小：{min_cover_size}")
    for sol in min_cover_sols[:8]:
        print("   ", sol)
    print(f"诊断筛选集 (34<=m<=78, A_exact>16) 样本数：{len(diagnostic_set)}")
    for D in range(4, 11):
        grp = by_degree_diag[D]
        if grp:
            evs = [ev for _, ev in grp]
            print(
                f"  D={D}: n={len(grp):2d}, maxD2={max(ev['D2'] for ev in evs):2d}, "
                f"maxA_exact={max(ev['A_exact'] for ev in evs):2d}, "
                f"maxA_flip1={max(ev['A_flip1'] for ev in evs):2d}, "
                f"maxI_exact={max(ev['I_exact'] for ev in evs):2d}, "
                f"maxRec15={max(ev['Rec_15_deg'] for ev in evs):2d}"
            )
    print("搜索记录：")
    for note in search_notes:
        print("  " + note)
    if worst_non_blowup is not None:
        nm, ev = worst_non_blowup
        print(
            f"最逼近16的非C5吹大样本（严格非同构）：{nm} strong_min={ev['strong_min']} "
            f"D2={ev['D2']} m={ev['m']} D={ev['delta']}"
        )
    if worst_non_c5 is not None:
        nm, ev = worst_non_c5
        print(
            f"最逼近16的非C5家族样本：{nm} strong_min={ev['strong_min']} "
            f"D2={ev['D2']} m={ev['m']} D={ev['delta']}"
        )
    if search_high:
        print("搜索找到的非C5家族 D2>=13 图：", [(nm, ev["D2"], ev["strong_min"]) for nm, ev in search_high])
    print(f"报告已写入：{report_path}")
    print("=" * 78)


if __name__ == "__main__":
    main()
