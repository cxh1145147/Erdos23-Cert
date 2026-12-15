#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Erdős Problem #23, n=3（15 顶点无三角形图）初等上界探测脚本。

仅使用 Python 标准库。目标：
  1. 用位掩码精确计算任意 N<=15 无三角形图的最小二分删边数 D2(G)；
  2. 实现并评测一组在 Lean 4 中易于形式化的初等上界；
  3. 构造 / 搜索高难度 15 顶点无三角形图；
  4. 输出报告到 docs/n3_probe_report.md，并在终端打印摘要。

运行：
    python python/erdos23_tools/probe_n3.py
"""

from __future__ import annotations

import random
import time
from pathlib import Path
from typing import Dict, Iterable, List, Sequence, Tuple

# ---------------------------------------------------------------------------
# 基础图工具（邻接表用 int 位掩码表示：adj[v] 的第 u 位为 1 表示边 vu）
# ---------------------------------------------------------------------------

Adj = List[int]


def make_adj(n: int, edges: Iterable[Tuple[int, int]]) -> Adj:
    adj = [0] * n
    for u, v in edges:
        if u == v:
            raise ValueError(f"自环: {u}")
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
    """两个点集之间的边数（要求 mask_a 与 mask_b 不交时不会重复计数）。"""
    total = 0
    m = mask_a
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        total += (adj[u] & mask_b).bit_count()
        m ^= lsb
    return total


def induced_adj(adj: Adj, keep_vertices: Sequence[int]) -> Adj:
    """取诱导子图并按 keep_vertices 顺序重新编号。"""
    k = len(keep_vertices)
    pos = {v: i for i, v in enumerate(keep_vertices)}
    new_adj = [0] * k
    for i, u in enumerate(keep_vertices):
        out = 0
        for j, v in enumerate(keep_vertices):
            if i != j and (adj[u] >> v) & 1:
                out |= 1 << j
        new_adj[i] = out
    return new_adj


# ---------------------------------------------------------------------------
# 1. 精确最小二分删边数 D2(G) = |E| - MaxCut(G)
# ---------------------------------------------------------------------------

def max_cut_exact(adj: Adj) -> int:
    """
    枚举 2^{n-1} 个二部划分（固定最后一个顶点在右部），位运算精确求最大割。
    利用递推 cut(S ∪ {i}) = cut(S) + deg(i) - 2|N(i) ∩ S|。
    """
    n = len(adj)
    if n == 0:
        return 0
    deg = [a.bit_count() for a in adj]
    size = 1 << (n - 1)
    cut = [0] * size
    best = 0
    for mask in range(1, size):
        lsb = mask & -mask
        i = lsb.bit_length() - 1
        prev = mask ^ lsb
        c = cut[prev] + deg[i] - 2 * (adj[i] & prev).bit_count()
        cut[mask] = c
        if c > best:
            best = c
    return best


def min_bipartization(adj: Adj) -> int:
    """最小删边数 D2(G)：删去最少多少条边可使图成为二分图。"""
    return num_edges(adj) - max_cut_exact(adj)


# ---------------------------------------------------------------------------
# 带约束的最大割（固定一部分点放在左/右部，自由点枚举）
# ---------------------------------------------------------------------------

def constrained_max_cut(adj: Adj, left_mask: int, right_mask: int) -> int:
    """
    固定 left_mask 中的点在左部、right_mask 中的点在右部，其余自由点
    枚举最优放置，返回最大保留边数（最大割）。
    """
    n = len(adj)
    full = (1 << n) - 1
    if left_mask & right_mask:
        raise ValueError("left_mask 与 right_mask 相交")
    free_mask = full & ~(left_mask | right_mask)
    free_vertices: List[int] = []
    m = free_mask
    while m:
        lsb = m & -m
        free_vertices.append(lsb.bit_length() - 1)
        m ^= lsb
    k = len(free_vertices)

    cut_fixed = edges_between(adj, left_mask, right_mask)
    base = cut_fixed + edges_between(adj, left_mask, free_mask)

    if k == 0:
        return base

    deg_l = [0] * k
    deg_r = [0] * k
    deg_f = [0] * k
    local_adj = [0] * k
    local_pos = {v: i for i, v in enumerate(free_vertices)}
    for i, v in enumerate(free_vertices):
        deg_l[i] = (adj[v] & left_mask).bit_count()
        deg_r[i] = (adj[v] & right_mask).bit_count()
        deg_f[i] = (adj[v] & free_mask).bit_count()
        nb = adj[v] & free_mask
        loc = 0
        while nb:
            lsb = nb & -nb
            w = lsb.bit_length() - 1
            loc |= 1 << local_pos[w]
            nb ^= lsb
        local_adj[i] = loc

    size = 1 << k
    cut = [0] * size
    cut[0] = base
    best = base
    # 递推：把自由点 i 从右部移到左部
    # delta = deg_r - deg_l + deg_f - 2 * |N_F(i) ∩ S_prev|
    delta0 = [deg_r[i] - deg_l[i] + deg_f[i] for i in range(k)]
    for mask in range(1, size):
        lsb = mask & -mask
        i = lsb.bit_length() - 1
        prev = mask ^ lsb
        c = cut[prev] + delta0[i] - 2 * (local_adj[i] & prev).bit_count()
        cut[mask] = c
        if c > best:
            best = c
    return best


def greedy_constrained_cut(
    adj: Adj, left_mask: int, right_mask: int, order_key: str = "deg_desc"
) -> int:
    """
    固定 left/right，自由点按给定顺序逐点贪心放置：放到当前异侧邻居更多的
    一侧；平局放左部。返回最终割边数（用于构造可行二部划分，因此给出上界）。
    """
    n = len(adj)
    full = (1 << n) - 1
    free_mask = full & ~(left_mask | right_mask)
    free_vertices: List[int] = []
    m = free_mask
    while m:
        lsb = m & -m
        free_vertices.append(lsb.bit_length() - 1)
        m ^= lsb
    if order_key == "deg_desc":
        free_vertices.sort(key=lambda v: (-adj[v].bit_count(), v))
    elif order_key == "deg_asc":
        free_vertices.sort(key=lambda v: (adj[v].bit_count(), v))
    elif order_key == "index":
        free_vertices.sort()
    else:
        raise ValueError(order_key)

    left = left_mask
    right = right_mask
    for v in free_vertices:
        gain_left = (adj[v] & right).bit_count()
        gain_right = (adj[v] & left).bit_count()
        if gain_left >= gain_right:
            left |= 1 << v
        else:
            right |= 1 << v
    return edges_between(adj, left, right)


# ---------------------------------------------------------------------------
# 2. 初等上界
# ---------------------------------------------------------------------------

def bound_A_exact(adj: Adj) -> int:
    """Bound A: min_v e(G[V \\ (N(v) ∪ {v})])。"""
    n = len(adj)
    full = (1 << n) - 1
    best = num_edges(adj)
    for v in range(n):
        rem = full & ~(adj[v] | (1 << v))
        val = induced_edges(adj, rem)
        if val < best:
            best = val
    return best


def bound_A_coarse(adj: Adj) -> int:
    """Bound A 的粗糙解析版：floor((n - 1 - Δ)^2 / 4)（Mantel；n=15 时为 (14-Δ)^2/4）。"""
    n = len(adj)
    delta = max(degrees(adj)) if n else 0
    rem = max(0, (n - 1) - delta)
    return (rem * rem) // 4


def bound_B_avg(adj: Adj) -> int:
    """Bound B 精确平均版：min_{uv∈E} floor((e - e(N(u), N(v))) / 2)。"""
    n = len(adj)
    m = num_edges(adj)
    best = m
    for u, v in edge_list_simple(adj):
        nu = adj[u]  # N(u)（含 v）
        nv = adj[v]  # N(v)（含 u）
        # N(u), N(v) 在无三角形图中不交；e_between 按无向计数（u∈N(v), v∈N(u)
        # 使两条方向分属不同端点，恰好各计一次）
        e_uv = edges_between(adj, nu, nv)
        val = (m - e_uv) // 2
        if val < best:
            best = val
    return best


def bound_B_exact(adj: Adj) -> int:
    """
    Bound B 残余最佳划分版：对每条边 uv，固定 N(u) 在左、N(v) 在右，
    在 R = V \\ (N(u) ∪ N(v))（含 u, v）上取最优分配。
    """
    n = len(adj)
    m = num_edges(adj)
    best = m
    full = (1 << n) - 1
    for u, v in edge_list_simple(adj):
        left = adj[u]
        right = adj[v]
        # 无三角形时 left ∩ right = ∅；否则退化处理
        if left & right:
            left &= ~right
        cut = constrained_max_cut(adj, left, right)
        val = m - cut
        if val < best:
            best = val
    return best


def bound_B_greedy(adj: Adj) -> int:
    """Bound B 残余逐点贪心版（对每条边 uv，两种顺序取小）。"""
    n = len(adj)
    m = num_edges(adj)
    best = m
    for u, v in edge_list_simple(adj):
        left = adj[u]
        right = adj[v]
        if left & right:
            left &= ~right
        for key in ("deg_desc", "deg_asc"):
            cut = greedy_constrained_cut(adj, left, right, key)
            val = m - cut
            if val < best:
                best = val
    return best


def bound_C_half(adj: Adj) -> int:
    """Bound C 平凡贪心版：floor(e(G) / 2)。"""
    return num_edges(adj) // 2


def bound_C_ind(adj: Adj) -> int:
    """
    Bound C 单独立集上界：min_{I 独立集} e(G[V \\ I])。
    同时返回最大独立集大小 alpha（用于报告）。
    """
    n = len(adj)
    full = (1 << n) - 1
    size = 1 << n
    ec = [0] * size
    for mask in range(1, size):
        lsb = mask & -mask
        i = lsb.bit_length() - 1
        prev = mask ^ lsb
        ec[mask] = ec[prev] + (adj[i] & prev).bit_count()

    best = ec[full]
    alpha = 0
    # 逐 mask 判断独立集（递推：prev 独立且 i 与 prev 无边）
    indep = bytearray(size)
    indep[0] = 1
    for mask in range(1, size):
        lsb = mask & -mask
        i = lsb.bit_length() - 1
        prev = mask ^ lsb
        if indep[prev] and (adj[i] & prev) == 0:
            indep[mask] = 1
            val = ec[full ^ mask]
            if val < best:
                best = val
            bc = mask.bit_count()
            if bc > alpha:
                alpha = bc
    return best, alpha


def bound_D_avg(adj: Adj) -> int:
    """
    Bound D 平均版（题面公式）：
    min_v floor((e(G) - e(N(v), V \\ N(v))) / 2)。
    """
    n = len(adj)
    m = num_edges(adj)
    full = (1 << n) - 1
    best = m
    for v in range(n):
        nv = adj[v]
        outside = full & ~nv
        e_cross = edges_between(adj, nv, outside)
        val = (m - e_cross) // 2
        if val < best:
            best = val
    return best


def bound_D_avg_tight(adj: Adj) -> int:
    """
    Bound D 平均版（更紧的一行证明）：固定 N(v) 左、v 右，其余随机放置，
    期望删边数 = (e(G) - deg(v)) / 2，故 min_v floor((e - deg(v))/2)。
    """
    n = len(adj)
    m = num_edges(adj)
    best = m
    for v in range(n):
        val = (m - adj[v].bit_count()) // 2
        if val < best:
            best = val
    return best


def bound_D_exact(adj: Adj) -> int:
    """
    Bound D 残余最佳划分版：对每个 v，固定 N(v) 在左、v 在右，
    在其余点上取最优分配。
    """
    n = len(adj)
    m = num_edges(adj)
    best = m
    for v in range(n):
        left = adj[v]
        right = 1 << v
        cut = constrained_max_cut(adj, left, right)
        val = m - cut
        if val < best:
            best = val
    return best


def bound_D_greedy(adj: Adj) -> int:
    """Bound D 逐点贪心版：对每个 v，固定 N(v) 左、v 右，其余点贪心放置。"""
    n = len(adj)
    m = num_edges(adj)
    best = m
    for v in range(n):
        left = adj[v]
        right = 1 << v
        for key in ("deg_desc", "deg_asc"):
            cut = greedy_constrained_cut(adj, left, right, key)
            val = m - cut
            if val < best:
                best = val
    return best


def bound_E_degeneracy(adj: Adj) -> int:
    """
    Bound E 极小度删点归纳（贪心顺序）：
    按当前最小度依次删点 v_1,...,v_n，记删点时在当前图中的度为 d_i，
    则 D2(G) <= Σ floor(d_i / 2)。
    """
    n = len(adj)
    active = (1 << n) - 1
    total = 0
    while active:
        best_v = -1
        best_d = 10**9
        m = active
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            d = (adj[v] & active & ~(1 << v)).bit_count()
            if d < best_d:
                best_d = d
                best_v = v
            m ^= lsb
        total += best_d // 2
        active &= ~(1 << best_v)
    return total


def bound_E_opt_order(adj: Adj) -> int:
    """
    Bound E 最优删点顺序（子集 DP）：
    F(∅)=0, F(S)=min_{v∈S}( F(S\\{v}) + floor(deg_{G[S]}(v)/2) )。
    对任意删点顺序都有 D2(G) <= Σ floor(d_i/2)，取最优顺序得到有效上界。
    """
    n = len(adj)
    full = (1 << n) - 1
    inf = 10**9
    f = [inf] * (1 << n)
    f[0] = 0
    for mask in range(1, full + 1):
        best = inf
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            prev = mask ^ lsb
            d = (adj[v] & prev).bit_count()
            val = f[prev] + d // 2
            if val < best:
                best = val
            m ^= lsb
        f[mask] = best
    return f[full]


def bound_E_rec_step(adj: Adj) -> int:
    """
    Bound E 单步归纳上界：min_v ( D2(G-v) + floor(deg_G(v) / 2) )。
    其中 D2(G-v) 精确计算（n-1 顶点）。
    """
    n = len(adj)
    best = num_edges(adj)
    for v in range(n):
        keep = [u for u in range(n) if u != v]
        sub = induced_adj(adj, keep)
        val = min_bipartization(sub) + adj[v].bit_count() // 2
        if val < best:
            best = val
    return best


# ---------------------------------------------------------------------------
# 图构造
# ---------------------------------------------------------------------------

def cycle_graph(k: int) -> Adj:
    edges = [(i, (i + 1) % k) for i in range(k)]
    return make_adj(k, edges)


def c5_blowup(parts: Sequence[int]) -> Adj:
    """C5 的 blow-up：第 i 个独立部大小 parts[i]，部之间按 C5 相邻连完全二部图。"""
    assert len(parts) == 5
    offsets = [0]
    for p in parts:
        offsets.append(offsets[-1] + p)
    n = offsets[-1]
    edges: List[Tuple[int, int]] = []
    for i in range(5):
        j = (i + 1) % 5
        for a in range(offsets[i], offsets[i + 1]):
            for b in range(offsets[j], offsets[j + 1]):
                edges.append((a, b))
    return make_adj(n, edges)


def petersen_graph() -> Adj:
    edges: List[Tuple[int, int]] = []
    # 外 5-圈 0..4
    for i in range(5):
        edges.append((i, (i + 1) % 5))
    # 内 5-星 5..9：i 连到 i+2
    for i in range(5):
        edges.append((5 + i, 5 + (i + 2) % 5))
    # 辐条
    for i in range(5):
        edges.append((i, 5 + i))
    return make_adj(10, edges)


def groetzsch_graph() -> Adj:
    """Mycielski(C5)：11 顶点、20 边、无三角形、4-色。"""
    edges: List[Tuple[int, int]] = []
    # 原 C5: 0..4
    for i in range(5):
        edges.append((i, (i + 1) % 5))
    # 复制点 u_i = 5+i，连到 v_i 的所有邻点
    for i in range(5):
        for j in ((i - 1) % 5, (i + 1) % 5):
            edges.append((5 + i, j))
    # 顶点 w = 10，连到所有 u_i
    for i in range(5):
        edges.append((10, 5 + i))
    return make_adj(11, edges)


def clebsch_graph() -> Adj:
    """
    Clebsch 图：16 个 [5] 的偶子集，两顶点相邻当对称差大小为 4。
    5-正则、40 边、无三角形、4-色。"""
    verts = [m for m in range(32) if m.bit_count() % 2 == 0]
    assert len(verts) == 16
    n = 16
    edges: List[Tuple[int, int]] = []
    for i in range(n):
        for j in range(i + 1, n):
            if (verts[i] ^ verts[j]).bit_count() == 4:
                edges.append((i, j))
    return make_adj(n, edges)


def delete_vertex(adj: Adj, v: int) -> Adj:
    keep = [u for u in range(len(adj)) if u != v]
    return induced_adj(adj, keep)


def add_isolated(adj: Adj, k: int) -> Adj:
    n = len(adj)
    return list(adj) + [0] * k


def random_maximal_triangle_free(
    n: int,
    rng: random.Random,
    base_adj: Adj | None = None,
    restrict_new_only: bool = False,
    base_n: int = 0,
) -> Adj:
    """
    随机极大无三角形图：从 base_adj（可含孤立新点）出发，反复随机加入
    不产生三角形的边直到极大。
    restrict_new_only=True 时只允许加入至少一个端点在 base_n 之后的边。
    """
    if base_adj is None:
        adj = [0] * n
        base_n = 0
    else:
        adj = list(base_adj)
        if len(adj) < n:
            adj += [0] * (n - len(adj))
    all_pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    while True:
        cands = []
        for i, j in all_pairs:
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
    """在已有图上加 (total_n - n) 个新点，随机极大无三角扩展（保留原图诱导）。"""
    base_n = len(adj)
    out = []
    for _ in range(trials):
        out.append(
            random_maximal_triangle_free(
                total_n, rng, base_adj=adj, restrict_new_only=True, base_n=base_n
            )
        )
    return out


# ---------------------------------------------------------------------------
# 邻域交换局部搜索
# ---------------------------------------------------------------------------

def make_maximal_after_deletion(
    adj: Adj, deleted_edge: Tuple[int, int], rng: random.Random, must_add_new: bool = True
) -> Adj:
    """删除一条边后，随机补边直到极大无三角形图。"""
    n = len(adj)
    a = list(adj)
    u, v = deleted_edge
    a[u] &= ~(1 << v)
    a[v] &= ~(1 << u)
    if not must_add_new:
        return a
    while True:
        cands = []
        for i in range(n):
            for j in range(i + 1, n):
                if (a[i] >> j) & 1:
                    continue
                if a[i] & a[j]:
                    continue
                cands.append((i, j))
        if not cands:
            break
        # 随机补 1 条或全部：若全部补满会回到原图附近，这里补满后仍可能不同
        i, j = rng.choice(cands)
        a[i] |= 1 << j
        a[j] |= 1 << i
    return a


def hill_climb(
    start: Adj,
    rng: random.Random,
    score_fn,
    iterations: int,
    temperature: float = 0.0,
    cache: Dict[Tuple[int, ...], Tuple] | None = None,
) -> Tuple[Adj, tuple]:
    """
    在极大无三角形图空间中做局部搜索：
      邻域：删一条边，再随机补边至极大。
    先走随机删边再补满，可能步子较大；为增加局部性，也加入“删边后先尝试
    补一条不同的边再继续补满”。
    """
    n = len(start)
    cur = list(start)
    cur_val = score_fn(cur)
    best = list(cur)
    best_val = cur_val

    for it in range(iterations):
        es = edge_list_simple(cur)
        if not es:
            break
        e = rng.choice(es)
        nxt = make_maximal_after_deletion(cur, e, rng)
        if not is_triangle_free(nxt):
            continue
        nxt_val = score_fn(nxt)
        accept = False
        if nxt_val >= cur_val:
            accept = True
        elif temperature > 0:
            # 简单标量退火
            diff = float(nxt_val) - float(cur_val)
            if rng.random() < pow(2.718281828, diff / max(temperature, 1e-9)):
                accept = True
        if accept:
            cur = nxt
            cur_val = nxt_val
            if cur_val > best_val:
                best = list(cur)
                best_val = cur_val
    return best, best_val


def refill_random_maximal(adj: Adj, rng: random.Random) -> Adj:
    """在当前无三角形图上随机补边直到极大。"""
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


def mutate_maximal(adj: Adj, rng: random.Random) -> Adj:
    """随机删 1~2 条边后随机补边至极大无三角形图。"""
    a = list(adj)
    es = edge_list_simple(a)
    if not es:
        return a
    k = 1 if rng.random() < 0.75 else min(2, len(es))
    for u, v in rng.sample(es, k):
        a[u] &= ~(1 << v)
        a[v] &= ~(1 << u)
    return refill_random_maximal(a, rng)


def anneal_max_D2(
    start: Adj,
    rng: random.Random,
    iterations: int,
    t0: float = 1.5,
) -> Tuple[Adj, int]:
    """模拟退火，最大化 D2(G)（次要项为边数）。"""
    cur = list(start)
    cur_d2 = min_bipartization(cur)
    best = list(cur)
    best_d2 = cur_d2
    temp = t0
    for it in range(iterations):
        nxt = mutate_maximal(cur, rng)
        d2 = min_bipartization(nxt)
        # 次要目标：边数（浮点化）
        delta = (d2 - cur_d2) + 1e-4 * (num_edges(nxt) - num_edges(cur))
        if d2 > best_d2:
            best = list(nxt)
            best_d2 = d2
        if delta >= 0 or rng.random() < pow(2.718281828, delta / max(temp, 1e-6)):
            cur = nxt
            cur_d2 = d2
        temp *= 0.985
    return best, best_d2


# ---------------------------------------------------------------------------
# 评测与报告
# ---------------------------------------------------------------------------

# 经过有效性校验的初等上界（要求对任意无三角形图 b(G) >= D2(G)）
BOUND_NAMES = [
    "A_exact",
    "A_coarse",
    "B_avg",
    "B_exact",
    "B_greedy",
    "C_half",
    "C_ind",
    "D_avg_tight",
    "D_exact",
    "D_greedy",
    "E_degeneracy",
    "E_opt_order",
    "E_rec_step",
]

BOUND_DESC = {
    "A_exact": r"$\min_v e(G[V\setminus(N(v)\cup\{v\})])$",
    "A_coarse": r"$\lfloor(14-\Delta)^2/4\rfloor$",
    "B_avg": r"$\min_{uv\in E}\lfloor(e(G)-e(N(u),N(v)))/2\rfloor$",
    "B_exact": r"边 $uv$ 固定 $N(u)$ 左、$N(v)$ 右，残余最优划分",
    "B_greedy": r"边 $uv$ 固定 $N(u)$ 左、$N(v)$ 右，残余贪心",
    "C_half": r"$\lfloor e(G)/2\rfloor$",
    "C_ind": r"$\min_{I\ \mathrm{ind.}} e(G[V\setminus I])$",
    "D_avg_tight": r"$\min_v\lfloor(e(G)-\deg(v))/2\rfloor$（修正后的合法平均界）",
    "D_exact": r"点 $v$ 固定 $N(v)$ 左、$v$ 右，残余最优划分",
    "D_greedy": r"点 $v$ 固定 $N(v)$ 左、$v$ 右，残余贪心",
    "E_degeneracy": r"极小度删点归纳 $\sum\lfloor d_i/2\rfloor$（贪心序）",
    "E_opt_order": r"最优删点序 $\min\sum\lfloor d_i/2\rfloor$（子集 DP）",
    "E_rec_step": r"$\min_v(D_2(G-v)+\lfloor\deg(v)/2\rfloor)$",
}


def evaluate_all_bounds(adj: Adj, cache: Dict[Tuple[int, ...], Dict]) -> Dict:
    key = tuple(adj)
    if key in cache:
        return cache[key]
    m = num_edges(adj)
    degs = sorted(degrees(adj), reverse=True)
    val: Dict = {"n": len(adj), "m": m, "deg_seq": degs, "adj": list(adj)}
    val["D2"] = min_bipartization(adj)
    val["A_exact"] = bound_A_exact(adj)
    val["A_coarse"] = bound_A_coarse(adj)
    val["B_avg"] = bound_B_avg(adj)
    val["B_exact"] = bound_B_exact(adj)
    val["B_greedy"] = bound_B_greedy(adj)
    val["C_half"] = bound_C_half(adj)
    cind, alpha = bound_C_ind(adj)
    val["C_ind"] = cind
    val["alpha"] = alpha
    # 题面给出的 Bound D 平均公式：保留用于有效性审计
    val["D_avg_formula"] = bound_D_avg(adj)
    val["D_avg_tight"] = bound_D_avg_tight(adj)
    val["D_exact"] = bound_D_exact(adj)
    val["D_greedy"] = bound_D_greedy(adj)
    val["E_degeneracy"] = bound_E_degeneracy(adj)
    val["E_opt_order"] = bound_E_opt_order(adj)
    val["E_rec_step"] = bound_E_rec_step(adj)
    val["min_bound"] = min(val[b] for b in BOUND_NAMES)
    cache[key] = val
    return val


def adjacency_matrix_lines(adj: Adj) -> List[str]:
    n = len(adj)
    lines = []
    for i in range(n):
        row = "".join(
            "1" if (adj[i] >> j) & 1 else "0" for j in range(n)
        )
        lines.append(row)
    return lines


def degree_sequence_str(degs: Sequence[int]) -> str:
    return "[" + ",".join(str(d) for d in degs) + "]"


def find_min_cover_subsets(
    evaluations: Sequence[Dict], bounds: Sequence[str], threshold: int
) -> Tuple[int, List[List[str]]]:
    """
    找出最小大小的上界子集 S，使得对所有测试图 G，
    min_{b∈S} b(G) <= threshold。返回 (最小大小, 所有最小覆盖子集)。
    """
    from itertools import combinations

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


# ---------------------------------------------------------------------------
# 主流程
# ---------------------------------------------------------------------------

def main() -> None:
    t0 = time.time()
    rng = random.Random(20261215)
    target = 9  # n=3 时 n^2 = 9

    # ---------------- 构造经典图 ----------------
    constructions: List[Tuple[str, Adj]] = []

    c5_balanced = c5_blowup([3, 3, 3, 3, 3])
    constructions.append(("C5[3,3,3,3,3]", c5_balanced))
    # 平衡 C5 吹大删去 1~3 条边（得到 D2=8, 7, 6 的近极值样本）
    c5_edges = edge_list_simple(c5_balanced)

    def remove_edges_copy(g: Adj, edge_ids: Sequence[int], es: Sequence[Tuple[int, int]]) -> Adj:
        a = list(g)
        for idx in edge_ids:
            u, v = es[idx]
            a[u] &= ~(1 << v)
            a[v] &= ~(1 << u)
        return a

    for tag, ids in (
        ("C5[3]-e0", (0,)),
        ("C5[3]-e0e1", (0, 1)),
        ("C5[3]-e0e3", (0, 3)),
        ("C5[3]-e0e9", (0, 9)),
        ("C5[3]-e0e27", (0, 27)),
        ("C5[3]-e0e1e2", (0, 1, 2)),
    ):
        constructions.append(
            (tag, remove_edges_copy(c5_balanced, ids, c5_edges))
        )
    for parts in (
        [5, 4, 2, 2, 2],
        [6, 3, 2, 2, 2],
        [7, 2, 2, 2, 2],
        [4, 4, 3, 2, 2],
        [5, 5, 2, 2, 1],
        [4, 4, 4, 2, 1],
        [3, 3, 4, 3, 2],
        [1, 1, 1, 6, 6],
    ):
        constructions.append((f"C5{parts}", c5_blowup(parts)))

    pet = petersen_graph()
    constructions.append(("Petersen", pet))
    # Petersen 加 5 点（多个随机极大扩展）
    for i, g in enumerate(extend_maximally(pet, 15, rng, trials=6)):
        constructions.append((f"Petersen+5_{i}", g))

    gro = groetzsch_graph()
    constructions.append(("Groetzsch", gro))
    for i, g in enumerate(extend_maximally(gro, 15, rng, trials=8)):
        constructions.append((f"Groetzsch+4_{i}", g))

    clebsch = clebsch_graph()
    constructions.append(("Clebsch", clebsch))
    clebsch1 = delete_vertex(clebsch, 0)
    constructions.append(("Clebsch-1", clebsch1))

    # 随机极大无三角形图
    for i in range(160):
        g = random_maximal_triangle_free(15, rng)
        constructions.append((f"RandMaxTF_{i}", g))

    # 一些随机贪心稀疏图（非极大，边数较少，用于覆盖不同 D2 值）
    for i in range(40):
        adj = [0] * 15
        pairs = [(a, b) for a in range(15) for b in range(a + 1, 15)]
        rng.shuffle(pairs)
        p_add = rng.uniform(0.25, 0.5)
        for a, b in pairs:
            if rng.random() < p_add and not (adj[a] & adj[b]):
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        constructions.append((f"RandSparse_{i}", adj))

    # 检查所有构造确实无三角形
    for name, g in constructions:
        assert is_triangle_free(g), f"{name} 不是无三角形图"

    # ---------------- 快速评测函数（用于搜索） ----------------
    eval_cache: Dict[Tuple[int, ...], Dict] = {}

    def cheap_bounds(adj: Adj) -> Dict[str, int]:
        m = num_edges(adj)
        return {
            "D2": m - max_cut_exact(adj),
            "A_exact": bound_A_exact(adj),
            "A_coarse": bound_A_coarse(adj),
            "B_avg": bound_B_avg(adj),
            "B_exact": bound_B_exact(adj),
            "C_half": bound_C_half(adj),
            "D_avg_tight": bound_D_avg_tight(adj),
            "D_exact": bound_D_exact(adj),
            "E_degeneracy": bound_E_degeneracy(adj),
        }

    def score_D2(adj: Adj) -> tuple:
        cb = cheap_bounds(adj)
        min_b = min(
            cb[k]
            for k in (
                "A_exact",
                "A_coarse",
                "B_avg",
                "C_half",
                "D_avg_tight",
                "E_degeneracy",
            )
        )
        return (cb["D2"], min_b, num_edges(adj))

    # ---------------- 局部搜索：先最大化 D2 与初等上界 ----------------
    search_starts: List[Adj] = [
        c5_blowup([3, 3, 3, 3, 3]),
        clebsch1,
        delete_vertex(clebsch, 0),
    ]
    # 加入若干随机极大无三角形图作为重启起点
    for _ in range(10):
        search_starts.append(random_maximal_triangle_free(15, rng))

    search_found: Dict[Tuple[int, ...], Tuple[str, Dict]] = {}
    for idx, start in enumerate(search_starts):
        g, val = hill_climb(
            start,
            rng,
            score_D2,
            iterations=70 if idx < 3 else 45,
            temperature=0.0,
        )
        key = tuple(g)
        if key not in search_found:
            search_found[key] = (f"HC_D2_{idx}", val)

    # 第二轮：以“所有（较便宜）初等上界的最小值”为目标，寻找逃逸图
    cheap_all_keys = [
        "A_exact",
        "A_coarse",
        "B_avg",
        "B_exact",
        "C_half",
        "D_avg_tight",
        "D_exact",
        "E_degeneracy",
    ]

    def score_min_bound(adj: Adj) -> tuple:
        cb = cheap_bounds(adj)
        mb = min(cb[k] for k in cheap_all_keys)
        return (mb, cb["D2"], num_edges(adj))

    # 从第一轮找到的高 D2 图 + 随机极大图出发
    round2_starts: List[Tuple[str, Adj]] = [
        (nm, list(key)) for key, (nm, _) in search_found.items()
    ]
    for _ in range(8):
        round2_starts.append(("rand", random_maximal_triangle_free(15, rng)))

    round2_best: List[Tuple[str, Adj, tuple]] = []
    for idx, (_, start) in enumerate(round2_starts[:12]):
        g, val = hill_climb(
            start,
            rng,
            score_min_bound,
            iterations=40,
            temperature=0.0,
        )
        round2_best.append((f"HC_minbound_{idx}", g, val))

    # 第三轮：模拟退火专门最大化精确 D2(G)
    anneal_found: List[Tuple[str, Adj]] = []
    for i in range(4):
        start = (
            c5_blowup([3, 3, 3, 3, 3])
            if i == 0
            else random_maximal_triangle_free(15, rng)
        )
        g, _ = anneal_max_D2(start, rng, iterations=110)
        anneal_found.append((f"SA_D2_{i}", g))

    # 将搜索找到的图加入评测集合
    for key, (name, _) in search_found.items():
        constructions.append((name, list(key)))
    for name, g, _ in round2_best:
        constructions.append((name, g))
    for name, g in anneal_found:
        constructions.append((name, g))

    # ---------------- 去重并全量评测 ----------------
    # 精确邻接表去重（保持首次出现顺序）
    seen: Dict[Tuple[int, ...], str] = {}
    unique: List[Tuple[str, Adj]] = []
    for name, g in constructions:
        key = tuple(g)
        if key in seen:
            continue
        seen[key] = name
        unique.append((name, g))

    # 全量评测（E_opt_order 较贵，但对去重后的规模可接受）
    evaluations: List[Tuple[str, Dict]] = []
    for name, g in unique:
        ev = evaluate_all_bounds(g, eval_cache)
        evaluations.append((name, ev))

    ev_by_name = {name: ev for name, ev in evaluations}

    # 上界有效性审计：合法上界必须满足 b(G) >= D2(G)
    validity_violations: List[Tuple[str, str, int, int]] = []
    for name, ev in evaluations:
        for b in BOUND_NAMES:
            if ev[b] < ev["D2"]:
                validity_violations.append((name, b, ev[b], ev["D2"]))
    formula_violations = [
        (name, ev["D_avg_formula"], ev["D2"])
        for name, ev in evaluations
        if ev["D_avg_formula"] < ev["D2"]
    ]

    # 统计与覆盖分析仅针对 15 顶点图；非 15 顶点经典基底图（10/11/16 顶点）仅作参考
    eval15 = [(name, ev) for name, ev in evaluations if ev["n"] == 15]
    ev15_list = [ev for _, ev in eval15]
    n15 = len(ev15_list)

    # ---------------- 统计 ----------------
    d2_hist: Dict[int, int] = {}
    for _, ev in eval15:
        d2_hist[ev["D2"]] = d2_hist.get(ev["D2"], 0) + 1

    hard_graphs = [(name, ev) for name, ev in eval15 if ev["D2"] >= 8]
    # 按 D2 降序、min_bound 降序排序
    hard_graphs.sort(key=lambda x: (x[1]["D2"], x[1]["min_bound"]), reverse=True)

    # 各个上界在整个 15 顶点测试集上的最大值
    bound_max = {
        b: max(ev[b] for ev in ev15_list) for b in BOUND_NAMES
    }
    # 在 D2=9 图上的最大值
    d2_9 = [ev for _, ev in eval15 if ev["D2"] == 9]
    bound_max_d2_9 = {
        b: (max(ev[b] for ev in d2_9) if d2_9 else None) for b in BOUND_NAMES
    }

    # 逃逸图：所有初等上界都 > 9
    escape = [
        (name, ev)
        for name, ev in eval15
        if all(ev[b] > target for b in BOUND_NAMES)
    ]
    # 即使只要求所有便宜上界 > 9 的图也列出
    cheap_bounds_names = [
        "A_exact",
        "A_coarse",
        "B_avg",
        "B_exact",
        "C_half",
        "D_avg_tight",
        "D_exact",
        "E_degeneracy",
    ]
    escape_cheap = [
        (name, ev)
        for name, ev in eval15
        if all(ev[b] > target for b in cheap_bounds_names)
    ]

    # 最接近逃逸（min_bound 最大）的图
    worst = sorted(eval15, key=lambda x: x[1]["min_bound"], reverse=True)[:10]

    # 最小覆盖组合（针对全部 15 顶点测试图，阈值为 9）
    min_cover_size, min_cover_sols = find_min_cover_subsets(
        ev15_list, BOUND_NAMES, target
    )
    # 只针对 D2>=8 的较难子集
    hard_ev_list = [ev for _, ev in hard_graphs]
    hard_cover_size, hard_cover_sols = find_min_cover_subsets(
        hard_ev_list, BOUND_NAMES, target
    )
    # 仅使用“静态/无最优残余划分”的便宜上界时，最小覆盖组合
    static_bounds = [
        "A_exact",
        "A_coarse",
        "B_avg",
        "C_half",
        "C_ind",
        "D_avg_tight",
        "E_degeneracy",
    ]
    static_cover_size, static_cover_sols = find_min_cover_subsets(
        ev15_list, static_bounds, target
    )
    # 仅使用题面四个家族中较直接的解析/枚举上界
    simple_bounds = ["A_exact", "B_avg", "C_half", "C_ind", "D_avg_tight"]
    simple_cover_size, simple_cover_sols = find_min_cover_subsets(
        ev15_list, simple_bounds, target
    )
    # 所有静态上界都 > 9 的图（可由更强的残余划分/递归上界救回）
    escape_static = [
        (name, ev)
        for name, ev in eval15
        if all(ev[b] > target for b in static_bounds)
    ]
    escape_static.sort(key=lambda x: (x[1]["D2"], min(x[1][b] for b in static_bounds)), reverse=True)

    # 单独上界是否能覆盖全部 15 顶点图
    single_covers = [b for b in BOUND_NAMES if bound_max[b] <= target]

    coverage_caveat = (
        "> 注意：以上“覆盖”结论仅针对本次测试样本集；"
        "它给出候选引理与反例线索，不替代对所有 15 顶点无三角形图的普遍证明。"
    )

    # ---------------- 生成报告 ----------------
    lines: List[str] = []
    lines.append("# n=3（15 顶点无三角形图）初等上界探测报告\n")
    lines.append(
        f"- 生成脚本：`python/erdos23_tools/probe_n3.py`\n"
        f"- 生成时间：{time.strftime('%Y-%m-%d %H:%M:%S')}\n"
        f"- 测试样本总数（精确邻接表去重后）：{len(evaluations)}"
        f"（其中 15 顶点图 {n15} 个，非 15 顶点经典基底图 {len(evaluations) - n15} 个，含 10/11/16 顶点）\n"
        f"- 目标阈值：删边数 $\\le {target}$（$n^2=9$）\n"
        f"- 运行耗时：{time.time() - t0:.2f} 秒\n"
    )

    lines.append("\n## 1. 样本概况与精确 $D_2(G)$ 分布\n")
    lines.append("| $D_2(G)$ | 图数量 |")
    lines.append("| :---: | :---: |")
    for d in sorted(d2_hist):
        lines.append(f"| {d} | {d2_hist[d]} |")
    lines.append("")
    lines.append(
        f"- $D_2(G)=9$ 的样本数：{d2_hist.get(9, 0)}\n"
        f"- $D_2(G)\\ge 8$ 的样本数：{len(hard_graphs)}\n"
    )
    lines.append(
        f"- **上界合法性审计**：对全部 {len(evaluations)} 个样本检查 13 个合法上界"
        f"是否满足 $b(G)\\ge D_2(G)$，违规记录数 = {len(validity_violations)}。\n"
    )
    if validity_violations:
        for nm, b, val, d2 in validity_violations[:10]:
            lines.append(f"  - 违规：`{nm}` 的 `{b}` = {val} < $D_2$ = {d2}")
        lines.append("")
    lines.append(
        f"- 题面 Bound D 平均公式 $\\lfloor(e(G)-e(N(v),V\\setminus N(v)))/2\\rfloor$ "
        f"在 15 顶点样本中低于 $D_2(G)$ 的次数 = {sum(1 for _, ev in eval15 if ev['D_avg_formula'] < ev['D2'])} / {n15}"
        f"（见下文合法性说明）。\n"
    )

    # 关键经典图单独核查
    key_names = [
        "Clebsch-1",
        "C5[3,3,3,3,3]",
        "C5[3]-e0",
        "C5[3]-e0e3",
        "Clebsch",
        "Petersen",
        "Groetzsch",
    ]
    lines.append("\n### 重点图核查\n")
    lines.append(
        "| 图 | $n$ | $e(G)$ | 度数序列 | $\\alpha$ | $D_2(G)$ | "
        + " | ".join(BOUND_NAMES)
        + " |"
    )
    lines.append(
        "| :--- | :---: | :---: | :--- | :---: | :---: | "
        + " | ".join([":---:"] * len(BOUND_NAMES))
        + " |"
    )
    for nm in key_names:
        if nm in ev_by_name:
            ev = ev_by_name[nm]
            lines.append(
                f"| {nm} | {ev['n']} | {ev['m']} | {degree_sequence_str(ev['deg_seq'])} | "
                f"{ev['alpha']} | **{ev['D2']}** | "
                + " | ".join(str(ev[b]) for b in BOUND_NAMES)
                + " |"
            )
    lines.append("")

    # 题面 Bound D 平均公式说明
    lines.append("\n### 关于题面 Bound D 平均公式的合法性说明\n")
    lines.append(
        "任务单中给出的公式 "
        "$\\lfloor(e(G)-e(N(v),V\\setminus N(v)))/2\\rfloor$ "
        "**并不是普遍成立的上界**，其取值可能严格小于精确 $D_2(G)$，"
        "因此不能用于证明 $D_2(G)\\le 9$。\n"
    )
    lines.append(
        "原因：固定 $N(v)$ 在左、$v$ 在右后，随机放置 "
        "$R'=V\\setminus(N(v)\\cup\\{v\\})$ 时，只有与 $v$ 关联的 "
        "$\\deg(v)$ 条边必定横跨两部；$N(v)$ 到 $R'$ 的边只有 $1/2$ 概率横跨，"
        "不能全部从删边数中扣除。正确的期望删边数是 $(e(G)-\\deg(v))/2$，"
        "对应合法上界 `D_avg_tight`。\n"
    )
    lines.append(
        "| 图 | $D_2(G)$ | `D_avg_formula`（题面公式） | `D_avg_tight`（合法修正） | 是否违规 |"
    )
    lines.append("| :--- | :---: | :---: | :---: | :---: |")
    for nm in key_names:
        if nm in ev_by_name:
            ev = ev_by_name[nm]
            bad = ev["D_avg_formula"] < ev["D2"]
            lines.append(
                f"| {nm} | {ev['D2']} | {ev['D_avg_formula']} | "
                f"{ev['D_avg_tight']} | {'**违规**' if bad else '正常'} |"
            )
    lines.append("")

    # 高难样本表
    lines.append("\n## 2. 高难样本（$D_2(G)\\ge 8$）\n")
    lines.append(
        "按 $D_2(G)$ 降序、所有初等上界的最小值降序排列。"
        f"表中 `minB` 表示 {len(BOUND_NAMES)} 个合法初等上界的最小值。\n"
    )
    lines.append(
        "| 图 | $e(G)$ | 度数序列 | $\\alpha$ | $D_2$ | minB | "
        + " | ".join(BOUND_NAMES)
        + " |"
    )
    lines.append(
        "| :--- | :---: | :--- | :---: | :---: | :---: | "
        + " | ".join([":---:"] * len(BOUND_NAMES))
        + " |"
    )
    for name, ev in hard_graphs:
        lines.append(
            f"| {name} | {ev['m']} | {degree_sequence_str(ev['deg_seq'])} | "
            f"{ev['alpha']} | **{ev['D2']}** | {ev['min_bound']} | "
            + " | ".join(str(ev[b]) for b in BOUND_NAMES)
            + " |"
        )
    lines.append("")

    # 上界汇总
    lines.append("\n## 3. 各初等上界定义与覆盖能力\n")
    lines.append("| 上界 | 定义（简述） | 全集最大值 | 在 $D_2=9$ 图上最大值 | 单独覆盖全部图（$\\le 9$） |")
    lines.append("| :--- | :--- | :---: | :---: | :---: |")
    for b in BOUND_NAMES:
        mx9 = bound_max_d2_9[b]
        lines.append(
            f"| `{b}` | {BOUND_DESC[b]} | {bound_max[b]} | "
            f"{mx9 if mx9 is not None else '-'} | "
            f"{'是' if bound_max[b] <= target else '否'} |"
        )
    lines.append("")
    if single_covers:
        lines.append(
            "**单独就能把全部测试图压到 $\\le 9$ 的上界：** "
            + ", ".join(f"`{b}`" for b in single_covers)
            + "\n"
        )
    else:
        lines.append("**没有任何单个初等上界能覆盖全部测试图。**\n")
    lines.append(
        f"\n**最小覆盖组合大小（全部 {n15} 个 15 顶点样本）：** {min_cover_size}\n"
    )
    lines.append(
        f"**最小覆盖组合大小（仅 $D_2\\ge 8$ 的 {len(hard_graphs)} 个样本）：** {hard_cover_size}\n"
    )
    lines.append(
        f"\n满足覆盖全部样本的最小组合共有 {len(min_cover_sols)} 个，列出前 30 个：\n"
    )
    for sol in min_cover_sols[:30]:
        lines.append("- " + " + ".join(f"`{b}`" for b in sol))
    if len(min_cover_sols) > 30:
        lines.append(f"- ...（其余 {len(min_cover_sols) - 30} 个略）")
    lines.append("")
    lines.append(
        f"\n仅覆盖 $D_2\\ge 8$ 样本的最小组合共有 {len(hard_cover_sols)} 个，列出前 30 个：\n"
    )
    for sol in hard_cover_sols[:30]:
        lines.append("- " + " + ".join(f"`{b}`" for b in sol))
    if len(hard_cover_sols) > 30:
        lines.append(f"- ...（其余 {len(hard_cover_sols) - 30} 个略）")
    lines.append("")
    lines.append("\n" + coverage_caveat + "\n")
    lines.append(
        f"\n**仅用便宜/静态上界（{', '.join('`'+b+'`' for b in static_bounds)}）时：** "
    )
    if static_cover_sols:
        lines.append(
            f"最小覆盖组合大小 = {static_cover_size}\n"
        )
        for sol in static_cover_sols[:20]:
            lines.append("- " + " + ".join(f"`{b}`" for b in sol))
        if len(static_cover_sols) > 20:
            lines.append(f"- ...（其余 {len(static_cover_sols) - 20} 个略）")
    else:
        lines.append(
            f"**不存在覆盖全部样本的组合**（即使取全部 {len(static_bounds)} 个静态上界，"
            f"仍有 {len(escape_static)} 个样本使其全部 $>9$）。\n"
        )
    lines.append("")
    lines.append(
        f"\n**仅用最直接的四类上界（{', '.join('`'+b+'`' for b in simple_bounds)}）时：** "
    )
    if simple_cover_sols:
        lines.append(f"最小覆盖组合大小 = {simple_cover_size}\n")
        for sol in simple_cover_sols[:20]:
            lines.append("- " + " + ".join(f"`{b}`" for b in sol))
        if len(simple_cover_sols) > 20:
            lines.append(f"- ...（其余 {len(simple_cover_sols) - 20} 个略）")
    else:
        lines.append("**不存在覆盖全部样本的组合。**\n")
    lines.append("")

    # 逃逸图
    lines.append("\n## 4. 逃逸图检查（所有初等上界 > 9）\n")
    if escape:
        lines.append(
            f"**发现 {len(escape)} 个逃逸图（全部 {len(BOUND_NAMES)} 个合法初等上界均 $> 9$）：**\n"
        )
        for name, ev in escape:
            lines.append(f"### 逃逸图：`{name}`\n")
            lines.append(f"- 顶点数 $n={ev['n']}$，边数 $e={ev['m']}$")
            lines.append(f"- 度数序列：`{degree_sequence_str(ev['deg_seq'])}`")
            lines.append(f"- 最大独立集大小 $\\alpha={ev['alpha']}$")
            lines.append(f"- 精确 $D_2(G)={ev['D2']}$")
            lines.append("- 各初等上界取值：")
            for b in BOUND_NAMES:
                lines.append(f"  - `{b}` = {ev[b]}")
            lines.append("\n邻接矩阵：\n")
            lines.append("```text")
            for row in adjacency_matrix_lines(ev["adj"]):
                lines.append(row)
            lines.append("```\n")
        lines.append(
            "上述图的邻接矩阵可直接用于构造/检验针对性引理。\n"
        )
    else:
        lines.append(
            f"**未发现所有 {len(BOUND_NAMES)} 个合法初等上界均 $> 9$ 的逃逸图。**\n"
        )
        if escape_cheap:
            lines.append(
                f"注：在较便宜的 {len(cheap_bounds_names)} 个上界 "
                f"({', '.join('`'+b+'`' for b in cheap_bounds_names)}) 下，"
                f"存在 {len(escape_cheap)} 个图使它们全部 $> 9$；"
                f"但扩展上界（如 `B_exact`/`B_greedy`/`D_exact`/`C_ind`/`E_*`）"
                f"将其压回 $\\le 9$。\n"
            )
            for name, ev in escape_cheap[:10]:
                lines.append(
                    f"- `{name}`: $D_2={ev['D2']}$, 便宜上界最小值 "
                    f"{min(ev[b] for b in cheap_bounds_names)}, "
                    f"全部上界最小值 {ev['min_bound']}, "
                    f"e={ev['m']}, 度数序列 `{degree_sequence_str(ev['deg_seq'])}`"
                )
            lines.append("")

    # 静态上界逃逸图（非全上界逃逸）
    lines.append("\n### 仅静态上界失效的样本（仍被残余划分/递归上界救回）\n")
    lines.append(
        f"共有 {len(escape_static)} 个 15 顶点样本使全部静态上界 "
        f"（{', '.join('`'+b+'`' for b in static_bounds)}）均 $>9$。"
        "这些图不构成对完整上界集合的逃逸，但说明 Lean 证明中"
        "必须包含残余划分最优/贪心上界或删点递归上界。前 10 个如下：\n"
    )
    lines.append("| 图 | $D_2$ | 静态上界最小值 | $e(G)$ | 度数序列 | 可压到 $\\le9$ 的合法上界 |")
    lines.append("| :--- | :---: | :---: | :---: | :--- | :--- |")
    for name, ev in escape_static[:10]:
        rescue = [b for b in BOUND_NAMES if ev[b] <= target]
        lines.append(
            f"| {name} | {ev['D2']} | {min(ev[b] for b in static_bounds)} | "
            f"{ev['m']} | {degree_sequence_str(ev['deg_seq'])} | "
            + ", ".join(f"`{b}`={ev[b]}" for b in rescue[:6])
            + (" ..." if len(rescue) > 6 else "")
            + " |"
        )
    lines.append("")

    # 最接近逃逸的图
    lines.append("\n### 最接近逃逸的样本（按 minB 降序前 10）\n")
    lines.append(
        "| 图 | $D_2$ | minB | 便宜上界最小值 | $e(G)$ | 度数序列 |"
    )
    lines.append("| :--- | :---: | :---: | :---: | :---: | :--- |")
    for name, ev in worst:
        lines.append(
            f"| {name} | {ev['D2']} | {ev['min_bound']} | "
            f"{min(ev[b] for b in cheap_bounds_names)} | {ev['m']} | "
            f"{degree_sequence_str(ev['deg_seq'])} |"
        )
    lines.append("")

    if worst:
        wname, wev = worst[0]
        lines.append(
            f"\n最接近逃逸的样本 `{wname}` 的邻接矩阵（$D_2={wev['D2']}$，"
            f"minB={wev['min_bound']}）：\n"
        )
        lines.append("```text")
        for row in adjacency_matrix_lines(wev["adj"]):
            lines.append(row)
        lines.append("```\n")

    # 搜索策略说明
    lines.append("\n## 5. 搜索与构造说明\n")
    lines.append(
        "- **经典构造**：平衡/不平衡 $C_5$ 吹大、Petersen、"
        "Grötzsch（Mycielski $C_5$，11 顶点）加 4 点、"
        "Clebsch（16 顶点 5-正则）删 1 点、随机极大无三角形图、"
        "随机稀疏无三角形图。\n"
        "- **删边变体**：平衡 $C_5[3,3,3,3,3]$ 删去 1~3 条边，"
        "得到 $D_2=8,7,6$ 的近极值样本（如删 1 条边恒得 $D_2=8$）。\n"
        "- **邻域局部搜索**：在极大无三角形图空间中进行"
        "「删 1~2 条边 → 随机补边至极大」的爬山与模拟退火搜索；"
        "第一轮目标为最大化 $(D_2, \\min B, e)$，"
        "第二轮目标为最大化合法初等上界的最小值，以主动寻找逃逸图；"
        "第三轮为模拟退火，专门最大化精确 $D_2(G)$。\n"
    )

    repo_root = Path(__file__).resolve().parents[2]
    report_path = repo_root / "docs" / "n3_probe_report.md"
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text("\n".join(lines), encoding="utf-8")

    # ---------------- 终端摘要 ----------------
    print("=" * 72)
    print("Erdős #23 n=3 探测摘要")
    print("=" * 72)
    print(f"15 顶点样本数（去重后）：{n15}（另含 {len(evaluations)-n15} 个基底图），耗时 {time.time()-t0:.2f}s")
    print("D2 分布：", dict(sorted(d2_hist.items())))
    for nm in key_names:
        if nm in ev_by_name:
            ev = ev_by_name[nm]
            print(
                f"  {nm:16s} e={ev['m']:2d} D2={ev['D2']} "
                f"alpha={ev['alpha']} minB={ev['min_bound']} "
                f"deg={degree_sequence_str(ev['deg_seq'])}"
            )
    print("各上界全集最大值：")
    for b in BOUND_NAMES:
        print(f"  {b:14s} max={bound_max[b]}")
    print("单独覆盖全部（<=9）的上界：", single_covers)
    print(f"最小覆盖组合大小（全部样本）：{min_cover_size}")
    for sol in min_cover_sols[:10]:
        print("   ", sol)
    print(f"最小覆盖组合大小（D2>=8）：{hard_cover_size}")
    if static_cover_sols:
        print(f"静态上界最小覆盖大小：{static_cover_size} -> {static_cover_sols[:5]}")
    else:
        print(f"静态上界无法覆盖全部样本；静态逃逸图数量：{len(escape_static)}")
    if simple_cover_sols:
        print(f"最直接四类上界最小覆盖大小：{simple_cover_size} -> {simple_cover_sols[:5]}")
    else:
        print("最直接四类上界无法覆盖全部样本")
    print(f"合法性审计违规数：合法上界 {len(validity_violations)}，题面 D_avg 公式 {len(formula_violations)}")
    print(f"全上界逃逸图数量：{len(escape)}；便宜上界逃逸图数量：{len(escape_cheap)}")
    if escape:
        for name, ev in escape[:3]:
            print(f"  逃逸图 {name}: D2={ev['D2']} minB={ev['min_bound']} "
                  f"deg={degree_sequence_str(ev['deg_seq'])}")
    if worst:
        name, ev = worst[0]
        print(f"最接近逃逸：{name} D2={ev['D2']} minB={ev['min_bound']} "
              f"deg={degree_sequence_str(ev['deg_seq'])}")
    print(f"报告已写入：{report_path}")
    print("=" * 72)


if __name__ == "__main__":
    main()
