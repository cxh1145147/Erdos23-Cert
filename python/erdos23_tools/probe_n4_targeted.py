#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Erdős #23, n=4（20 顶点无三角形图）阶段 2A：
四个未闭合非正则窗口的定向构型搜索脚本。

仅使用 Python 标准库，并复用同目录 probe_n4.py 中的精确最大割引擎与图工具。
本脚本只读复用既有模块，不修改 lean/、paper/、README.md 或 probe_n4.py。

运行：
    python python/erdos23_tools/probe_n4_targeted.py
"""

from __future__ import annotations

import math
import random
import sys
import time
from collections import Counter
from functools import lru_cache
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import probe_n4 as base  # noqa: E402

N = 20
FULL = (1 << N) - 1
PAIRS = [(u, v) for u in range(N) for v in range(u + 1, N)]
TARGET = 16

Adj = List[int]


# ---------------------------------------------------------------------------
# 基础工具
# ---------------------------------------------------------------------------


def get_deg(adj: Adj) -> List[int]:
    return [a.bit_count() for a in adj]


def get_m(adj: Adj, deg: Optional[Sequence[int]] = None) -> int:
    if deg is None:
        deg = get_deg(adj)
    return sum(deg) // 2


def assert_tf(adj: Adj) -> None:
    assert len(adj) == N, "顶点数必须为 20"
    assert base.is_triangle_free(adj), "发现三角形或非法邻接"


def edges_str(adj: Adj) -> str:
    return ", ".join(f"({u},{v})" for u, v in base.edge_list_simple(adj))


def deg_str(adj: Adj) -> str:
    return "[" + ",".join(str(x) for x in get_deg(adj)) + "]"


def degree_hist_str(deg: Sequence[int]) -> str:
    cnt = Counter(deg)
    return " + ".join(
        f"{d}x{cnt[d]}" for d in sorted(cnt, reverse=True)
    )


def mwis_exact(adj: Adj, verts_mask: int, weights: Sequence[int]) -> int:
    """
    在顶点子集 verts_mask 的诱导子图上，按给定权重 weights（按全局顶点编号）
    精确求最大权独立集。采用带记忆化的包含/排除分支；|R|<=13，极快且精确。
    """
    vs = base.bits_of(verts_mask)
    k = len(vs)
    if k == 0:
        return 0
    ladj = [0] * k
    for i, v in enumerate(vs):
        av = adj[v] & verts_mask
        mask = 0
        for j, w in enumerate(vs):
            if (av >> w) & 1:
                mask |= 1 << j
        ladj[i] = mask
    w = [weights[v] for v in vs]

    @lru_cache(maxsize=None)
    def solve(mask: int) -> int:
        if mask == 0:
            return 0
        t = mask
        best_v = 0
        best_d = -1
        while t:
            lsb = t & -t
            i = lsb.bit_length() - 1
            t ^= lsb
            d = (ladj[i] & mask).bit_count()
            if d > best_d:
                best_d = d
                best_v = i
        bit = 1 << best_v
        without = solve(mask & ~bit)
        with_v = w[best_v] + solve(mask & ~bit & ~ladj[best_v])
        return without if without >= with_v else with_v

    return solve((1 << k) - 1)


def raw_root(adj: Adj, v: int, deg: Sequence[int]):
    """返回根 v 的 R_v、e(R_v) 以及各点 r_x, w_x, floor(w_x/2)。"""
    R = FULL & ~(adj[v] | (1 << v))
    xs = base.bits_of(R)
    eR = base.induced_edges(adj, R)
    r_arr = [0] * N
    w_arr = [0] * N
    s_arr = [0] * N
    for x in xs:
        rx = (adj[x] & R).bit_count()
        r_arr[x] = rx
        w = 2 * rx - deg[x]
        if w < 0:
            w = 0
        w_arr[x] = w
        s_arr[x] = w // 2
    return R, xs, r_arr, w_arr, s_arr, eR


def deep_bounds(adj: Adj, need_iflip1: bool = False) -> Dict[str, int]:
    assert_tf(adj)
    out = {
        "A_flip_opt": base.bound_A_flip_opt(adj),
        "B_greedy": base.bound_B_greedy(adj),
        "D_greedy": base.bound_D_greedy(adj),
        "D2": base.GraphCutEngine(adj).exact_D2(),
    }
    if need_iflip1:
        mis = base.maximal_independent_sets(adj)
        out["I_flip1"] = base.bound_I_flip1(adj, mis)
    return out


def mutate_graph(adj: Adj, rng: random.Random) -> Adj:
    """保持无三角形的简单边扰动：删边、补兼容边、或删后补的交换。"""
    a = list(adj)
    r = rng.random()
    if r < 0.35:
        es = base.edge_list_simple(a)
        if es:
            u, v = rng.choice(es)
            a[u] &= ~(1 << v)
            a[v] &= ~(1 << u)
    elif r < 0.75:
        cands = [
            (u, v)
            for u, v in PAIRS
            if not ((a[u] >> v) & 1) and (a[u] & a[v]) == 0
        ]
        if cands:
            u, v = rng.choice(cands)
            a[u] |= 1 << v
            a[v] |= 1 << u
    else:
        es = base.edge_list_simple(a)
        if es:
            for u, v in rng.sample(es, min(len(es), rng.choice([1, 2, 3]))):
                a[u] &= ~(1 << v)
                a[v] &= ~(1 << u)
        for _ in range(rng.choice([1, 2, 3])):
            cands = [
                (u, v)
                for u, v in PAIRS
                if not ((a[u] >> v) & 1) and (a[u] & a[v]) == 0
            ]
            if not cands:
                break
            u, v = rng.choice(cands)
            a[u] |= 1 << v
            a[v] |= 1 << u
    assert_tf(a)
    return a


def exact_maxcut_small(adj: Adj, verts: Sequence[int]) -> int:
    """小诱导子图（<=12 点）的精确最大割，用于边锚定约束 (8)。"""
    k = len(verts)
    if k <= 1:
        return 0
    ladj = [0] * k
    for i, v in enumerate(verts):
        av = adj[v]
        mask = 0
        for j, w in enumerate(verts):
            if (av >> w) & 1:
                mask |= 1 << j
        ladj[i] = mask
    deg = [x.bit_count() for x in ladj]
    nfree = k - 1
    size = 1 << nfree
    cut = [0] * size
    best = 0
    for mask in range(1, size):
        lsb = mask & -mask
        i = lsb.bit_length() - 1
        prev = mask ^ lsb
        c = cut[prev] + deg[i] - 2 * (ladj[i] & prev).bit_count()
        cut[mask] = c
        if c > best:
            best = c
    return best


def edge_anchor_constraint(adj: Adj, deg: Sequence[int], m: int):
    """
    GPT 报告式 (8)：min_{uv in E} (k_u + k_v - 2 MaxCut(G[T_{uv}]))，
    其中 T_{uv} = V \\ (N(u) ∪ N(v))，k_x = e(R_x) - 17 = m - sum_{w~x} d_w - 17。
    返回 (最小值, 违规(<0)边数, 取到最小值的边信息)。
    """
    k_all = [0] * N
    for x in range(N):
        s = 0
        a = adj[x]
        while a:
            lsb = a & -a
            u = lsb.bit_length() - 1
            a ^= lsb
            s += deg[u]
        k_all[x] = m - s - 17
    best = 10**9
    neg_cnt = 0
    arg = None
    for u, v in base.edge_list_simple(adj):
        T = FULL & ~(adj[u] | adj[v])
        mc = exact_maxcut_small(adj, base.bits_of(T))
        val = k_all[u] + k_all[v] - 2 * mc
        if val < 0:
            neg_cnt += 1
        if val < best:
            best = val
            arg = (u, v, T.bit_count(), k_all[u], k_all[v], mc)
    return best, neg_cnt, arg


# ---------------------------------------------------------------------------
# 窗口 1：D=6 非正则关键构型（k_v = 6）
# ---------------------------------------------------------------------------


def w1_eval_global(adj: Adj):
    """窗口 1 阶段 A 评分与可行样本检测。"""
    deg = get_deg(adj)
    m = sum(deg) // 2
    maxd = max(deg)
    pen = 0
    if maxd > 6:
        pen -= 40 * (maxd - 6)
    if m < 54:
        pen -= 15 * (54 - m)
    if m > 59:
        pen -= 15 * (m - 59)
    best = None
    dist = 9
    for v in range(N):
        if deg[v] != 6:
            continue
        R = FULL & ~(adj[v] | (1 << v))
        eR = base.induced_edges(adj, R)
        d = abs(eR - 23)
        if d < dist:
            dist = d
        if eR == 23:
            xs = base.bits_of(R)
            w = [0] * N
            for x in xs:
                val = 2 * (adj[x] & R).bit_count() - deg[x]
                if val > 0:
                    w[x] = val
            al = mwis_exact(adj, R, w)
            if best is None or al < best[0]:
                best = (al, v)
    if best is None:
        return -500 - 30 * dist + pen, None
    score = (0 if maxd == 6 and 54 <= m <= 59 else -200) - 10 * best[0]
    feas = best if (maxd == 6 and 54 <= m <= 59) else None
    return score, feas


def w1_eval_focus(adj: Adj, root: int):
    """窗口 1 阶段 B：固定目标根 root 的定向退火评分。"""
    deg = get_deg(adj)
    m = sum(deg) // 2
    maxd = max(deg)
    R, xs, r_arr, w_arr, _s_arr, eR = raw_root(adj, root, deg)
    al = mwis_exact(adj, R, w_arr)
    pen = 0
    if maxd > 6:
        pen -= 20 * (maxd - 6)
    if m < 54:
        pen -= 10 * (54 - m)
    if m > 59:
        pen -= 10 * (m - 59)
    pen -= 8 * abs(eR - 23)
    if deg[root] != 6:
        pen -= 60
    score = pen - 10 * al
    feas = (maxd == 6 and deg[root] == 6 and 54 <= m <= 59 and eR == 23)
    return score, (al if feas else None)


def w1_min_alpha(adj: Adj):
    """精确求窗口 1 全部合格 6 度根中的最小 alpha_w（及对应根）。"""
    deg = get_deg(adj)
    m = sum(deg) // 2
    if max(deg) != 6 or not (54 <= m <= 59):
        return None
    best = None
    for v in range(N):
        if deg[v] != 6:
            continue
        R = FULL & ~(adj[v] | (1 << v))
        if base.induced_edges(adj, R) != 23:
            continue
        xs = base.bits_of(R)
        w = [0] * N
        for x in xs:
            val = 2 * (adj[x] & R).bit_count() - deg[x]
            if val > 0:
                w[x] = val
        al = mwis_exact(adj, R, w)
        if best is None or (al, v) < (best[0], best[1]):
            best = (al, v)
    return best


def w1_deep(adj: Adj, best_aw: int, v: int) -> Dict:
    assert_tf(adj)
    deg = get_deg(adj)
    m = sum(deg) // 2
    assert max(deg) == 6 and 54 <= m <= 59
    R, xs, r_arr, w_arr, s_arr, eR = raw_root(adj, v, deg)
    assert eR == 23 and deg[v] == 6
    aw = mwis_exact(adj, R, w_arr)
    assert aw == best_aw
    aw_s = mwis_exact(adj, R, s_arr)
    k = eR - 17
    W = sum(w_arr[x] for x in xs)
    S = sum(s_arr[x] for x in xs)
    def_sum = sum(6 - deg[x] for x in xs)
    def_floor = sum((6 - deg[x]) // 2 for x in xs)
    db = deep_bounds(adj, need_iflip1=False)
    return {
        "adj": list(adj),
        "m": m,
        "delta": min(deg),
        "Delta": max(deg),
        "P6": sum(1 for d in deg if d >= 6),
        "v": v,
        "eR": eR,
        "k": k,
        "W": W,
        "S": S,
        "alpha_w": aw,
        "alpha_s": aw_s,
        "margin": aw - k,
        "def_sum": def_sum,
        "def_floor": def_floor,
        "R": R,
        "xs": xs,
        "deg": deg,
        "r": r_arr,
        "w": w_arr,
        **db,
    }


def search_window1():
    # 结构化起点：20 点 6-正则无三角形 circulant
    reg6 = []
    for mask in range(1 << 10):
        g = base.circulant20_from_mask(mask)
        if base.is_triangle_free(g) and base.num_edges(g) == 60:
            reg6.append(g)
    assert len(reg6) == 29, f"6-正则无三角形 circulant 数量异常: {len(reg6)}"
    g0 = reg6[0]
    deg0 = get_deg(g0)
    v0 = next(i for i in range(N) if deg0[i] == 6)
    R0 = FULL & ~(g0[v0] | (1 << v0))
    e_del = next(
        e
        for e in base.edge_list_simple(g0)
        if ((R0 >> e[0]) & 1) and ((R0 >> e[1]) & 1)
    )
    start0 = base.delete_edges(g0, [e_del])
    assert_tf(start0)

    pool: Dict[Tuple[int, ...], Adj] = {}

    # 阶段 A：全局定向退火（seed 123）
    rng_a = random.Random(123)
    cur = list(start0)
    cur_s, _ = w1_eval_global(cur)
    first7 = None
    N_A = 25000
    IT_A = 8000  # 温度仍按 N_A 归一化，以复现已验证的发现路径
    for it in range(IT_A):
        cand = mutate_graph(cur, rng_a)
        s, feas = w1_eval_global(cand)
        if feas is not None:
            key = tuple(cand)
            if key not in pool:
                pool[key] = list(cand)
            if feas[0] <= 7 and first7 is None:
                first7 = (list(cand), feas)
        T = max(0.05, 3.0 * (1.0 - it / N_A) ** 1.5)
        if s >= cur_s or rng_a.random() < math.exp((s - cur_s) / T):
            cur = cand
            cur_s = s
        if first7 is not None:
            break

    if first7 is None:
        # 兜底：取池中 alpha 最小者
        best_key = min(pool, key=lambda k: (w1_min_alpha(pool[k]) or (99, 0))[0])
        g7 = pool[best_key]
        best_v = w1_min_alpha(g7)[1]
    else:
        g7, feas7 = first7
        best_v = feas7[1]

    # 阶段 B：围绕当前最硬根的定向退火（seed 777）
    rng_b = random.Random(777)
    cur = list(g7)
    cur_s, _ = w1_eval_focus(cur, best_v)
    N_B = 30000
    min_focus_alpha = 99
    found6 = None
    for it in range(N_B):
        cand = mutate_graph(cur, rng_b)
        s, al = w1_eval_focus(cand, best_v)
        if al is not None:
            if al < min_focus_alpha:
                min_focus_alpha = al
            key = tuple(cand)
            if key not in pool:
                pool[key] = list(cand)
            if al <= 6 and found6 is None:
                found6 = (list(cand), al)
        T = max(0.05, 2.5 * (1.0 - it / N_B) ** 1.5)
        if s >= cur_s or rng_b.random() < math.exp((s - cur_s) / T):
            cur = cand
            cur_s = s

    if found6 is not None:
        # 尽可能完整地补记若干低余量样本：再做一小段低温强化
        cur = list(found6[0])
        cur_s, _ = w1_eval_focus(cur, best_v)
        rng_c = random.Random(888)
        for it in range(4000):
            cand = mutate_graph(cur, rng_c)
            s, al = w1_eval_focus(cand, best_v)
            if al is not None:
                key = tuple(cand)
                if key not in pool:
                    pool[key] = list(cand)
            T = max(0.03, 1.2 * (1.0 - it / 4000) ** 1.5)
            if s >= cur_s or rng_c.random() < math.exp((s - cur_s) / T):
                cur = cand
                cur_s = s

    # 对全池计算真实的 min-over-roots alpha_w
    key_alpha = {}
    cnt_le6 = 0
    cnt_le7 = 0
    alpha_dist = Counter()
    for key, g in pool.items():
        assert_tf(g)
        res = w1_min_alpha(g)
        assert res is not None
        key_alpha[key] = res
        alpha_dist[res[0]] += 1
        if res[0] <= 6:
            cnt_le6 += 1
        if res[0] <= 7:
            cnt_le7 += 1

    sorted_keys = sorted(
        pool.keys(),
        key=lambda k: (key_alpha[k][0], key_alpha[k][1], tuple(pool[k])),
    )
    selected_keys = list(sorted_keys[:80])
    used1 = set(selected_keys)
    # 保证 m=54..59 各密度区间均有代表样本（若池中存在）
    for target_m in range(54, 60):
        need = 4
        for k in sorted_keys:
            if need <= 0 or len(selected_keys) >= 120:
                break
            if k in used1:
                continue
            if get_m(pool[k]) == target_m:
                selected_keys.append(k)
                used1.add(k)
                need -= 1
    for k in sorted_keys:
        if len(selected_keys) >= 120:
            break
        if k not in used1:
            selected_keys.append(k)
            used1.add(k)
    assert len(selected_keys) >= 60, f"窗口1有效样本不足: {len(selected_keys)}"

    samples = []
    for key in selected_keys:
        aw, v = key_alpha[key]
        g = pool[key]
        samples.append(w1_deep(g, aw, v))
    samples.sort(key=lambda r: (r["margin"], -r["m"], r["alpha_w"], r["v"]))
    meta = {
        "pool_size": len(pool),
        "evaluated": len(samples),
        "cnt_le6": cnt_le6,
        "cnt_le7": cnt_le7,
        "alpha_dist_pool": alpha_dist,
        "min_alpha": min(key_alpha[k][0] for k in pool),
        "min_focus_alpha": min_focus_alpha,
        "reg6_count": len(reg6),
        "stageA_found7": first7 is not None,
        "stageB_found6": found6 is not None,
    }
    return samples, meta


# ---------------------------------------------------------------------------
# 窗口 2：D=9 高残余构型
# ---------------------------------------------------------------------------


def d9_eRs(adj: Adj):
    deg = get_deg(adj)
    m = sum(deg) // 2
    out = []
    for v in range(N):
        if deg[v] == 9:
            s = 0
            a = adj[v]
            while a:
                lsb = a & -a
                u = lsb.bit_length() - 1
                a ^= lsb
                s += deg[u]
            out.append((v, m - s))  # 无三角形图恒等式 e(R_v)=m-sum_{u~v}d_u
    return m, deg, out


def w2_score(adj: Adj) -> float:
    m, deg, out = d9_eRs(adj)
    maxd = max(deg)
    if not out:
        return -1000.0 - (10.0 * (maxd - 9) if maxd > 9 else 5.0 * (9 - maxd))
    if maxd != 9:
        return -500.0 - 50.0 * abs(maxd - 9)
    vals = [e for _, e in out]
    return min(vals) * 30.0 + min(max(vals), 25) + 0.01 * m


def d9_cheap_info(adj: Adj):
    assert_tf(adj)
    deg = get_deg(adj)
    m = sum(deg) // 2
    roots = [v for v in range(N) if deg[v] == 9]
    infos = []
    for v in roots:
        R = FULL & ~(adj[v] | (1 << v))
        eR = base.induced_edges(adj, R)
        xs = base.bits_of(R)
        p = 0
        maxr = 0
        z = 0
        b = 0
        for x in xs:
            rx = (adj[x] & R).bit_count()
            if rx > maxr:
                maxr = rx
            if deg[x] >= 8:
                p += 1
                if rx == 5:
                    z += 1
            else:
                if rx == 5:
                    b += 1
        infos.append((v, eR, p, maxr, z, b))
    min_e = min(t[1] for t in infos)
    max_e = max(t[1] for t in infos)
    flag_p34_r5 = any(t[2] in (3, 4) and t[3] <= 5 for t in infos)
    flag_bpos = any(t[5] > 0 for t in infos)
    return {
        "adj": list(adj),
        "m": m,
        "deg": deg,
        "delta": min(deg),
        "P8": sum(1 for d in deg if d >= 8),
        "roots": roots,
        "infos": infos,
        "min_e": min_e,
        "max_e": max_e,
        "flag_p34_r5": flag_p34_r5,
        "flag_bpos": flag_bpos,
    }


def w2_deep(adj: Adj, chosen_v: Optional[int] = None) -> Dict:
    assert_tf(adj)
    info = d9_cheap_info(adj)
    deg = info["deg"]
    m = info["m"]
    assert max(deg) == 9
    if chosen_v is None:
        # 代表根：e(R_v) 最大的 9 度根
        chosen_v = max(info["infos"], key=lambda t: (t[1], -t[0]))[0]
    R, xs, r_arr, w_arr, _s, eR = raw_root(adj, chosen_v, deg)
    # 校验恒等式 e(R_v) = m - sum_{u~v} d_u
    sdeg = sum(deg[u] for u in base.bits_of(adj[chosen_v]))
    assert eR == m - sdeg
    aw = mwis_exact(adj, R, w_arr)
    k = eR - 17
    p = sum(1 for x in xs if deg[x] >= 8)
    maxr = max(r_arr[x] for x in xs)
    H = [x for x in xs if deg[x] >= 8]
    L = [x for x in xs if deg[x] < 8]
    z = sum(1 for x in H if r_arr[x] == 5)
    b = sum(1 for x in L if r_arr[x] == 5)
    db = deep_bounds(adj, need_iflip1=True)
    return {
        "adj": list(adj),
        "m": m,
        "delta": info["delta"],
        "P8": info["P8"],
        "v": chosen_v,
        "p": p,
        "eR": eR,
        "k": k,
        "maxr": maxr,
        "b": b,
        "z": z,
        "alpha_w": aw,
        "min_e": info["min_e"],
        "max_e": info["max_e"],
        "flag_p34_r5": info["flag_p34_r5"],
        "flag_bpos": info["flag_bpos"],
        "num_roots": len(info["roots"]),
        **db,
    }


def search_window2():
    rng = random.Random(20261)
    starts = []
    # 结构化构造：C5 吹大中最大度恰为 9 的非平衡分拆
    for part in base.integer_partitions(20, 5):
        if max(part[i] + part[(i + 1) % 5] for i in range(5)) == 9:
            g = base.c5_blowup(part)
            if base.is_triangle_free(g) and max(get_deg(g)) == 9:
                starts.append(g)
    # 随机极大无三角形且 Δ=9
    tries = 0
    while len(starts) < 8 and tries < 2000:
        tries += 1
        g = base.random_maximal_triangle_free(20, rng)
        if max(get_deg(g)) == 9:
            starts.append(g)
    if len(starts) < 4:
        raise RuntimeError("窗口2起点不足")

    pool: Dict[Tuple[int, ...], Adj] = {}
    for g in starts[:6]:
        assert_tf(g)
        cur = list(g)
        cur_s = w2_score(cur)
        N_it = 1800
        for it in range(N_it):
            cand = mutate_graph(cur, rng)
            s = w2_score(cand)
            deg = get_deg(cand)
            if max(deg) == 9:
                key = tuple(cand)
                if key not in pool:
                    pool[key] = list(cand)
            T = max(0.3, 3.0 * (1.0 - it / N_it))
            if s >= cur_s or rng.random() < math.exp((s - cur_s) / T):
                cur = cand
                cur_s = s

    # 额外补一批随机 Δ=9 样本，保证结构多样性
    extra = 0
    while extra < 600:
        g = base.random_maximal_triangle_free(20, rng)
        if max(get_deg(g)) == 9:
            key = tuple(g)
            if key not in pool:
                pool[key] = list(g)
            extra += 1

    infos = {}
    for key, g in pool.items():
        infos[key] = d9_cheap_info(g)

    # 全搜索池的统计（不做 alpha/D2 深算）
    all_items = list(infos.values())
    global_stats = {
        "scanned": len(all_items),
        "max_min_e": max(t["min_e"] for t in all_items),
        "max_max_e": max(t["max_e"] for t in all_items),
        "cnt_min_ge17": sum(1 for t in all_items if t["min_e"] >= 17),
        "cnt_any_ge17": sum(1 for t in all_items if t["max_e"] >= 17),
        "cnt_p34_r5": sum(1 for t in all_items if t["flag_p34_r5"]),
        "cnt_bpos": sum(1 for t in all_items if t["flag_bpos"]),
    }

    # 选取 120 个样本：80 个最高 min_e + 20 个 p34/r<=5 + 20 个 b>0，再补齐
    keys = list(pool.keys())
    selected: List[Tuple[int, ...]] = []
    used = set()

    def add_sorted(sort_fn, limit):
        cand = sorted(
            [k for k in keys if k not in used], key=lambda k: sort_fn(infos[k])
        )
        for k in cand:
            if len(selected) >= limit:
                break
            selected.append(k)
            used.add(k)

    add_sorted(lambda t: (-t["min_e"], -t["max_e"], -t["m"], tuple(t["adj"])), 80)
    add_sorted(
        lambda t: (
            0 if t["flag_p34_r5"] else 1,
            -t["max_e"],
            -t["min_e"],
            -t["m"],
            tuple(t["adj"]),
        ),
        100,
    )
    add_sorted(
        lambda t: (
            0 if t["flag_bpos"] else 1,
            -t["max_e"],
            -t["min_e"],
            -t["m"],
            tuple(t["adj"]),
        ),
        120,
    )
    add_sorted(lambda t: (-t["max_e"], -t["min_e"], -t["m"], tuple(t["adj"])), 120)
    # 若不足 120 则继续补
    if len(selected) < 120:
        for k in sorted(keys, key=lambda k: (-infos[k]["max_e"], tuple(pool[k]))):
            if k not in used:
                selected.append(k)
                used.add(k)
            if len(selected) >= 120:
                break
    assert len(selected) >= 60, f"窗口2有效样本不足: {len(selected)}"

    samples = []
    for k in selected:
        g = pool[k]
        if not infos[k]["flag_p34_r5"] and not infos[k]["flag_bpos"]:
            pass
        samples.append(w2_deep(g))
    samples.sort(key=lambda r: (-r["eR"], -r["min_e"], -r["m"], r["v"]))

    # 特殊构型例子：p in {3,4} 且 max r <=5 的最佳根；以及 b>0 的最佳根
    special_p34 = []
    for k in selected:
        info = infos[k]
        matches = [t for t in info["infos"] if t[2] in (3, 4) and t[3] <= 5]
        if matches:
            best_t = max(matches, key=lambda t: (t[1], -t[0]))
            g = pool[k]
            d = w2_deep(g, chosen_v=best_t[0])
            special_p34.append(d)
    special_p34.sort(key=lambda r: (-r["eR"], -r["min_e"]))
    special_b = []
    for k in selected:
        info = infos[k]
        matches = [t for t in info["infos"] if t[5] > 0]
        if matches:
            best_t = max(matches, key=lambda t: (t[1], -t[0]))
            g = pool[k]
            special_b.append(w2_deep(g, chosen_v=best_t[0]))
    special_b.sort(key=lambda r: (-r["eR"], -r["min_e"]))

    meta = {
        "pool_size": len(pool),
        "evaluated": len(samples),
        "global": global_stats,
        "selected_p34": sum(1 for r in samples if r["flag_p34_r5"]),
        "selected_b": sum(1 for r in samples if r["flag_bpos"]),
        "selected_min_ge17": sum(1 for r in samples if r["min_e"] >= 17),
        "selected_any_ge17": sum(1 for r in samples if r["max_e"] >= 17),
        "special_p34": special_p34,
        "special_b": special_b,
        "starts_struct": len(starts) - min(len(starts), 6),
    }
    return samples, meta


# ---------------------------------------------------------------------------
# 窗口 3：D=7 非正则构型（delta <= 6, 55 <= m <= 69）
# ---------------------------------------------------------------------------


def w3_eval(adj: Adj):
    deg = get_deg(adj)
    m = sum(deg) // 2
    maxd = max(deg)
    mind = min(deg)
    pen = 0
    if maxd > 7:
        pen -= 50 * (maxd - 7)
    if mind > 6:
        pen -= 50 * (mind - 6)
    if m < 55:
        pen -= 15 * (55 - m)
    if m > 69:
        pen -= 15 * (m - 69)
    roots = [v for v in range(N) if deg[v] == 7]
    if maxd > 7 or not roots:
        return pen - 1000, None
    best = None
    best17 = None
    mine = 999
    for v in roots:
        R, xs, r_arr, w_arr, _s, eR = raw_root(adj, v, deg)
        k = eR - 17
        if eR < mine:
            mine = eR
        al = mwis_exact(adj, R, w_arr)
        mr = al - k
        avg = sum(r_arr[x] * w_arr[x] for x in xs) - 12 * k
        key = (mr, -eR, avg)
        if best is None or key < best[0]:
            best = (key, eR, k, v, al, avg)
        if eR >= 17:
            if best17 is None or key < best17[0]:
                best17 = (key, eR, k, v, al, avg)
    feas = maxd == 7 and mind <= 6 and 55 <= m <= 69
    sc = pen + 100 * (1 if feas else 0) + 8 * min(mine, 17) - best[0][0] * 2
    sc -= 0.02 * min(best[0][2], 100)
    return sc, (best, best17, mine, feas, m)


def w3_deep(adj: Adj) -> Dict:
    assert_tf(adj)
    deg = get_deg(adj)
    m = sum(deg) // 2
    maxd = max(deg)
    mind = min(deg)
    assert maxd == 7 and mind <= 6 and 55 <= m <= 69
    roots = [v for v in range(N) if deg[v] == 7]
    assert roots
    stats = []
    for v in roots:
        R, xs, r_arr, w_arr, _s, eR = raw_root(adj, v, deg)
        k = eR - 17
        al = mwis_exact(adj, R, w_arr)
        mr = al - k
        avg = sum(r_arr[x] * w_arr[x] for x in xs) - 12 * k
        stats.append(
            {
                "v": v,
                "R": R,
                "xs": xs,
                "r": r_arr,
                "w": w_arr,
                "eR": eR,
                "k": k,
                "alpha_w": al,
                "margin": mr,
                "avg": avg,
            }
        )
    min_e = min(st["eR"] for st in stats)
    e17 = [st for st in stats if st["eR"] >= 17]
    if e17:
        tight = min(e17, key=lambda st: (st["margin"], -st["eR"], st["avg"], st["v"]))
        margin_e17: Optional[int] = tight["margin"]
    else:
        tight = min(
            stats, key=lambda st: (st["margin"], -st["eR"], st["avg"], st["v"])
        )
        margin_e17 = None
    overall_min_margin = min(st["margin"] for st in stats)
    # 最紧根处的共邻点分布与孪生点数
    v = tight["v"]
    R = tight["R"]
    xs = tight["xs"]
    cdist = Counter((adj[x] & adj[v]).bit_count() for x in xs)
    cdist_str = "{" + ",".join(f"{c}:{cdist[c]}" for c in sorted(cdist)) + "}"
    z_twin = sum(1 for x in xs if adj[x] == adj[v])
    db = deep_bounds(adj, need_iflip1=True)
    return {
        "adj": list(adj),
        "m": m,
        "delta": mind,
        "Delta": maxd,
        "P7": sum(1 for d in deg if d >= 7),
        "min_e": min_e,
        "e17_exists": bool(e17),
        "v": v,
        "eR": tight["eR"],
        "k": tight["k"],
        "alpha_w": tight["alpha_w"],
        "margin": margin_e17,
        "overall_min_margin": overall_min_margin,
        "avg": tight["avg"],
        "cdist": cdist_str,
        "z_twin": z_twin,
        "all_root_margins": [st["margin"] for st in stats],
        **db,
    }


def search_window3():
    andg = base.andrasfai7_graph()
    assert_tf(andg)
    es = base.edge_list_simple(andg)
    rng = random.Random(88)
    starts = [
        base.delete_edges(andg, rng.sample(es, rng.randint(1, 10))) for _ in range(2)
    ]
    # 再补 7-正则 circulant 删除少量边的起点（7 度 circulant 共 4 个）
    reg7 = []
    for mask in range(1 << 10):
        g = base.circulant20_from_mask(mask)
        if base.is_triangle_free(g) and max(get_deg(g)) == 7:
            reg7.append(g)
    if reg7:
        g = reg7[0]
        e7 = base.edge_list_simple(g)
        starts.append(base.delete_edges(g, rng.sample(e7, 2)))
        starts.append(base.delete_edges(reg7[-1], rng.sample(base.edge_list_simple(reg7[-1]), 3)))

    pool: Dict[Tuple[int, ...], Adj] = {}
    pool_info: Dict[Tuple[int, ...], tuple] = {}
    for g in starts:
        assert_tf(g)
        cur = list(g)
        cur_s, _ = w3_eval(cur)
        N_it = 7000
        for it in range(N_it):
            cand = mutate_graph(cur, rng)
            s, info = w3_eval(cand)
            if info is not None:
                best, best17, mine, feas, m = info
                if feas:
                    key = tuple(cand)
                    if key not in pool:
                        pool[key] = list(cand)
                        pool_info[key] = (best, best17, mine, m)
            T = max(0.05, 3.0 * (1.0 - it / N_it) ** 1.3)
            if s >= cur_s or rng.random() < math.exp((s - cur_s) / T):
                cur = cand
                cur_s = s

    assert len(pool) >= 60, f"窗口3有效样本不足: {len(pool)}"

    def rank_key(k):
        best, best17, mine, m = pool_info[k]
        e17m = best17[0][0] if best17 is not None else 10**6
        return (e17m, best[0][0], mine, -m, tuple(pool[k]))

    keys = sorted(pool.keys(), key=rank_key)
    selected = list(keys[:70])
    used3 = set(selected)
    # 在 m=55..69 各密度均匀补样，保证有效样本覆盖完整窗口
    for target_m in range(55, 70):
        need = 3
        for k in keys:
            if need <= 0 or len(selected) >= 120:
                break
            if k in used3:
                continue
            if pool_info[k][3] == target_m:
                selected.append(k)
                used3.add(k)
                need -= 1
    for k in keys:
        if len(selected) >= 120:
            break
        if k not in used3:
            selected.append(k)
            used3.add(k)
    samples = [w3_deep(pool[k]) for k in selected]
    samples.sort(
        key=lambda r: (
            r["margin"] if r["margin"] is not None else 10**6,
            r["avg"],
            -r["min_e"],
            -r["m"],
            r["v"],
        )
    )
    # 全池统计（基于搜索期已算出的 margin/min_e）
    pool_margins_all = [pool_info[k][0][0][0] for k in pool]
    pool_margins_e17 = [
        pool_info[k][1][0][0] for k in pool if pool_info[k][1] is not None
    ]
    meta = {
        "pool_size": len(pool),
        "evaluated": len(samples),
        "min_margin_pool": min(pool_margins_all),
        "min_margin_e17_pool": min(pool_margins_e17) if pool_margins_e17 else None,
        "cnt_margin_nonpos_e17_pool": sum(1 for x in pool_margins_e17 if x <= 0),
        "cnt_margin_le0_selected": sum(
            1 for r in samples if r["margin"] is not None and r["margin"] <= 0
        ),
        "cnt_both_le0_selected": sum(
            1
            for r in samples
            if r["margin"] is not None and r["margin"] <= 0 and r["avg"] <= 0
        ),
        "reg7_count": len(reg7),
    }
    return samples, meta


# ---------------------------------------------------------------------------
# 窗口 4：D=8, delta<=6, 55<=m<=72, |P8|<=6, P8 独立
# ---------------------------------------------------------------------------


def w4_eval(adj: Adj):
    deg = get_deg(adj)
    m = sum(deg) // 2
    maxd = max(deg)
    mind = min(deg)
    pen = 0
    if maxd != 8:
        pen -= 60 * abs(maxd - 8)
    if mind > 6:
        pen -= 60 * (mind - 6)
    if m < 55:
        pen -= 15 * (55 - m)
    if m > 72:
        pen -= 15 * (m - 72)
    roots = [v for v in range(N) if deg[v] == 8]
    P8_mask = 0
    for v in roots:
        P8_mask |= 1 << v
    if len(roots) > 6:
        pen -= 60 * (len(roots) - 6)
    indep = True
    for v in roots:
        if adj[v] & P8_mask:
            indep = False
            break
    if not indep:
        pen -= 80
    if maxd != 8 or not roots or not indep:
        return pen - 1000, None
    vals = []
    min_e = 999
    max_mr = -999
    min_mr = 999
    for v in roots:
        R, xs, r_arr, w_arr, _s, eR = raw_root(adj, v, deg)
        k = eR - 17
        al = mwis_exact(adj, R, w_arr)
        mr = al - k
        vals.append((v, mr, eR, k, al))
        if eR < min_e:
            min_e = eR
        if mr > max_mr:
            max_mr = mr
        if mr < min_mr:
            min_mr = mr
    feas = maxd == 8 and mind <= 6 and 55 <= m <= 72 and len(roots) <= 6 and indep
    sc = (
        pen
        + 100 * (1 if feas else 0)
        + 8 * min(min_e, 17)
        - 3 * max_mr
        - 0.5 * min_mr
    )
    return sc, (vals, min_e, max_mr, min_mr, feas, m, len(roots))


def w4_deep(adj: Adj) -> Dict:
    assert_tf(adj)
    deg = get_deg(adj)
    m = sum(deg) // 2
    maxd = max(deg)
    mind = min(deg)
    assert maxd == 8 and mind <= 6 and 55 <= m <= 72
    roots = [v for v in range(N) if deg[v] == 8]
    assert 1 <= len(roots) <= 6
    P8_mask = 0
    for v in roots:
        P8_mask |= 1 << v
    for v in roots:
        assert (adj[v] & P8_mask) == 0, "P8 不独立"
    stats = []
    for v in roots:
        # P8 独立 + Δ=8 => N(v) 全为 <=7 度点
        nbrs = base.bits_of(adj[v])
        assert all(deg[u] <= 7 for u in nbrs)
        R, xs, r_arr, w_arr, _s, eR = raw_root(adj, v, deg)
        k = eR - 17
        al = mwis_exact(adj, R, w_arr)
        mr = al - k
        p_in = sum(1 for x in xs if deg[x] >= 8)
        sum7 = sum(7 - deg[u] for u in nbrs)
        ident = m - 73 + sum7
        assert ident == k, f"度数恒等式失败: v={v}, k={k}, ident={ident}"
        # 额外核验 e(R_v)=m-sum_{u~v} d_u
        assert eR == m - sum(deg[u] for u in nbrs)
        avg = sum(r_arr[x] * w_arr[x] for x in xs) - 11 * k
        stats.append(
            {
                "v": v,
                "R": R,
                "xs": xs,
                "r": r_arr,
                "w": w_arr,
                "eR": eR,
                "k": k,
                "alpha_w": al,
                "margin": mr,
                "p_in": p_in,
                "sum7": sum7,
                "ident": ident,
                "avg": avg,
            }
        )
    min_e = min(st["eR"] for st in stats)
    max_mr = max(st["margin"] for st in stats)
    min_mr = min(st["margin"] for st in stats)
    survival = all(st["eR"] >= 17 and st["margin"] <= 0 for st in stats)
    tight = min(stats, key=lambda st: (st["margin"], st["eR"], st["v"]))
    ea, ea_neg, ea_arg = edge_anchor_constraint(adj, deg, m)
    db = deep_bounds(adj, need_iflip1=True)
    return {
        "adj": list(adj),
        "m": m,
        "delta": mind,
        "Delta": maxd,
        "P8": len(roots),
        "P8_indep": True,
        "v": tight["v"],
        "eR": tight["eR"],
        "k": tight["k"],
        "p_in": tight["p_in"],
        "sum7": tight["sum7"],
        "ident": tight["ident"],
        "margin": tight["margin"],
        "margin_min": min_mr,
        "margin_max": max_mr,
        "alpha_w": tight["alpha_w"],
        "min_e": min_e,
        "avg": tight["avg"],
        "survival": survival,
        "all_margins": [st["margin"] for st in stats],
        "all_e": [st["eR"] for st in stats],
        "edge_anchor": ea,
        "edge_anchor_neg": ea_neg,
        "edge_anchor_arg": ea_arg,
        **db,
    }


def make_w4_starts(rng: random.Random) -> Tuple[List[Adj], Dict[str, int]]:
    starts: List[Adj] = []
    origin = {"clebsch": 0, "and7": 0, "c5": 0, "random": 0}

    def add(g: Adj, tag: str) -> None:
        if len(g) == N and base.is_triangle_free(g):
            starts.append(list(g))
            origin[tag] += 1

    cleb = base.clebsch_graph()
    for _ in range(3):
        g = base.extend_maximally(cleb, 20, rng, 1)[0]
        add(g, "clebsch")

    andg = base.andrasfai7_graph()
    es_a = base.edge_list_simple(andg)
    for _ in range(4):
        h = base.delete_edges(andg, rng.sample(es_a, rng.randint(1, 5)))
        g = base.refill_random_maximal(h, rng)
        add(g, "and7")
        # 也保留直接删边的非极大扰动
        add(h, "and7")

    c5 = base.c5_blowup([4, 4, 4, 4, 4])
    es_c5 = base.edge_list_simple(c5)
    for _ in range(4):
        h = base.delete_edges(c5, rng.sample(es_c5, rng.randint(1, 6)))
        g = base.refill_random_maximal(h, rng)
        add(g, "c5")
        add(h, "c5")

    # 随机极大图，优先使 Δ=8 落在可行窗口附近
    tries = 0
    ok = 0
    while ok < 8 and tries < 3000:
        tries += 1
        g = base.random_maximal_triangle_free(20, rng)
        deg = get_deg(g)
        m = sum(deg) // 2
        if max(deg) == 8 and min(deg) <= 6 and 55 <= m <= 72:
            roots = [v for v in range(N) if deg[v] == 8]
            if len(roots) <= 6:
                P8 = sum(1 << v for v in roots)
                if all((g[v] & P8) == 0 for v in roots):
                    add(g, "random")
                    ok += 1

    return starts, origin


def search_window4():
    rng = random.Random(424242)
    starts, origin = make_w4_starts(rng)
    assert len(starts) >= 4
    pool: Dict[Tuple[int, ...], Adj] = {}
    pool_info: Dict[Tuple[int, ...], tuple] = {}
    for g in starts[:14]:
        assert_tf(g)
        cur = list(g)
        cur_s, _ = w4_eval(cur)
        N_it = 2600
        for it in range(N_it):
            cand = mutate_graph(cur, rng)
            s, info = w4_eval(cand)
            if info is not None:
                vals, min_e, max_mr, min_mr, feas, m, nr = info
                if feas:
                    key = tuple(cand)
                    if key not in pool:
                        pool[key] = list(cand)
                        pool_info[key] = (vals, min_e, max_mr, min_mr, m, nr)
            T = max(0.05, 3.0 * (1.0 - it / N_it) ** 1.3)
            if s >= cur_s or rng.random() < math.exp((s - cur_s) / T):
                cur = cand
                cur_s = s

    assert len(pool) >= 60, f"窗口4有效样本不足: {len(pool)}"

    def survival_of(info):
        vals, min_e, max_mr, min_mr, m, nr = info
        return max_mr <= 0 and min_e >= 17

    def rank_key(k):
        info = pool_info[k]
        vals, min_e, max_mr, min_mr, m, nr = info
        surv = 0 if (max_mr <= 0 and min_e >= 17) else 1
        return (surv, max_mr, min_mr, -min_e, -m, tuple(pool[k]))

    pool_surv = sum(1 for k in pool if survival_of(pool_info[k]))
    keys = sorted(pool.keys(), key=rank_key)
    selected = list(keys[:70])
    used4 = set(selected)
    # 补充不同 |P_8| 的样本（若池中存在），提高结构多样性
    for target_p in range(1, 7):
        need = 8
        for k in keys:
            if need <= 0 or len(selected) >= 120:
                break
            if k in used4:
                continue
            if pool_info[k][5] == target_p:
                selected.append(k)
                used4.add(k)
                need -= 1
    for k in keys:
        if len(selected) >= 120:
            break
        if k not in used4:
            selected.append(k)
            used4.add(k)
    samples = [w4_deep(pool[k]) for k in selected]
    samples.sort(
        key=lambda r: (
            0 if r["survival"] else 1,
            r["margin_max"],
            r["margin_min"],
            -r["min_e"],
            -r["m"],
            r["v"],
        )
    )
    meta = {
        "pool_size": len(pool),
        "evaluated": len(samples),
        "pool_surv": pool_surv,
        "selected_surv": sum(1 for r in samples if r["survival"]),
        "min_max_margin_pool": min(pool_info[k][2] for k in pool),
        "min_min_margin_pool": min(pool_info[k][3] for k in pool),
        "max_min_e_pool": max(pool_info[k][1] for k in pool),
        "starts_origin": origin,
    }
    return samples, meta


# ---------------------------------------------------------------------------
# 报告生成
# ---------------------------------------------------------------------------


def main() -> None:
    t0 = time.time()
    base.init_cut_tables()

    print("[窗口1] D=6 关键构型定向搜索 ...")
    w1_samples, w1_meta = search_window1()
    t1 = time.time()
    print(
        f"  完成：池 {w1_meta['pool_size']} 样本，评估 {w1_meta['evaluated']}，"
        f"min alpha_w={w1_meta['min_alpha']}，耗时 {t1 - t0:.2f}s"
    )

    print("[窗口2] D=9 高残余构型定向搜索 ...")
    w2_samples, w2_meta = search_window2()
    t2 = time.time()
    print(
        f"  完成：池 {w2_meta['pool_size']} 样本，评估 {w2_meta['evaluated']}，"
        f"max min_e={w2_meta['global']['max_min_e']}，耗时 {t2 - t1:.2f}s"
    )

    print("[窗口3] D=7 非正则构型定向搜索 ...")
    w3_samples, w3_meta = search_window3()
    t3 = time.time()
    print(
        f"  完成：池 {w3_meta['pool_size']} 样本，评估 {w3_meta['evaluated']}，"
        f"min margin(e>=17)={w3_meta['min_margin_e17_pool']}，耗时 {t3 - t2:.2f}s"
    )

    print("[窗口4] D=8, delta<=6 构型定向搜索 ...")
    w4_samples, w4_meta = search_window4()
    t4 = time.time()
    print(
        f"  完成：池 {w4_meta['pool_size']} 样本，评估 {w4_meta['evaluated']}，"
        f"存活样本(池)={w4_meta['pool_surv']}，耗时 {t4 - t3:.2f}s"
    )

    lines: List[str] = []
    lines.append("# n=4（20 顶点无三角形图）四个非正则窗口定向搜索报告\n")
    lines.append(
        f"- 生成脚本：`python/erdos23_tools/probe_n4_targeted.py`\n"
        f"- 生成时间：{time.strftime('%Y-%m-%d %H:%M:%S')}\n"
        f"- 搜索对象：20 顶点无三角形简单图，目标阈值 $b=16$（即 $D_2(G)\\le16$）\n"
        f"- 全流程所有候选/样本均检查或断言 `is_triangle_free(G)`；所有最终样本均为 **20 顶点去重无三角形图**。\n"
        f"- 各窗口有效去重邻接表样本池大小分别为 {w1_meta['pool_size']} / {w2_meta['pool_size']} / "
        f"{w3_meta['pool_size']} / {w4_meta['pool_size']}，每窗从中选取 **120** 张执行精确 $D_2(G)$ 与深算评估。\n"
        "- 公共记号：$R_v=V\\setminus(\\{v\\}\\cup N(v))$，$e(R_v)=|E(G[R_v])|$，"
        "$k_v=e(R_v)-17$，$r_x=d_{R_v}(x)$，$w_x=\\max(0,2r_x-d_G(x))$，"
        f"$s_x=\\lfloor w_x/2\\rfloor$；"
        "$\\alpha_w(R_v)=\\max_{I\\subseteq R_v\\ \\mathrm{ind.}}\\sum_{x\\in I}w_x$，"
        f"$\\alpha_s(R_v)$ 同理定义。\n"
        f"- 精确 $D_2(G)$ 用 `probe_n4.GraphCutEngine` 位切片最大割计算；"
        f"`A_flip_opt / B_greedy / D_greedy / I_flip1` 复用 `probe_n4.py` 中同名函数。\n"
    )

    # 总览表
    lines.append("\n## 0. 四个窗口核心结论总览\n")
    lines.append(
        "| 窗口 | 筛选/目标 | 样本池 | 深算样本 | 最紧余量 | 是否找到反例必要条件存活样本 |"
    )
    lines.append("| :--- | :--- | :---: | :---: | :---: | :--- |")
    w1_min_m = w1_samples[0]["margin"] if w1_samples else None
    w1_surv = w1_meta["cnt_le6"] > 0
    lines.append(
        f"| 1 | $\\Delta=6,54\\le m\\le59,\\exists v:e(R_v)=23$ | {w1_meta['pool_size']} | "
        f"{w1_meta['evaluated']} | $\\min(\\alpha_w-k_v)={w1_min_m}$ | "
        f"{'**是**：存在 $\\alpha_w=6\\le k_v$' if w1_surv else '否'} |"
    )
    g2 = w2_meta["global"]
    w2_surv_str = (
        f"**是**：min_v e≥17 有 {g2['cnt_min_ge17']} 张"
        if g2["cnt_min_ge17"] > 0
        else f"任意 9 度点 e≥17 有 {g2['cnt_any_ge17']} 张"
    )
    lines.append(
        f"| 2 | $\\Delta=9$，最大化 $\\min_{{d(v)=9}}e(R_v)$ | {w2_meta['pool_size']} | "
        f"{w2_meta['evaluated']} | max $\\min_v e(R_v)={g2['max_min_e']}$ | {w2_surv_str} |"
    )
    lines.append(
        f"| 3 | $\\Delta=7,\\delta\\le6,55\\le m\\le69$ | {w3_meta['pool_size']} | "
        f"{w3_meta['evaluated']} | $\\min(\\alpha_w-k_v)$(e≥17) = {w3_meta['min_margin_e17_pool']} | "
        f"{'**是**：存在余量 ≤0 样本' if (w3_meta['min_margin_e17_pool'] is not None and w3_meta['min_margin_e17_pool'] <= 0) else '否'} |"
    )
    lines.append(
        f"| 4 | $\\Delta=8,\\delta\\le6,55\\le m\\le72,|P_8|\\le6$，$P_8$ 独立 | {w4_meta['pool_size']} | "
        f"{w4_meta['evaluated']} | min margin={w4_meta['min_min_margin_pool']}，"
        f"min max-margin={w4_meta['min_max_margin_pool']} | "
        f"{'**是**：全部 $v\\in P_8$ 均余量 ≤0 且 e≥17 的样本池有 ' + str(w4_meta['pool_surv']) + ' 张' if w4_meta['pool_surv'] > 0 else '否'} |"
    )
    lines.append("")

    # ------------------------------------------------------------------
    # 窗口 1 报告
    # ------------------------------------------------------------------
    lines.append("\n## 1. 窗口 1：$D=6$ 非正则关键构型（$k_v=6$）\n")
    lines.append("### 1.1 搜索方法\n")
    lines.append(
        "- **结构化起点**：穷举全部 20 顶点无三角形 6-正则 circulant（共 "
        f"{w1_meta['reg6_count']} 个，$m=60$），取其中第 1 个（`reg6[0]`）并在其残余图 $R_v$ 内删去一条边得到 "
        "$m=59,\\Delta=6,e(R_v)=23$ 的合法起点。\n"
        "- **阶段 A**：全局定向模拟退火（seed 123，从合法删边起点出发，目标函数按筛选条件与 "
        "$\\min_v \\alpha_w(R_v)$ 打分，状态转移为删/补兼容边与删后补交换；每步断言无三角形）。\n"
        "- **阶段 B**：固定当前最硬根，围绕 $\\alpha_w$ 做第二段定向退火（seed 777），专门寻找 "
        "$\\alpha_w\\le6$ 的构型；随后低温强化一小段以扩充低余量样本池。\n"
        f"- 结果：阶段 A 找到 $\\alpha_w\\le7$：{w1_meta['stageA_found7']}；"
        f"阶段 B 找到 $\\alpha_w\\le6$：{w1_meta['stageB_found6']}；"
        f"样本池共 {w1_meta['pool_size']} 张去重邻接表合法图，深算评估 {w1_meta['evaluated']} 张"
        "（按 $\\min_{v}\\alpha_w$ 先取前 80 张，再按边数 $m$ 分层补充并补齐至 120 张）。\n"
    )
    lines.append(
        f"- **核心答案**：在整个窗口 1 搜索池中，满足全部筛选条件且 "
        f"$\\alpha_w(R_v)\\le6$ 的图有 **{w1_meta['cnt_le6']} 张**；"
        f"$\\alpha_w(R_v)\\le7$ 的图有 **{w1_meta['cnt_le7']} 张**；"
        f"池中最小 $\\alpha_w$ = **{w1_meta['min_alpha']}**。\n"
    )
    if w1_samples:
        best = min(w1_samples, key=lambda r: (r["alpha_w"], r["m"], r["v"]))
        lines.append("#### 最强样本详情（若找到 $\\alpha_w\\le7$ 则在此完整打印）\n")
        lines.append(
            f"- $m={best['m']}$，$\\Delta={best['Delta']}$，$\\delta={best['delta']}$，"
            f"$|P_6|={best['P6']}$，根 $v={best['v']}$，"
            f"$e(R_v)={best['eR']}$，$k_v={best['k']}$，"
            f"$\\alpha_w={best['alpha_w']}$，$\\alpha_s={best['alpha_s']}$，"
            f"$W={best['W']}$，$S={best['S']}$，"
            f"$\\sum(6-d_x)={best['def_sum']}$，"
            f"$\\sum\\lfloor(6-d_x)/2\\rfloor={best['def_floor']}$，"
            f"$D_2(G)={best['D2']}$。\n"
            f"- 全图逐点度数序列：`{deg_str(best['adj'])}`"
            f"（度数谱：{degree_hist_str(best['deg'])}）。\n"
        )
        xs = best["xs"]
        wdist = Counter(best["w"][x] for x in xs)
        lines.append(
            "- $R_v$ 上 $w_x$ 分布：`{"
            + ", ".join(f"{w}:{wdist[w]}" for w in sorted(wdist))
            + "}`；逐点 $(x,d_x,r_x,w_x)$：\n\n"
        )
        lines.append("| $x$ | $d_G(x)$ | $r_x$ | $w_x$ |")
        lines.append("| :---: | :---: | :---: | :---: |")
        for x in xs:
            lines.append(
                f"| {x} | {best['deg'][x]} | {best['r'][x]} | {best['w'][x]} |"
            )
        lines.append("")
        lines.append(f"- 最强样本边表（{best['m']} 条边）：\n")
        lines.append("`" + edges_str(best["adj"]) + "`\n")

    lines.append("### 1.2 前 10 个最紧样本（按 $\\alpha_w(R_v)-k_v$ 升序）\n")
    lines.append(
        "| 排名 | $m$ | $\\delta$ | $|P_6|$ | $v$ | $e(R_v)$ | $k_v$ | $W$ | $S$ | "
        "$\\alpha_w$ | $\\alpha_s$ | $\\alpha_w-k_v$ | $\\sum(6-d_x)$ | "
        "$\\sum\\lfloor(6-d_x)/2\\rfloor$ | A_flip_opt | B_greedy | D_greedy | 精确 $D_2$ |"
    )
    lines.append(
        "| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | "
        ":---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |"
    )
    for i, r in enumerate(w1_samples[:10], 1):
        lines.append(
            f"| {i} | {r['m']} | {r['delta']} | {r['P6']} | {r['v']} | {r['eR']} | "
            f"{r['k']} | {r['W']} | {r['S']} | **{r['alpha_w']}** | {r['alpha_s']} | "
            f"{r['margin']} | {r['def_sum']} | {r['def_floor']} | "
            f"{r['A_flip_opt']} | {r['B_greedy']} | {r['D_greedy']} | {r['D2']} |"
        )
    lines.append("")
    lines.append(
        "评估样本的 $m$ 分布：`"
        + str(dict(sorted(Counter(r["m"] for r in w1_samples).items())))
        + "`；$\\alpha_w$ 分布：`"
        + str(dict(sorted(Counter(r["alpha_w"] for r in w1_samples).items())))
        + "`；全搜索池 $\\alpha_w$ 分布：`"
        + str(dict(sorted(w1_meta["alpha_dist_pool"].items())))
        + "`。\n"
    )

    # ------------------------------------------------------------------
    # 窗口 2 报告
    # ------------------------------------------------------------------
    lines.append("\n## 2. 窗口 2：$D=9$ 高残余构型\n")
    lines.append("### 2.1 搜索方法\n")
    lines.append(
        "- **结构化起点**：最大度恰为 9 的 $C_5$ 吹大分拆（满足相邻部和为 9），以及随机极大无三角形 "
        "$\\Delta=9$ 图。\n"
        "- **定向退火**：目标函数优先最大化 $\\min_{d(v)=9}e(R_v)$，其次最大化 $\\max_{d(v)=9}e(R_v)$；"
        "同时补入随机 $\\Delta=9$ 极大无三角形样本保证结构多样性。\n"
        f"- 样本池 {w2_meta['pool_size']} 张去重 $\\Delta=9$ 图；从中选取 120 张深算"
        "（80 张最高 $\\min_v e(R_v)$ + 20 张含 $p\\in\\{3,4\\},r_x\\le5$ 根 + 20 张含低度 $r_y=5$ 点根 + 补齐）。\n"
    )
    g2 = w2_meta["global"]
    lines.append("### 2.2 核心问题回答\n")
    lines.append(
        f"- 全搜索池（{g2['scanned']} 张 $\\Delta=9$ 图）中：\n"
        f"  - **存在 9 度点满足 $e(R_v)\\ge17$** 的图数：**{g2['cnt_any_ge17']}**；\n"
        f"  - **所有 9 度点均满足 $e(R_v)\\ge17$**（即 $\\min_{{d(v)=9}}e(R_v)\\ge17$）的图数：**{g2['cnt_min_ge17']}**；\n"
        f"  - 全池最大 $\\min_v e(R_v)$ = **{g2['max_min_e']}**，最大单根 $e(R_v)$ = **{g2['max_max_e']}**；\n"
        f"  - 存在根满足 $|P_{{\\ge 8}}\\cap R_v|\\in\\{{3,4\\}}$ 且 $\\max_{{x\\in R_v}}r_x\\le5$ 的图数：**{g2['cnt_p34_r5']}**；\n"
        f"  - 存在低度点 $y\\in R_v\\setminus P_{{\\ge 8}}$ 满足 $r_y=5$（即 $b>0$）的图数：**{g2['cnt_bpos']}**。\n"
        f"- 深算 120 张中：全部 9 度根满足 $e\\ge17$（$\\min_v e\\ge17$）有 {w2_meta['selected_min_ge17']} 张，"
        f"存在 9 度根满足 $e\\ge17$ 有 {w2_meta['selected_any_ge17']} 张；"
        f"含特殊根 $p\\in\\{{3,4\\}},r\\le5$ 有 {w2_meta['selected_p34']} 张，"
        f"含 $b>0$ 根有 {w2_meta['selected_b']} 张。\n"
    )
    lines.append("### 2.3 $e(R_v)$ 最大的前 10 个 $D=9$ 样本\n")
    lines.append(
        "注：每张样本取 $e(R_v)$ 最大的 9 度根作为表中代表根；$\\min_v e$ 为该图全部 9 度根的最小残余边数；$P_{\\ge 8}=\\{x:d_G(x)\\ge 8\\}$。\n"
    )
    lines.append(
        "| 排名 | $m$ | $\\delta$ | $|P_{\\ge 8}|$ | 代表根 $v$ | $p$ | $e(R_v)$ | $\\min_v e$ | $k_v$ | "
        "$\\max r_x$ | $b$ | $z$ | $\\alpha_w$ | 精确 $D_2$ |"
    )
    lines.append(
        "| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | "
        ":---: | :---: | :---: | :---: | :---: |"
    )
    for i, r in enumerate(w2_samples[:10], 1):
        lines.append(
            f"| {i} | {r['m']} | {r['delta']} | {r['P8']} | {r['v']} | {r['p']} | "
            f"**{r['eR']}** | {r['min_e']} | {r['k']} | {r['maxr']} | {r['b']} | "
            f"{r['z']} | {r['alpha_w']} | {r['D2']} |"
        )
    lines.append("")
    lines.append(
        "评估样本的 $m$ 分布：`"
        + str(dict(sorted(Counter(r["m"] for r in w2_samples).items())))
        + "`；$|P_{\\ge 8}|$ 分布：`"
        + str(dict(sorted(Counter(r["P8"] for r in w2_samples).items())))
        + "`；代表根 $p$ 分布：`"
        + str(dict(sorted(Counter(r["p"] for r in w2_samples).items())))
        + "`。\n"
    )
    if w2_meta["special_p34"]:
        lines.append("### 2.4 特殊构型例子：$p=|P_{\\ge 8}\\cap R_v|\\in\\{3,4\\}$ 且 $r_x\\le5$\n")
        lines.append(
            "| $m$ | $\\delta$ | $|P_{\\ge 8}|$ | 根 $v$ | $p$ | $e(R_v)$ | $k_v$ | "
            "$\\max r_x$ | $b$ | $z$ | $\\alpha_w$ | $D_2$ |"
        )
        lines.append(
            "| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |"
        )
        for r in w2_meta["special_p34"][:6]:
            lines.append(
                f"| {r['m']} | {r['delta']} | {r['P8']} | {r['v']} | {r['p']} | "
                f"{r['eR']} | {r['k']} | {r['maxr']} | {r['b']} | {r['z']} | "
                f"{r['alpha_w']} | {r['D2']} |"
            )
        lines.append("")
    if w2_meta["special_b"]:
        lines.append("### 2.5 低度点 $y\\in R_v\\setminus P_{\\ge 8}$ 满足 $r_y=5$ 的例子（$b>0$）\n")
        lines.append(
            "| $m$ | $\\delta$ | 根 $v$ | $p$ | $e(R_v)$ | $k_v$ | $\\max r_x$ | $b$ | $z$ | $\\alpha_w$ | $D_2$ |"
        )
        lines.append(
            "| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |"
        )
        for r in w2_meta["special_b"][:5]:
            lines.append(
                f"| {r['m']} | {r['delta']} | {r['v']} | {r['p']} | {r['eR']} | "
                f"{r['k']} | {r['maxr']} | {r['b']} | {r['z']} | {r['alpha_w']} | {r['D2']} |"
            )
        lines.append("")

    # ------------------------------------------------------------------
    # 窗口 3 报告
    # ------------------------------------------------------------------
    lines.append("\n## 3. 窗口 3：$D=7$ 非正则构型（$\\delta\\le6,55\\le m\\le69$）\n")
    lines.append("### 3.1 搜索方法\n")
    lines.append(
        "- **结构化起点**：`And(7)` 删去 1–10 条随机边；20 点 7-正则 circulant"
        f"（共 {w3_meta['reg7_count']} 个）删去 2–3 条边；再做删/补兼容边局部扰动。\n"
        "- **定向退火目标**：在筛选窗口内最大化 $\\min_{d(v)=7}e(R_v)$，同时最小化 "
        "$\\min_{d(v)=7}(\\alpha_w(R_v)-k_v)$ 与平均翻转余量 "
        "$\\sum_{x\\in R_v}r_xw_x-12k_v$。\n"
        f"- 样本池 {w3_meta['pool_size']} 张去重合法图，深算 120 张"
        "（优先 $e(R_v)\\ge17$ 根的最小余量样本）。\n"
    )
    lines.append(
        f"- **核心数值**：全池中（存在 $e(R_v)\\ge17$ 的 7 度根时）最小翻转余量 "
        f"$\\alpha_w-k_v$ = **{w3_meta['min_margin_e17_pool']}**；"
        f"池中余量 $\\le0$ 且 $e\\ge17$ 的样本数 = **{w3_meta['cnt_margin_nonpos_e17_pool']}**。\n"
        f"- 深算 120 张中：$\\alpha_w-k_v\\le0$（在 $e\\ge17$ 根处）有 "
        f"**{w3_meta['cnt_margin_le0_selected']}** 张；同时平均余量 "
        f"$\\sum r_xw_x-12k_v\\le0$ 有 **{w3_meta['cnt_both_le0_selected']}** 张。\n"
    )
    lines.append("### 3.2 前 12 个最紧样本（按 $e(R_v)\\ge17$ 根处的 $\\min(\\alpha_w-k_v)$ 升序）\n")
    lines.append(
        "共邻点分布 $c_x=|N(x)\\cap N(v)|$ 在列中以 `{c:顶点数}` 给出（统计 $x\\in R_v$）；"
        "$\\min_v e$ 为该图全部 7 度根的残余边数最小值；表中详细指标位于最紧根 $v$。\n"
    )
    lines.append(
        "| 排名 | $m$ | $\\delta$ | $|P_7|$ | $\\min_v e$ | 根 $v$ | $e(R_v)$ | $k_v$ | "
        "共邻点分布 $c_x$ | 孪生点数 $z$ | $\\alpha_w$ | $\\alpha_w-k_v$ | "
        "$\\sum r_xw_x-12k_v$ | A_flip_opt | I_flip1 | B_greedy | D_greedy | 精确 $D_2$ |"
    )
    lines.append(
        "| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- | :---: | "
        ":---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |"
    )
    top12_w3 = [r for r in w3_samples if r["margin"] is not None][:12]
    for i, r in enumerate(top12_w3, 1):
        lines.append(
            f"| {i} | {r['m']} | {r['delta']} | {r['P7']} | {r['min_e']} | {r['v']} | "
            f"**{r['eR']}** | {r['k']} | `{r['cdist']}` | {r['z_twin']} | {r['alpha_w']} | "
            f"{r['margin']} | {r['avg']} | {r['A_flip_opt']} | {r['I_flip1']} | "
            f"{r['B_greedy']} | {r['D_greedy']} | {r['D2']} |"
        )
    lines.append("")
    lines.append(
        "评估样本的 $m$ 分布：`"
        + str(dict(sorted(Counter(r["m"] for r in w3_samples).items())))
        + "`；评估样本余量（$e\\ge17$ 根处）分布：`"
        + str(
            dict(
                sorted(
                    Counter(
                        r["margin"] for r in w3_samples if r["margin"] is not None
                    ).items()
                )
            )
        )
        + "`。\n"
    )
    if len(w3_samples) >= 2:
        lines.append("### 3.3 最硬前 2 个样本边表\n")
        hard2 = sorted(
            [r for r in w3_samples if r["margin"] is not None],
            key=lambda r: (r["margin"], r["avg"], -r["min_e"]),
        )[:2]
        for idx, r in enumerate(hard2, 1):
            lines.append(
                f"**样本 3-{idx}**：$m={r['m']}$，$\\delta={r['delta']}$，"
                f"根 $v={r['v']}$，$\\deg=[{','.join(map(str, get_deg(r['adj'])))}]$，"
                f"余量 $={r['margin']}$，边表：\n"
            )
            lines.append("`" + edges_str(r["adj"]) + "`\n")

    # ------------------------------------------------------------------
    # 窗口 4 报告
    # ------------------------------------------------------------------
    lines.append(
        "\n## 4. 窗口 4：$D=8,\\delta\\le6$ 构型（$55\\le m\\le72,|P_8|\\le6$，$P_8$ 独立）\n"
    )
    lines.append("### 4.1 搜索方法\n")
    origin = w4_meta["starts_origin"]
    lines.append(
        "- **结构化起点**：`Clebsch+4` 随机极大扩展（"
        f"{origin.get('clebsch', 0)} 个）、`And(7)` 删边/补满扰动（{origin.get('and7', 0)} 个）、"
        f"`C5[4^5]` 删边/补满扰动（{origin.get('c5', 0)} 个），以及默认的随机极大无三角形合法起点"
        f"（{origin.get('random', 0)} 个）。\n"
        "- **定向退火目标**：在满足 $P_8$ 独立、$|P_8|\\le6$ 与窗口约束的前提下，"
        "最大化 $\\min_{v\\in P_8}e(R_v)$，并最小化根余量 $\\alpha_w(R_v)-k_v$"
        "（评分中优先压缩所有根中的最大余量，以逼近全根满足 $\\alpha_w\\le k_v$ 的存活构型）。\n"
        "- **边锚定约束**：使用 GPT 报告式 (8) "
        "$\\min_{uv\\in E}(k_u+k_v-2\\operatorname{MaxCut}(G[T_{uv}]))$，"
        "其中 $T_{uv}=V\\setminus(N(u)\\cup N(v))$，$k_x=e(R_x)-17$；"
        "小图 $G[T_{uv}]$ 的最大割用位掩码精确枚举计算。\n"
        f"- 样本池 {w4_meta['pool_size']} 张去重合法图，深算评估 120 张。\n"
    )
    lines.append("### 4.2 核心问题回答\n")
    lines.append(
        f"- 全搜索池中满足 **全部 $v\\in P_8$ 都有 $e(R_v)\\ge17$ 且 $\\alpha_w(R_v)\\le k_v$** "
        f"的存活样本数：**{w4_meta['pool_surv']}**（深算 120 张中有 **{w4_meta['selected_surv']}** 张）。\n"
        f"- 全池最小根余量 $\\min_{{v\\in P_8}}(\\alpha_w-k_v)$ = **{w4_meta['min_min_margin_pool']}**；"
        "全池最小最大根余量 $\\min_v\\max_{v\\in P_8}(\\alpha_w-k_v)$ = "
        f"**{w4_meta['min_max_margin_pool']}**；全池最大 $\\min_{{v\\in P_8}}e(R_v)$ = "
        f"**{w4_meta['max_min_e_pool']}**。\n"
        "- 所有深算样本均程序断言：$P_8$ 独立、$|P_8|\\le6$、$N(v)$ 全为 $\\le7$ 度点，"
        "且恒等式 $k_v=m-73+\\sum_{u\\sim v}(7-d_u)$ 对所有 $v\\in P_8$ 精确成立（0 失败）。\n"
    )
    lines.append(
        "### 4.3 最紧前 12 个样本（先按全根存活，再按最大根余量、最小根余量升序）\n"
    )
    lines.append(
        "注：表中详细指标取该图余量最小的 8 度根 $v$（tight root）；"
        "$\\min_v e$ 与 `最大余量` 给出全 $P_8$ 根的约束情况；"
        "`边锚定` 为式 (8) 的最小值（满足式 (8) 需 $\\ge0$）。\n"
    )
    lines.append(
        "| 排名 | $m$ | $\\delta$ | $|P_8|$ | $P_8$独立 | 根 $v$ | $e(R_v)$ | $k_v$ | "
        "$|P_8\\cap R_v|$ | $\\sum(7-d_u)$ | 恒等式 | $\\alpha_w-k_v$ | 最小余量 | 最大余量 | "
        "$\\min_v e$ | $\\sum r_xw_x-11k_v$ | 边锚定 | A_flip_opt | I_flip1 | B_greedy | D_greedy | 精确 $D_2$ |"
    )
    lines.append(
        "| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | "
        ":---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |"
    )
    for i, r in enumerate(w4_samples[:12], 1):
        lines.append(
            f"| {i} | {r['m']} | {r['delta']} | {r['P8']} | {'是' if r['P8_indep'] else '否'} | "
            f"{r['v']} | {r['eR']} | {r['k']} | {r['p_in']} | {r['sum7']} | "
            f"{'✓' if r['ident'] == r['k'] else '✗'} | {r['margin']} | {r['margin_min']} | "
            f"{r['margin_max']} | {r['min_e']} | {r['avg']} | {r['edge_anchor']} | "
            f"{r['A_flip_opt']} | {r['I_flip1']} | {r['B_greedy']} | {r['D_greedy']} | {r['D2']} |"
        )
    lines.append("")
    lines.append(
        "评估样本的 $m$ 分布：`"
        + str(dict(sorted(Counter(r["m"] for r in w4_samples).items())))
        + "`；最小余量分布：`"
        + str(dict(sorted(Counter(r["margin_min"] for r in w4_samples).items())))
        + "`；最大余量分布：`"
        + str(dict(sorted(Counter(r["margin_max"] for r in w4_samples).items())))
        + "`。\n"
    )
    lines.append(
        "评估样本的 $|P_8|$ 分布：`"
        + str(dict(sorted(Counter(r["P8"] for r in w4_samples).items())))
        + "`；存活样本的 $|P_8|$ 分布：`"
        + str(
            dict(
                sorted(
                    Counter(r["P8"] for r in w4_samples if r["survival"]).items()
                )
            )
        )
        + "`。\n"
    )
    lines.append(
        "评估样本边缘锚定最小值范围："
        f"[{min(r['edge_anchor'] for r in w4_samples)}, "
        f"{max(r['edge_anchor'] for r in w4_samples)}]；"
        f"满足式 (8)（所有边值 $\\ge0$）的样本数："
        f"{sum(1 for r in w4_samples if r['edge_anchor'] >= 0)} / {len(w4_samples)}。\n"
    )
    if len(w4_samples) >= 2:
        lines.append("### 4.4 最硬前 2 个样本边表\n")
        for idx, r in enumerate(w4_samples[:2], 1):
            lines.append(
                f"**样本 4-{idx}**：$m={r['m']}$，$\\delta={r['delta']}$，"
                f"$|P_8|={r['P8']}$，存活={'是' if r['survival'] else '否'}，"
                f"最小/最大余量=({r['margin_min']},{r['margin_max']})，"
                f"$\\min_v e={r['min_e']}$，边锚定={r['edge_anchor']}，"
                f"逐点度数序列：`{deg_str(r['adj'])}`，边表：\n"
            )
            lines.append("`" + edges_str(r["adj"]) + "`\n")

    elapsed = time.time() - t0
    lines.append("\n## 5. 运行与复现信息\n")
    lines.append(
        f"- 总耗时：**{elapsed:.2f} 秒**（全部窗口搜索 + 精确 $D_2$ + 报告生成）。\n"
        f"- 复现命令：`python python/erdos23_tools/probe_n4_targeted.py`\n"
        f"- 随机种子：窗口1 阶段A=123、阶段B=777、强化=888；窗口2=20261；"
        f"窗口3=88；窗口4=424242。\n"
        "- 说明：本报告仅为定向搜索与构型线索/反例排雷，不替代对全部 20 顶点无三角形图的普遍数学证明；"
        "全池候选均经过 `is_triangle_free(G)` 检查，每窗选取的 120 张深算样本均经过精确 $D_2(G)$ 计算。\n"
    )

    report_path = REPO_ROOT / "docs" / "n4_targeted_report.md"
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text("\n".join(lines), encoding="utf-8")
    print(f"报告已写入：{report_path}（总耗时 {time.time() - t0:.2f}s）")


if __name__ == "__main__":
    main()
