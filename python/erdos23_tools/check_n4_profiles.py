#!/usr/bin/env python3
"""Independent TCB-external integer profile & example verifier for Erdos23 (n = 4).

Reproduces every non-formal exact profile count reported in paper/erdos23_n4_lean4.tex
and cross-checks the surviving lists directly against lean/Erdos23/RootProfileN4.lean:
  1. D = 7: 172 valid Lean-domain profiles (171 with extra root-edge cap) -> 8 optimal rows (7 shapes).
  2. D = 8: 1,414 valid profiles ([3, 8, 63, 317, 1023]) -> 23 local survivors ([0, 4, 11, 7, 1])
            vs 888 without the u = 0 capacity bound (+865, incl. capacity_bound_necessary_at_u_zero)
            -> 1 global configuration (p=3, m=67, n7=7, U=[3, 3, 0, 0]).
  3. D = 9: exact 5 surviving (p, k, a, z, q) tuples in CaseN4Nine.candidates.
  4. D = 6 concrete 59-edge example (from docs/n4_targeted_report.md):
            alpha_w = 6 = k, sum f = 62 <= 78, sum g = 90 > 72.

Strictly outside the Lean TCB (purely diagnostic/reproducibility aid).
"""

from __future__ import annotations

import ast
import re
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]
ROOT_PROFILE_LEAN = REPO_ROOT / "lean" / "Erdos23" / "RootProfileN4.lean"

Pair = Tuple[int, int]
Profile = Tuple[Pair, ...]


def dr_weight(x: Pair) -> int:
    return max(0, 2 * x[1] - x[0])


def dr_f(x: Pair) -> int:
    return x[1] * dr_weight(x)


def dr_g(x: Pair) -> int:
    return max(0, x[0] - x[1]) * max(0, 2 * x[1] + 2 - x[0])


def flip_cap(k: int) -> int:
    return max(0, 3 * k - 1)


def count7(z: Profile) -> int:
    return sum(1 for d, _ in z if d == 7)


def count8(z: Profile) -> int:
    return sum(1 for d, _ in z if d == 8)


def ok_bool(D: int, k: int, m: int, z: Profile) -> bool:
    W = sum(dr_weight(x) for x in z)
    b = max(0, m - 59 - k)
    if k <= 3 and W > flip_cap(k):
        return False
    for x in z:
        wx = dr_weight(x)
        rem = max(0, k - wx)
        if rem <= 3 and max(0, W - wx - k) > flip_cap(rem):
            return False
    if sum(1 for x in z if 2 * dr_weight(x) > k) > 2:
        return False
    if sum(dr_weight(x) for x in z if x[0] == 8) > k:
        return False
    if sum(x[1] for x in z if 2 * (x[0] - x[1]) > D) > 17 + k:
        return False
    if D == 7:
        lb = min(b, 2)
        if any(x[0] - x[1] < lb for x in z):
            return False
        if sum(max(0, b - (x[0] - x[1])) * max(0, 3 - x[1]) for x in z) > b:
            return False
    # checkJ: eligible-neighbor independent-set weight test
    for i, x in enumerate(z):
        ws = sorted(
            dr_weight(y)
            for j, y in enumerate(z)
            if j != i
            and y[1] > 0
            and (x[0] - x[1]) + (y[0] - y[1]) <= D
            and (x[0] < 8 or y[0] < 8)
        )
        if len(ws) < x[1] or sum(ws[: x[1]]) > k:
            return False
    return True


def feasible(n: int, h: int, s: int, y: int, F: int, G: int) -> bool:
    return (
        h <= n
        and s <= 7 * n + h
        and y <= 6 * n
        and 11 * y <= F + 4 * s + 12 * n + h
        and 31 * y <= 4 * F + 3 * G + 6 * s + 39 * n + 13 * h
    )


def enumerate_valid_profiles(D: int, p: int, k: int, m: int) -> List[Profile]:
    """Exact generator matching ValidProfile D p k m z && okBool D k m z."""
    ts: List[Pair] = [
        (d, r)
        for d in range(D, -1, -1)
        for r in range(min(6, d) + 1)
        if dr_weight((d, r)) <= k
    ]
    n0 = 19 - D
    s0 = m + 17 + k - D
    y0 = 34 + 2 * k
    F0 = (19 - D) * k
    G0 = (D - 1) * k + m - 17
    if s0 < 0 or G0 < 0:
        return []
    out: List[Profile] = []
    cur: List[Pair] = []

    def dfs(idx: int, n: int, h: int, s: int, y: int, F: int, G: int) -> None:
        if n == 0:
            if s == 0 and y == 0 and h == 0:
                z = tuple(cur)
                if ok_bool(D, k, m, z):
                    out.append(z)
            return
        if idx >= len(ts):
            return
        x = ts[idx]
        if s > n * x[0] or not feasible(n, h, s, y, F, G):
            return
        ih = 1 if x[0] == 8 else 0
        fx = dr_f(x)
        gx = dr_g(x)
        if ih <= h and x[0] <= s and x[1] <= y and fx <= F and gx <= G:
            cur.append(x)
            dfs(idx, n - 1, h - ih, s - x[0], y - x[1], F - fx, G - gx)
            cur.pop()
        dfs(idx + 1, n, h, s, y, F, G)

    dfs(0, n0, p, s0, y0, F0, G0)
    return out


def high8(z: Profile) -> List[int]:
    return [r for d, r in z if d == 8]


def low8(z: Profile) -> List[Pair]:
    return [(d, r) for d, r in z if d < 8]


def capL(p: int, L: List[Pair]) -> int:
    return sum(min(p, r) for d, r in L if d < 7)


def greedyL(L: List[Pair]) -> int:
    return sum(min(r, 3, d // 2) for d, r in L)


def split_b(p: int, k: int, H: List[int], active: int, B: List[Pair], T: List[Pair]) -> bool:
    forced = sum(1 for d, r in B if d == 7 and r == 6 - p)
    c7B = sum(1 for d, _ in B if d == 7)
    c7T = sum(1 for d, _ in T if d == 7)
    return (
        sum(max(0, 2 * r + 2 - d) for d, r in B) <= k + 7
        and 17 <= sum(min(3, r) for _, r in T) + sum(min(r, 8 - r) for r in H)
        and all(d != 7 or r <= 6 - p for d, r in B)
        and sum(r for d, r in B if d == 7) + sum(H) <= 17 + k + c7B
        and 17 + k + max(0, active - c7B) <= sum(r for _, r in T) + sum(H)
        and all(r >= forced for _, r in T)
        and forced <= active
        and active + sum(1 for d, r in T if d == 7 and r == forced) <= c7B + c7T
    )


def check_b_bool(p: int, k: int, H: List[int], L: List[Pair], active: int) -> bool:
    def rec(i: int, need: int, B: List[Pair], T: List[Pair]) -> bool:
        if i == len(L):
            return need == 0 and split_b(p, k, H, active, B, T)
        x = L[i]
        rem = len(L) - i - 1
        if need > 0 and (x[0] != 7 or x[1] <= 6 - p):
            if rec(i + 1, need - 1, [x] + B, T):
                return True
        if need <= rem:
            if rec(i + 1, need, B, [x] + T):
                return True
        return False

    return rec(0, 6, [], [])


def local_filter_8(p: int, k: int, m: int, z: Profile, enforce_u0_cap: bool = True) -> bool:
    if m < 17 + 8 * (p + 1):
        return False
    H = high8(z)
    L = low8(z)
    if greedyL(L) < 17:
        return False
    c = sum(1 for d, _ in L if d == 7)
    n_lo = max(0, 2 * m - 120 - 2 * (p + 1))
    n_hi = 20 - (p + 1)
    for n7 in range(n_lo, n_hi + 1):
        if c > n7:
            continue
        u = n7 - c
        if any(r < u for r in H):
            continue
        if 8 - u > 73 + k - m or 5 * u > m - 17 - 8 * (p + 1):
            continue
        if u > 0 and H.count(4) < 2:
            continue
        for active in range(n7 - u + 1):
            cap_ok = (not enforce_u0_cap and u == 0) or (sum(H) <= capL(p, L) + active)
            if cap_ok and (u == 0 or check_b_bool(p, k, H, L, active)):
                return True
    return False


def global_cost_8(n7: int, U: Tuple[int, ...]) -> int:
    t = min(max(0, n7 - sum(U)), 4)
    return 7 * t - (t * t) // 2


def parse_lean_lists() -> Tuple[List[Tuple[int, int, Profile]], Dict[int, List[Tuple[int, int, Profile]]]]:
    txt = ROOT_PROFILE_LEAN.read_text(encoding="utf-8")
    m7 = re.search(r"def opt7Profiles : List \(ℕ × ℕ × RootProfile\) :=\s*(\[.*?\])\s*\ndef sevenParams", txt, re.S)
    assert m7, "Could not locate opt7Profiles in RootProfileN4.lean"
    opt7_raw = ast.literal_eval(m7.group(1))
    opt7 = [(m, q, tuple(z)) for m, q, z in opt7_raw]

    surv8: Dict[int, List[Tuple[int, int, Profile]]] = {1: []}
    m8 = re.search(r"def surv8Profiles : ℕ → List \(ℕ × ℕ × RootProfile\)(.*?)private def base8", txt, re.S)
    assert m8, "Could not locate surv8Profiles in RootProfileN4.lean"
    block = m8.group(1)
    for p in (2, 3, 4, 5):
        mp = re.search(rf"\|\s*{p}\s*=>\s*(\[.*?\])(?=\s*\||\s*$)", block, re.S)
        assert mp, f"Could not parse surv8Profiles {p}"
        raw = ast.literal_eval(mp.group(1))
        surv8[p] = [(m, k, tuple(z)) for m, k, z in raw]
    return opt7, surv8


def verify_d7(lean_opt7: List[Tuple[int, int, Profile]]) -> None:
    valid_172: List[Tuple[int, int, Profile]] = []
    valid_171: List[Tuple[int, int, Profile]] = []
    opt_rows: List[Tuple[int, int, Profile]] = []
    for k in range(11):
        for m in range(58, 70):
            for z in enumerate_valid_profiles(7, 0, k, m):
                valid_172.append((m, k, z))
                if m <= 17 + k + 49:
                    valid_171.append((m, k, z))
                c = 8 + count7(z)
                t = 66 + k - m
                for q in range(1, 20):
                    a = c - q
                    if (
                        2 * m <= 120 + q
                        and q <= c
                        and a <= 7
                        and a <= t <= 7 * a
                        and q * t <= 6 * (140 - 2 * m) - 2 * (120 + q - 2 * m)
                    ):
                        assert k == 3
                        opt_rows.append((m, q, z))
    shapes = {z for _, _, z in opt_rows}
    extra = [row for row in valid_172 if row not in valid_171]
    assert len(valid_172) == 172, len(valid_172)
    assert len(valid_171) == 171, len(valid_171)
    assert len(extra) == 1 and extra[0][:2] == (69, 2)
    assert len(opt_rows) == 8 and len(shapes) == 7
    assert sorted(opt_rows) == sorted(lean_opt7), "opt7Profiles mismatch!"
    print(f"[D=7] valid={len(valid_172)} (with edge cap={len(valid_171)}, extra={extra[0][:2]}), "
          f"opt_rows={len(opt_rows)} ({len(shapes)} distinct shapes) == Lean opt7Profiles [OK]")


def verify_d8(lean_surv8: Dict[int, List[Tuple[int, int, Profile]]]) -> None:
    init_counts = []
    local_counts = []
    ablation_counts = []
    surv_by_p: Dict[int, List[Tuple[int, int, Profile]]] = {}
    witness_z: Profile = (
        (8, 3), (8, 3), (8, 4), (7, 3), (7, 3),
        (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (5, 2),
    )
    witness_in_ablation = False

    for p in range(1, 6):
        init_p = []
        loc_p = []
        abl_p = []
        for k in range(9):
            for m in range(58, min(72, 68 + p - k) + 1):
                for z in enumerate_valid_profiles(8, p, k, m):
                    init_p.append((m, k, z))
                    if local_filter_8(p, k, m, z, enforce_u0_cap=True):
                        loc_p.append((m, k, z))
                    if local_filter_8(p, k, m, z, enforce_u0_cap=False):
                        abl_p.append((m, k, z))
                        if p == 3 and (m, k, z) == (67, 2, witness_z):
                            witness_in_ablation = True
        init_counts.append(len(init_p))
        local_counts.append(len(loc_p))
        ablation_counts.append(len(abl_p))
        surv_by_p[p] = loc_p
        assert sorted(loc_p) == sorted(lean_surv8[p]), f"surv8Profiles {p} mismatch!"

    assert init_counts == [3, 8, 63, 317, 1023] and sum(init_counts) == 1414
    assert local_counts == [0, 4, 11, 7, 1] and sum(local_counts) == 23
    assert ablation_counts == [0, 4, 36, 214, 634] and sum(ablation_counts) == 888
    assert witness_in_ablation

    # Global consistency check matching d8_global_verify
    global_survivors = []
    for p in range(1, 6):
        rows_p = surv_by_p[p]
        for m in sorted({r[0] for r in rows_p}):
            rows_pm = [r for r in rows_p if r[0] == m]
            for n7 in range(max(0, 2 * m - 120 - 2 * (p + 1)), 20 - (p + 1) + 1):
                vals = sorted({n7 - count7(tuple(low8(r[2]))) for r in rows_pm if count7(tuple(low8(r[2]))) <= n7}, reverse=True)
                # descending lists of length p+1 from vals
                def gen_u(start: int, need: int, acc: List[int]) -> None:
                    if need == 0:
                        U = tuple(acc)
                        if sum(U) > n7 or global_cost_8(n7, U) > m - 17 - 8 * (p + 1):
                            return
                        for u in U:
                            ok_u = False
                            for _, k, z in rows_pm:
                                H, L = high8(z), low8(z)
                                if (
                                    u == n7 - sum(1 for d, _ in L if d == 7)
                                    and 8 - u <= 73 + k - m
                                    and 5 * u <= m - 17 - 8 * (p + 1)
                                    and (u == 0 or H.count(4) >= 2)
                                    and sum(H) <= capL(p, L) + (sum(U) - u)
                                    and (
                                        u == 0
                                        or (
                                            sum(1 for w in U if w <= 2) >= 2 + (1 if u <= 2 else 0)
                                            and check_b_bool(p, k, H, L, sum(U) - u)
                                        )
                                    )
                                ):
                                    ok_u = True
                                    break
                            if not ok_u:
                                return
                        global_survivors.append((p, m, n7, list(U)))
                        return
                    for j in range(start, len(vals)):
                        acc.append(vals[j])
                        gen_u(j, need - 1, acc)
                        acc.pop()

                gen_u(0, p + 1, [])

    assert global_survivors == [(3, 67, 7, [3, 3, 0, 0])], global_survivors
    print(f"[D=8] init={sum(init_counts)} {init_counts}, local={sum(local_counts)} {local_counts} == Lean surv8Profiles, "
          f"ablation(drop u=0 cap)={sum(ablation_counts)} {ablation_counts} (+{sum(ablation_counts)-sum(local_counts)}), "
          f"global={global_survivors} [OK]")


def verify_d9() -> None:
    rows = []
    for p in (3, 4):
        for k in range(6):
            for a in range(17):
                for z in range(p + 1):
                    for q in range(11 - p):
                        if (
                            4 * (4 - p) + 4 * a + z <= 2 * k
                            and z <= k
                            and 4 + 2 * k + a <= q + p + z
                            and q + p <= k + (5 if z > 0 else 6)
                            and 5 * z + 4 * q <= 10 * k
                            and min(5 * z, 4 * max(0, q + p - 5)) <= 10 * k - 5 * z - 4 * q
                        ):
                            rows.append((p, k, a, z, q))
    expected = [(3, 2, 0, 0, 5), (4, 0, 0, 0, 0), (4, 1, 0, 0, 2), (4, 1, 0, 1, 1), (4, 2, 0, 0, 4)]
    assert rows == expected, rows
    print(f"[D=9] candidates={len(rows)}: {rows} [OK]")


def verify_d6_example() -> None:
    edges = [
        (0, 5), (0, 8), (0, 11), (0, 16), (0, 18), (0, 19),
        (1, 4), (1, 5), (1, 6), (1, 10), (1, 12), (1, 18),
        (2, 6), (2, 9), (2, 10), (2, 12), (2, 18), (2, 19),
        (3, 8), (3, 10), (3, 14), (3, 15), (3, 17), (3, 18),
        (4, 8), (4, 9), (4, 11), (4, 15), (4, 16),
        (5, 7), (5, 13), (5, 14), (5, 17),
        (6, 15), (6, 16),
        (7, 8), (7, 9), (7, 11), (7, 15), (7, 18),
        (8, 12), (8, 13),
        (9, 13), (9, 14), (9, 17),
        (10, 11), (10, 13), (10, 16),
        (11, 14), (11, 17),
        (12, 14), (12, 15), (12, 16),
        (13, 18), (13, 19),
        (14, 19), (15, 19), (16, 17), (17, 19),
    ]
    adj = [0] * 20
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    # Check triangle-free
    for u, v in edges:
        assert (adj[u] & adj[v]) == 0
    v = 3
    deg = [adj[x].bit_count() for x in range(20)]
    assert len(edges) == 59 and deg[v] == 6 and max(deg) == 6 and min(deg) == 4
    R = [x for x in range(20) if x != v and not ((adj[v] >> x) & 1)]
    r_mask = sum(1 << x for x in R)
    r = {x: (adj[x] & r_mask).bit_count() for x in R}
    eR = sum(r.values()) // 2
    k = eR - 17
    w = {x: max(0, 2 * r[x] - deg[x]) for x in R}
    # Max independent weight on R (13 vertices)
    alpha_w = 0
    for mask in range(1 << len(R)):
        ok = True
        tot = 0
        for i in range(len(R)):
            if (mask >> i) & 1:
                tot += w[R[i]]
                for j in range(i + 1, len(R)):
                    if ((mask >> j) & 1) and ((adj[R[i]] >> R[j]) & 1):
                        ok = False
                        break
                if not ok:
                    break
        if ok and tot > alpha_w:
            alpha_w = tot
    sum_f = sum(r[x] * w[x] for x in R)
    sum_g = sum((deg[x] - r[x]) * max(0, 2 * r[x] + 2 - deg[x]) for x in R)
    assert eR == 23 and k == 6 and sum(w.values()) == 16
    assert alpha_w == 6 and sum_f == 62 and sum_g == 90
    assert sum_f <= 13 * k and sum_g > 5 * k + len(edges) - 17
    print(f"[D=6 example] m=59, v=3, e(R)={eR}, k={k}, alpha_w={alpha_w}=k, "
          f"sum_f={sum_f}<=78, sum_g={sum_g}>72 [OK]")


def main() -> None:
    lean_opt7, lean_surv8 = parse_lean_lists()
    verify_d7(lean_opt7)
    verify_d8(lean_surv8)
    verify_d9()
    verify_d6_example()
    print("ALL INDEPENDENT PROFILE & EXAMPLE CHECKS PASSED.")


if __name__ == "__main__":
    main()
