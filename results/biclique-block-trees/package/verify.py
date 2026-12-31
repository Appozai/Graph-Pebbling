#!/usr/bin/env python3
"""Read-only independent verifier for Paper Y2:
Exact Pebbling Capacities on Bicliques and Biclique Block Trees.

Run with:   python3 verify.py
Rejects:    python3 -O verify.py  (assertions must be enabled)
"""
from __future__ import annotations
if not __debug__:
    raise SystemExit("verify.py requires assertions enabled (do not run with python3 -O).")

from collections import deque
from itertools import product
from pathlib import Path
import hashlib
import random
import re
import sys


# ---------------------------------------------------------------------------
# General pebbling helpers (exact legal-move BFS for small instances)
# ---------------------------------------------------------------------------

def carry(K: int, O: int) -> int:
    return min(K, (K + O) // 2)


def bfs_max_guarded_root(n: int, adj: dict[int, set[int]], init: tuple[int, ...],
                         guard: tuple[int, ...], root: int,
                         max_states: int = 50000) -> int:
    """Exact BFS over ALL legal pebbling move sequences (including guard loans
    and root firings). Returns max final stock at `root` among reachable states
    satisfying `state[v] >= guard[v]` for all v."""
    seen = {init}
    q = deque([init])
    best = init[root] if all(init[v] >= guard[v] for v in range(n)) else -1
    while q:
        st = q.popleft()
        if len(seen) > max_states:
            raise RuntimeError(f"BFS state limit exceeded ({max_states})")
        for u in range(n):
            if st[u] < 2:
                continue
            for v in adj[u]:
                nxt = list(st)
                nxt[u] -= 2
                nxt[v] += 1
                nt = tuple(nxt)
                if nt not in seen:
                    seen.add(nt)
                    q.append(nt)
                    if all(nt[w] >= guard[w] for w in range(n)):
                        if nt[root] > best:
                            best = nt[root]
    assert best >= 0, "Initial stock did not satisfy guards or no guarded state reachable"
    return best


def bfs_covers(n: int, adj: dict[int, set[int]], init: tuple[int, ...],
               demand: tuple[int, ...], max_states: int = 50000) -> bool:
    """Exact BFS deciding whether some legal sequence reaches E >= demand."""
    if all(init[v] >= demand[v] for v in range(n)):
        return True
    seen = {init}
    q = deque([init])
    while q:
        st = q.popleft()
        if len(seen) > max_states:
            raise RuntimeError(f"BFS state limit exceeded ({max_states})")
        for u in range(n):
            if st[u] < 2:
                continue
            for v in adj[u]:
                nxt = list(st)
                nxt[u] -= 2
                nxt[v] += 1
                nt = tuple(nxt)
                if all(nt[w] >= demand[w] for w in range(n)):
                    return True
                if nt not in seen:
                    seen.add(nt)
                    q.append(nt)
    return False


def complete_bipartite_adj(a: int, b: int) -> dict[int, set[int]]:
    adj = {i: set(range(a, a + b)) for i in range(a)}
    for j in range(a, a + b):
        adj[j] = set(range(a))
    return adj


# ---------------------------------------------------------------------------
# 1. Six-aggregate characterization on K_{a,b}
# ---------------------------------------------------------------------------

def aggregate_criterion(a: int, b: int, C: tuple[int, ...],
                        I: tuple[int, ...], D: tuple[int, ...]) -> bool:
    pA = nA = oA = pB = nB = oB = 0
    for i in range(a):
        s = C[i] + I[i]
        if s >= D[i]:
            pA += (s - D[i]) // 2
            oA += (s - D[i]) % 2
        else:
            nA += D[i] - s
    for j in range(a, a + b):
        s = C[j] + I[j]
        if s >= D[j]:
            pB += (s - D[j]) // 2
            oB += (s - D[j]) % 2
        else:
            nB += D[j] - s
    sA = pA - nB
    sB = pB - nA
    if sA >= 0 and sB >= 0:
        return True
    if sA < 0 and sB >= -sA + max(-sA - oA, 0):
        return True
    if sB < 0 and sA >= -sB + max(-sB - oB, 0):
        return True
    return False


def check_six_aggregate() -> int:
    rng = random.Random(20261229)
    checked = 0
    for a, b in [(2, 2), (2, 3), (3, 3)]:
        adj = complete_bipartite_adj(a, b)
        n = a + b
        # Deterministic edge cases covering all 3 branches, deficits, odd surpluses, prepaid I.
        cases = [
            ((0,) * n, (0,) * n, (0,) * n),
            ((1,) * n, (0,) * n, (1,) * n),
            ((2,) + (0,) * (n - 1), (0,) * n, (0,) * a + (1,) + (0,) * (b - 1)),
            ((0,) * a + (4,) + (0,) * (b - 1), (0,) * n, (1,) + (0,) * (a - 1) + (0,) * b),
        ]
        # Random small instances with mass <= 7 so BFS is fast and exact.
        for _ in range(40):
            C = tuple(rng.randint(0, 2) for _ in range(n))
            I = tuple(rng.randint(0, 1) if rng.random() < 0.35 else 0 for _ in range(n))
            total = sum(C) + sum(I)
            if total > 7:
                C = tuple(min(x, 1) for x in C)
                I = (0,) * n
            D = tuple(rng.randint(0, 2) for _ in range(n))
            cases.append((C, I, D))
        for C, I, D in cases:
            init = tuple(C[i] + I[i] for i in range(n))
            if sum(init) > 7:
                continue
            got_bfs = bfs_covers(n, adj, init, D)
            got_crit = aggregate_criterion(a, b, C, I, D)
            assert got_bfs == got_crit, (
                f"K_{{{a},{b}}} mismatch: C={C}, I={I}, D={D}, bfs={got_bfs}, crit={got_crit}"
            )
            checked += 1
    # Explicit negative-A and negative-B boundary witnesses on K_{2,3}
    # A = {0,1}, B = {2,3,4}: C=(0, 1, 1, 1, 6), D=(1, 0, 1, 1, 0)
    # pA=0, nA=1, oA=1; pB=3, nB=0, oB=0; sA=0, sB=2 -> True
    k23 = complete_bipartite_adj(2, 3)
    assert aggregate_criterion(2, 3, (0, 1, 1, 1, 6), (0,) * 5, (1, 0, 1, 1, 0))
    assert bfs_covers(5, k23, (0, 1, 1, 1, 6), (1, 0, 1, 1, 0))
    # Negative-A tight boundary: pA=0, nA=0, oA=1, nB=2, sA=-2 -> need sB >= 2 + max(2-1,0) = 3
    C_tight_ok = (0, 1, 0, 0, 6)
    D_tight_ok = (0, 0, 1, 1, 0)
    assert aggregate_criterion(2, 3, C_tight_ok, (0,) * 5, D_tight_ok)
    assert bfs_covers(5, k23, C_tight_ok, D_tight_ok)
    C_tight_no = (0, 1, 0, 0, 5)
    assert not aggregate_criterion(2, 3, C_tight_no, (0,) * 5, D_tight_ok)
    assert not bfs_covers(5, k23, C_tight_no, D_tight_ok)
    # Transposed negative-B tight boundary: pB=0, nB=0, oB=1, nA=2, sB=-2 -> need sA >= 2 + max(2-1,0) = 3
    C_negb_ok = (6, 0, 1, 0, 0)
    D_negb_ok = (0, 2, 0, 0, 0)
    assert aggregate_criterion(2, 3, C_negb_ok, (0,) * 5, D_negb_ok)
    assert bfs_covers(5, k23, C_negb_ok, D_negb_ok)
    C_negb_no = (5, 0, 1, 0, 0)
    assert not aggregate_criterion(2, 3, C_negb_no, (0,) * 5, D_negb_ok)
    assert not bfs_covers(5, k23, C_negb_no, D_negb_ok)
    checked += 5
    return checked


# ---------------------------------------------------------------------------
# 2. Guarded biclique response and saturated radius-2 response
# ---------------------------------------------------------------------------

def sat_rad2_response(C: tuple[int, ...], g: tuple[int, ...],
                      root: int, M: set[int], F: set[int]) -> int:
    S = sum((C[m] - g[m]) // 2 for m in M)
    O = sum((C[m] - g[m]) % 2 for m in M)
    K = sum((C[f] - g[f]) // 2 for f in F)
    return C[root] + S + carry(K, O)


def check_guarded_responses() -> int:
    rng = random.Random(20261230)
    checked = 0
    # Standard bicliques K_{a,b}
    for a, b in [(1, 2), (2, 2), (2, 3), (3, 2)]:
        adj = complete_bipartite_adj(a, b)
        n = a + b
        root = 0
        M = set(range(a, a + b))
        F = set(range(1, a))
        for _ in range(18):
            g = tuple(rng.randint(0, 1) for _ in range(n))
            C = tuple(g[i] + rng.randint(0, 2) for i in range(n))
            if sum(C) > 8:
                continue
            got = bfs_max_guarded_root(n, adj, C, g, root)
            exp = sat_rad2_response(C, g, root, M, F)
            assert got == exp, f"K_{{{a},{b}}} guarded mismatch: C={C}, g={g}, bfs={got}, exp={exp}"
            checked += 1
    # Saturated radius-2 graphs with extra edges inside M and inside F
    for m_sz, f_sz in [(2, 2), (3, 2)]:
        n = 1 + m_sz + f_sz
        root = 0
        M = set(range(1, 1 + m_sz))
        F = set(range(1 + m_sz, n))
        adj = {i: set() for i in range(n)}
        for m in M:
            adj[root].add(m)
            adj[m].add(root)
            for f in F:
                adj[m].add(f)
                adj[f].add(m)
        # Add ALL edges inside M and inside F!
        for m1 in M:
            for m2 in M:
                if m1 != m2:
                    adj[m1].add(m2)
        for f1 in F:
            for f2 in F:
                if f1 != f2:
                    adj[f1].add(f2)
        for _ in range(15):
            g = tuple(rng.randint(0, 1) for _ in range(n))
            C = tuple(g[i] + rng.randint(0, 2) for i in range(n))
            if sum(C) > 8:
                continue
            got = bfs_max_guarded_root(n, adj, C, g, root)
            exp = sat_rad2_response(C, g, root, M, F)
            assert got == exp, f"SatRad2({m_sz},{f_sz}) mismatch: C={C}, g={g}, bfs={got}, exp={exp}"
            checked += 1
    return checked


# ---------------------------------------------------------------------------
# 3. Sharp positive K_{2,m} guarded fan capacity
# ---------------------------------------------------------------------------

def fan_total_max(T: int, L: int, m: int, a: int, g: int) -> int:
    return max(2 * T - 1 - L + m + a + g, 4 * T - 1 - 3 * L - m + 2 * a + g)


def fan_cap(T: int, L: int, m: int, a: int, g: int) -> int:
    return max(2 * T - 2 - 2 * L + a + g, 4 * T - 2 - 4 * L - 2 * m + 2 * a + g)


def check_fan_capacity() -> int:
    checked = 0
    for m in [1, 2, 3]:
        M = set(range(2, 2 + m))
        F = {1}
        for L in [0, 1]:
            for T in range(L + 1, 5):
                for a in range(m + 1):
                    for g in [0, 1]:
                        guard = (0, g) + (1,) * a + (0,) * (m - a)
                        Mstar = fan_total_max(T, L, m, a, g)
                        cap = fan_cap(T, L, m, a, g)
                        assert cap == Mstar - (m + 1 + L)
                        # Check upper bound by enumerating losing excess profiles up to Mstar+1
                        # (use exact response formula, which is already checked against BFS above).
                        R0 = T - 1 - L
                        # Check explicit extremal witness achieves response == T - 1 and mass == Mstar.
                        u = m - a
                        if m + u >= 2 * R0 + 2:
                            C_wit = (L, 2 * R0 + g + 1) + (2,) * a + (1,) * u
                        else:
                            C_wit = (L, 2 * (2 * R0 + 1 - u) + g + 1) + (1,) * m
                        assert sum(C_wit) == Mstar
                        assert sat_rad2_response(C_wit, guard, 0, M, F) == T - 1
                        assert (C_wit[0] == 0 if L == 0 else C_wit[0] >= 1)
                        assert all(C_wit[i] >= 1 for i in range(1, 2 + m))
                        # Exhaustive search over losing mass = Mstar + 1 (if small enough)
                        # Verify no admissible config of mass Mstar + 1 loses (using bounded search
                        # on root h in {L} if L=0 else [1, T-1], branches >= 1, far hub from mass remainder).
                        h_vals = [0] if L == 0 else list(range(1, T))
                        target_mass = Mstar + 1
                        # Enumerate branch stocks summing to at most target_mass - h - 1
                        def enum_branches(idx: int, rem: int, acc: list[int]):
                            if idx == m:
                                if rem >= 1:
                                    C = (h, rem) + tuple(acc)
                                    assert sat_rad2_response(C, guard, 0, M, F) >= T, (
                                        f"Found loser above Mstar: {C}, T={T}, L={L}, m={m}, a={a}, g={g}"
                                    )
                                return
                            # Only need values up to 2*(T-1) + guard[2+idx] + 1
                            hi = min(rem - (m - idx), 2 * (T - 1) + guard[2 + idx] + 1)
                            for v in range(1, hi + 1):
                                acc.append(v)
                                enum_branches(idx + 1, rem - v, acc)
                                acc.pop()
                        for h in h_vals:
                            rem = target_mass - h
                            if rem >= m + 1:
                                enum_branches(0, rem, [])
                        checked += 1
    return checked


# ---------------------------------------------------------------------------
# 4. Biclique block-tree composition & Option max-plus losing capacity DP
# ---------------------------------------------------------------------------

def tree_response(node: dict, C: dict[int, int], g: dict[int, int]) -> int:
    r = node["root"]
    return C[r] + sum(block_increment(b, C, g) for b in node["children"])


def block_increment(block: dict, C: dict[int, int], g: dict[int, int]) -> int:
    S = sum((tree_response(t, C, g) - g[t["root"]]) // 2 for t in block["middle"])
    O = sum((tree_response(t, C, g) - g[t["root"]]) % 2 for t in block["middle"])
    K = sum((tree_response(t, C, g) - g[t["root"]]) // 2 for t in block["far"])
    return S + carry(K, O)


def tree_verts(node: dict) -> list[int]:
    vs = [node["root"]]
    for b in node["children"]:
        for t in b["middle"] + b["far"]:
            vs.extend(tree_verts(t))
    return vs


def tree_adj(node: dict, adj: dict[int, set[int]] | None = None) -> dict[int, set[int]]:
    if adj is None:
        adj = {v: set() for v in tree_verts(node)}
    r = node["root"]
    for b in node["children"]:
        mroots = [t["root"] for t in b["middle"]]
        froots = [t["root"] for t in b["far"]]
        for m in mroots:
            adj[r].add(m)
            adj[m].add(r)
            for f in froots:
                adj[m].add(f)
                adj[f].add(m)
        for t in b["middle"] + b["far"]:
            tree_adj(t, adj)
    return adj


def dp_vertex(node: dict, base: dict[int, int], guard: dict[int, int],
              allowed: set[int], budget: int) -> dict[int, int]:
    """Returns dict mapping exact effective stock q <= budget to max subtree initial mass."""
    r = node["root"]
    child_dps = [dp_block(b, base, guard, allowed, budget) for b in node["children"]]
    # Convolve child block increments
    conv: dict[int, int] = {0: 0}
    for cdp in child_dps:
        nxt: dict[int, int] = {}
        for p0, m0 in conv.items():
            for p1, m1 in cdp.items():
                p = p0 + p1
                if p <= budget:
                    val = m0 + m1
                    if p not in nxt or val > nxt[p]:
                        nxt[p] = val
        conv = nxt
    res: dict[int, int] = {}
    c_min = max(base[r], guard[r])
    c_vals = range(c_min, budget + 1) if r in allowed else ([base[r]] if base[r] <= budget and base[r] >= guard[r] else [])
    for c in c_vals:
        for p, mp in conv.items():
            q = c + p
            if q <= budget:
                val = c + mp
                if q not in res or val > res[q]:
                    res[q] = val
    return res


def dp_block(block: dict, base: dict[int, int], guard: dict[int, int],
             allowed: set[int], budget: int) -> dict[int, int]:
    """Returns dict mapping exact block increment p <= budget to max private initial mass."""
    # Middle convolution tracking (S, O) with S <= budget
    mconv: dict[tuple[int, int], int] = {(0, 0): 0}
    for t in block["middle"]:
        tb = 2 * budget + guard[t["root"]] + 1
        tdp = dp_vertex(t, base, guard, allowed, tb)
        nxt: dict[tuple[int, int], int] = {}
        for (S0, O0), m0 in mconv.items():
            for qt, mt in tdp.items():
                if qt < guard[t["root"]]:
                    continue
                pt = (qt - guard[t["root"]]) // 2
                ot = (qt - guard[t["root"]]) % 2
                if S0 + pt <= budget:
                    key = (S0 + pt, O0 + ot)
                    val = m0 + mt
                    if key not in nxt or val > nxt[key]:
                        nxt[key] = val
        mconv = nxt
    # Far convolution tracking K <= 2 * budget + 1
    kmax = 2 * budget + 1
    fconv: dict[int, int] = {0: 0}
    for t in block["far"]:
        tb = 4 * budget + guard[t["root"]] + 3
        tdp = dp_vertex(t, base, guard, allowed, tb)
        nxt_f: dict[int, int] = {}
        for K0, m0 in fconv.items():
            for qt, mt in tdp.items():
                if qt < guard[t["root"]]:
                    continue
                pt = (qt - guard[t["root"]]) // 2
                if K0 + pt <= kmax:
                    K = K0 + pt
                    val = m0 + mt
                    if K not in nxt_f or val > nxt_f[K]:
                        nxt_f[K] = val
        fconv = nxt_f
    res: dict[int, int] = {}
    for (S, O), mm in mconv.items():
        for K, mf in fconv.items():
            p = S + carry(K, O)
            if p <= budget:
                val = mm + mf
                if p not in res or val > res[p]:
                    res[p] = val
    return res


def dp_losing_capacity(node: dict, base: dict[int, int], guard: dict[int, int],
                       allowed: set[int], target: int) -> int | None:
    if target == 0:
        return None
    table = dp_vertex(node, base, guard, allowed, target - 1)
    if not table:
        return None
    return max(table.values()) - sum(base.values())


def check_block_trees() -> tuple[int, int]:
    # Build K_{2,2} glued to K_{1,2} at vertex 1:
    # Block 1 at root 0: middle=[1 (with child K_{1,2}: middle=[4,5], far=[]), 2], far=[3]
    bt_big = {
        "root": 0,
        "children": [
            {
                "middle": [
                    {"root": 1, "children": [{"middle": [{"root": 4, "children": []}, {"root": 5, "children": []}], "far": []}]},
                    {"root": 2, "children": []},
                ],
                "far": [{"root": 3, "children": []}],
            }
        ],
    }
    # Verify exact single-articulation composition against BFS on smaller glued graphs
    p3 = {"root": 0, "children": [{"middle": [{"root": 1, "children": [{"middle": [{"root": 2, "children": []}], "far": []}]}], "far": []}]}
    k22_plus_k11 = {
        "root": 0,
        "children": [
            {
                "middle": [
                    {"root": 1, "children": [{"middle": [{"root": 4, "children": []}], "far": []}]},
                    {"root": 2, "children": []},
                ],
                "far": [{"root": 3, "children": []}],
            }
        ],
    }
    k11_k11_shared = {
        "root": 0,
        "children": [
            {"middle": [{"root": 1, "children": []}], "far": []},
            {"middle": [{"root": 2, "children": []}], "far": []},
        ],
    }
    rng = random.Random(20261231)
    comp_checks = 0
    for tree in [p3, k11_k11_shared, k22_plus_k11]:
        vs = sorted(tree_verts(tree))
        assert len(vs) == len(set(vs))
        n = len(vs)
        adj = tree_adj(tree)
        for _ in range(15):
            g = {v: rng.randint(0, 1) for v in vs}
            C = {v: g[v] + rng.randint(0, 2) for v in vs}
            if sum(C.values()) > 8:
                continue
            init = tuple(C[v] for v in range(n))
            guard = tuple(g[v] for v in range(n))
            got = bfs_max_guarded_root(n, adj, init, guard, tree["root"])
            exp = tree_response(tree, C, g)
            assert got == exp, f"BlockTree mismatch: C={C}, g={g}, bfs={got}, exp={exp}"
            comp_checks += 1

    # Verify Option max-plus losing capacity DP including `none` vs `some 0`
    k11 = {"root": 0, "children": [{"middle": [{"root": 1, "children": []}], "far": []}]}
    dp_checks = 0
    # Case 1: T = 0 -> None (not 0)
    assert dp_losing_capacity(k11, {0: 0, 1: 0}, {0: 0, 1: 0}, set(), 0) is None
    dp_checks += 1
    # Case 2: T = 1, base = guard = 0, allowed = empty -> Some 0 (distinct from None!)
    assert dp_losing_capacity(k11, {0: 0, 1: 0}, {0: 0, 1: 0}, set(), 1) == 0
    dp_checks += 1
    # Case 3: T = 1, base = 1, guard = 0, allowed = all -> None (even with positive T!)
    assert dp_losing_capacity(k11, {0: 1, 1: 1}, {0: 0, 1: 0}, {0, 1}, 1) is None
    dp_checks += 1

    # Compare DP vs brute-force enumeration using exact pullback-safe ranges
    for tree, allowed, base, guard, target in [
        (p3, {0, 1, 2}, {0: 0, 1: 1, 2: 1}, {0: 0, 1: 0, 2: 1}, 3),
        (p3, {1, 2}, {0: 0, 1: 0, 2: 0}, {0: 0, 1: 0, 2: 0}, 2),
        (k11_k11_shared, {0, 1, 2}, {0: 0, 1: 1, 2: 1}, {0: 0, 1: 1, 2: 0}, 3),
        (k22_plus_k11, {0, 1, 2, 3, 4}, {0: 0, 1: 1, 2: 1, 3: 1, 4: 0}, {0: 0, 1: 0, 2: 1, 3: 0, 4: 0}, 2),
        (bt_big, {1, 2, 3, 4, 5}, {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 0}, {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 0}, 2),
    ]:
        vs = sorted(tree_verts(tree))
        got_dp = dp_losing_capacity(tree, base, guard, allowed, target)
        # Compute exact per-vertex upper bound from the pullback rules
        vcap: dict[int, int] = {}
        def fill_caps(node: dict, bud: int):
            r = node["root"]
            vcap[r] = bud
            for b in node["children"]:
                for t in b["middle"]:
                    fill_caps(t, 2 * bud + guard[t["root"]] + 1)
                for t in b["far"]:
                    fill_caps(t, 4 * bud + guard[t["root"]] + 3)
        fill_caps(tree, target - 1)
        ranges = [range(base[v], (max(base[v], vcap[v]) if v in allowed else base[v]) + 1) for v in vs]
        best_bf: int | None = None
        for vals in product(*ranges):
            C = {v: val for v, val in zip(vs, vals)}
            if any(C[v] < guard[v] for v in vs):
                continue
            if tree_response(tree, C, guard) < target:
                ex = sum(C.values()) - sum(base.values())
                if best_bf is None or ex > best_bf:
                    best_bf = ex
        assert got_dp == best_bf, f"DP mismatch on {vs}: dp={got_dp}, bf={best_bf}"
        dp_checks += 1
    return comp_checks, dp_checks


# ---------------------------------------------------------------------------
# 5. Pin and checksum verification
# ---------------------------------------------------------------------------

def check_pins() -> int:
    pkg = Path(__file__).resolve().parent
    tc = (pkg / "lean-toolchain").read_text().strip()
    assert tc == "leanprover/lean4:v4.37.1", f"Unexpected lean-toolchain: {tc}"
    lf = (pkg / "lakefile.toml").read_text()
    assert 'rev = "v4.37.1"' in lf, "lakefile.toml missing v4.37.1 pin"
    sha_file = pkg / "SOURCES.sha256"
    count = 2
    assert sha_file.is_file(), f"Missing SOURCES.sha256 in {pkg}"
    for line in sha_file.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split(None, 1)
        target = pkg / rel
        assert target.exists(), f"Missing file in SOURCES.sha256: {rel}"
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        assert actual == digest, f"SHA-256 mismatch for {rel}: expected {digest}, got {actual}"
        count += 1
    return count


def main() -> int:
    c1 = check_six_aggregate()
    c2 = check_guarded_responses()
    c3 = check_fan_capacity()
    c4, c5 = check_block_trees()
    c6 = check_pins()
    print(f"[PASS] six_aggregate={c1} guarded_responses={c2} fan_capacity={c3} "
          f"block_tree_comp={c4} block_tree_dp={c5} pins_and_sha={c6}")
    return 0



def _assert_exact_pin_set():
    import hashlib as _hashlib
    from pathlib import Path as _Path
    _pkg = _Path(__file__).resolve().parent
    _manifest = _pkg / "SOURCES.sha256"
    assert _manifest.is_file(), f"Missing SOURCES.sha256 in {_pkg}"
    _required = {
        'lake-manifest.json',
        'lakefile.toml',
        'lean-toolchain',
        'src/BicliqueBlockTree.lean',
        'src/CompleteBipartiteExact.lean',
        'src/GuardedBiclique.lean',
        'src/PaperY2Audit.lean',
        'src/PebblingCore.lean',
        'verify.py',
    }
    for _rel in sorted(_required):
        assert (_pkg / _rel).is_file(), f"Missing required package file: {_rel}"
    _pinned = {}
    for _raw in _manifest.read_text(encoding="utf-8").splitlines():
        _line = _raw.strip()
        if not _line:
            continue
        _parts = _line.split(None, 1)
        assert len(_parts) == 2, f"Malformed SOURCES.sha256 line: {_line!r}"
        _digest = _parts[0]
        _rel = _parts[1].lstrip("*").removeprefix("./")
        assert len(_digest) == 64 and all(_c in "0123456789abcdef" for _c in _digest), f"Bad digest for {_rel}"
        assert _rel not in _pinned, f"Duplicate pin in SOURCES.sha256: {_rel}"
        _pinned[_rel] = _digest
    _expected = set(_required) | {
        _p.relative_to(_pkg).as_posix()
        for _p in (_pkg / "src").rglob("*.lean")
    }
    assert set(_pinned) == _expected, (
        f"SOURCES.sha256 inventory mismatch: unpinned={sorted(_expected - set(_pinned))}, extra={sorted(set(_pinned) - _expected)}"
    )
    for _rel, _exp in sorted(_pinned.items()):
        _act = _hashlib.sha256((_pkg / _rel).read_bytes()).hexdigest()
        assert _act == _exp, f"SHA-256 mismatch for {_rel}: {_act} != {_exp}"

if __name__ == "__main__":
    _assert_exact_pin_set()
    raise SystemExit(main())
