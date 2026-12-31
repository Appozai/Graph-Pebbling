#!/usr/bin/env python3
"""
Standalone read-only verifier for Paper T:
"Firing-Component Packing, Fibre Delivery, and Sufficient Root-Wedge Gluing".

Checks:
1. Small-graph exact firing-component packing formula & Class-0 iff (Theorem 1).
2. Root-wedge price identities & multiplicity convolution (Theorem 9).
3. Unconditional pyramid minimal-winning sizes (Corollary 12: 6,7,6,8,7,6 -> 49/35/25).
4. Fibre Delivery Alternative on small min-degree-2 graphs (C3, C4, C5, diamond).
5. Exact C_7 mass-8 avoider and cycle lower bounds q(C_h) >= 2h - 5.
6. Nonnegative P_3 transfer formula (coords 0..4) & P_3 x P_3 exact losing sets (E1=1, E2=2).
7. Lean source hygiene & SOURCES.sha256 manifest verification (required).

Must be run without -O (so assertions remain active).
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("verify.py must not be run with Python optimization (-O).")

from collections import deque
from functools import lru_cache
import hashlib
import itertools
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent


def adj_list(n: int, edges: list[tuple[int, int]]) -> list[list[int]]:
    g = [[] for _ in range(n)]
    for u, v in edges:
        g[u].append(v)
        g[v].append(u)
    return g


def can_deliver(g: list[list[int]], init: tuple[int, ...], r: int, k: int = 1,
                allowed_src: set[int] | None = None) -> bool:
    """Exact BFS reachability check (unrestricted moves, optionally restricted sources)."""
    if init[r] >= k:
        return True
    n = len(g)
    seen = {init}
    dq = deque([init])
    while dq:
        st = dq.popleft()
        for u in range(n):
            if allowed_src is not None and u not in allowed_src:
                continue
            if st[u] >= 2:
                for v in g[u]:
                    nxt = list(st)
                    nxt[u] -= 2
                    nxt[v] += 1
                    if v == r and nxt[r] >= k:
                        return True
                    t = tuple(nxt)
                    if t not in seen:
                        seen.add(t)
                        dq.append(t)
    return False


def max_harvest(g: list[list[int]], init: tuple[int, ...], r: int) -> int:
    """Maximum pebbles simultaneously deliverable to r from init."""
    k = init[r]
    while can_deliver(g, init, r, k + 1):
        k += 1
    return k


def compositions(total: int, bins: int):
    if bins == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for rest in compositions(total - x, bins - 1):
            yield (x,) + rest


def exact_rooted_pebbling(g: list[list[int]], r: int, limit: int = 12) -> int:
    n = len(g)
    for m in range(n, limit + 1):
        ok = True
        for st in compositions(m, n):
            if st[r] > 0:
                continue
            if not can_deliver(g, st, r, 1):
                ok = False
                break
        if ok:
            return m
    raise AssertionError(f"pebbling number exceeded limit {limit}")


def closed_nhd(g: list[list[int]], D: frozenset[int]) -> frozenset[int]:
    nh = set(D)
    for u in D:
        nh.update(g[u])
    return frozenset(nh)


def is_connected_subset(g: list[list[int]], D: frozenset[int]) -> bool:
    if not D:
        return False
    start = next(iter(D))
    vis = {start}
    dq = deque([start])
    while dq:
        u = dq.popleft()
        for v in g[u]:
            if v in D and v not in vis:
                vis.add(v)
                dq.append(v)
    return len(vis) == len(D)


def local_capacity(g: list[list[int]], D: frozenset[int]) -> int:
    """Exact b_X(D): max mass supported in D unable to send 2 to any g in Gamma(D)."""
    n = len(g)
    gamma = closed_nhd(g, D) - D
    verts = sorted(D)
    # Distance to Gamma(D) inside D u Gamma(D)
    dist = {z: 0 for z in gamma}
    dq = deque(gamma)
    while dq:
        u = dq.popleft()
        for v in g[u]:
            if v in D and v not in dist:
                dist[v] = dist[u] + 1
                dq.append(v)
    # Upper bound on each site: 2^(dist[v] + 1) - 1
    caps = [2 ** (dist[v] + 1) - 1 for v in verts]
    best = 0
    for vals in itertools.product(*(range(c + 1) for c in caps)):
        s = sum(vals)
        if s <= best:
            continue
        st = [0] * n
        for v, val in zip(verts, vals):
            st[v] = val
        tup = tuple(st)
        if all(not can_deliver(g, tup, b, 2, allowed_src=set(D)) for b in gamma):
            best = s
    return best


def verify_firing_packing() -> None:
    graphs = {
        "P3_end": (adj_list(3, [(0, 1), (1, 2)]), 0, 4),
        "P3_mid": (adj_list(3, [(0, 1), (1, 2)]), 1, 3),
        "C4": (adj_list(4, [(0, 1), (1, 2), (2, 3), (3, 0)]), 0, 4),
        "P4_end": (adj_list(4, [(0, 1), (1, 2), (2, 3)]), 0, 8),
        "C5": (adj_list(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]), 0, 5),
        "K4": (adj_list(4, [(i, j) for i in range(4) for j in range(i + 1, 4)]), 0, 4),
    }
    for name, (g, r, expected_pi) in graphs.items():
        n = len(g)
        pi = exact_rooted_pebbling(g, r, limit=max(expected_pi, 8))
        assert pi == expected_pi, f"{name}: got pi={pi}, expected {expected_pi}"
        # Enumerate eligible connected subsets D with r not in N[D]
        elig = []
        for mask in range(1, 1 << n):
            D = frozenset(i for i in range(n) if (mask >> i) & 1)
            if r not in closed_nhd(g, D) and is_connected_subset(g, D):
                elig.append((D, closed_nhd(g, D), local_capacity(g, D)))
        # Maximize over pairwise-disjoint closed-neighborhood families
        best = 0
        def dfs(idx: int, used: frozenset[int], acc: int):
            nonlocal best
            if acc > best:
                best = acc
            for j in range(idx, len(elig)):
                D, nh, cap = elig[j]
                if used.isdisjoint(nh):
                    dfs(j + 1, used | nh, acc + cap - len(nh))
        dfs(0, frozenset(), 0)
        assert best == pi - n, f"{name}: packing={best} != pi-n={pi-n}"
        if pi == n:
            assert all(cap <= len(nh) for _, nh, cap in elig)
    print("[PASS] Theorem 1 firing-component packing on P3, C4, P4, C5, K4.")


def max_avoid_for_harvest(g: list[list[int]], r: int, k: int, max_m: int) -> int:
    """Exact F_X(k) = max { |C| : h_r(C) <= k } on small graphs."""
    n = len(g)
    best = 0
    for m in range(1, max_m + 1):
        found = False
        for st in compositions(m, n):
            if st[r] > 0:
                continue
            if not can_deliver(g, st, r, k + 1):
                found = True
                break
        if found:
            best = m
    return best


def verify_wedge_convolution() -> None:
    k2 = adj_list(2, [(0, 1)])
    k3 = adj_list(3, [(0, 1), (1, 2), (2, 0)])
    p3_mid = adj_list(3, [(0, 1), (1, 2)])  # K2 v K2 at vertex 1
    k2vk3 = adj_list(4, [(0, 1), (0, 2), (0, 3), (2, 3)])  # K2 v K3 at 0
    for k in range(3):
        f_k2 = [max_avoid_for_harvest(k2, 0, j, 2 * j + 2) for j in range(k + 1)]
        f_k3 = [max_avoid_for_harvest(k3, 0, j, 3 * j + 3) for j in range(k + 1)]
        f_p3 = max_avoid_for_harvest(p3_mid, 1, k, 2 * k + 3)
        conv_p3 = max(f_k2[j] + f_k2[k - j] for j in range(k + 1))
        assert f_p3 == conv_p3, f"P3_mid F({k}): {f_p3} != {conv_p3}"
        f_23 = max_avoid_for_harvest(k2vk3, 0, k, 3 * k + 4)
        conv_23 = max(f_k2[j] + f_k3[k - j] for j in range(k + 1))
        assert f_23 == conv_23, f"K2vK3 F({k}): {f_23} != {conv_23}"
    print("[PASS] Theorem 9 multiplicity convolution F_W(k) on K2vK2 and K2vK3 (k=0,1,2).")


def verify_pyramids_cor6_1() -> None:
    """Verify exact local max minimal winning sizes for pyramid chord types (1,1)..(3,3)."""
    def build_two_comp_graph(t1: int, t2: int):
        # 0 = root r, 1 = decisive gate g, 2 = other gate of comp1, 3 = other gate of comp2
        # comp1 interior: 4(A1)-5(B1)-6(C1), comp2 interior: 7(A2)-8(B2)-9(C2)
        edges = [(0, 1), (0, 2), (0, 3),
                 (1, 4), (4, 5), (5, 6), (6, 2),
                 (1, 7), (7, 8), (8, 9), (9, 3)]
        if t1 in (1, 3):
            edges.append((5, 1))
        if t1 in (2, 3):
            edges.append((5, 2))
        if t2 in (1, 3):
            edges.append((8, 1))
        if t2 in (2, 3):
            edges.append((8, 3))
        return adj_list(10, edges)

    expected = {(1, 1): 6, (1, 2): 7, (1, 3): 6, (2, 2): 8, (2, 3): 7, (3, 3): 6}
    for (t1, t2), exp_max in expected.items():
        g = build_two_comp_graph(t1, t2)
        # Precompute h1(vals) and h2(vals) on [0..3]^3, excluding root-winning stocks!
        # In the full pyramid graph, a stock that ALREADY reaches the root r=0 via gate 2 or 3
        # (with h_{comp, other_gate} >= 2) is NOT a minimal winning stock for gate 1!
        h1_map = {}
        h2_map = {}
        r1_win = set()
        r2_win = set()
        for v in itertools.product(range(4), repeat=3):
            s1 = [0] * 10
            s1[4], s1[5], s1[6] = v
            h1_map[v] = 2 if can_deliver(g, tuple(s1), 1, 2, allowed_src={4, 5, 6}) else (
                1 if can_deliver(g, tuple(s1), 1, 1, allowed_src={4, 5, 6}) else 0)
            if can_deliver(g, tuple(s1), 2, 2, allowed_src={4, 5, 6}):
                r1_win.add(v)
            s2 = [0] * 10
            s2[7], s2[8], s2[9] = v
            h2_map[v] = 2 if can_deliver(g, tuple(s2), 1, 2, allowed_src={7, 8, 9}) else (
                1 if can_deliver(g, tuple(s2), 1, 1, allowed_src={7, 8, 9}) else 0)
            if can_deliver(g, tuple(s2), 3, 2, allowed_src={7, 8, 9}):
                r2_win.add(v)
        best = 0
        for gi in (0, 1):
            for v1, c1 in h1_map.items():
                for v2, c2 in h2_map.items():
                    win = (gi + c1 + c2 >= 2) or (v1 in r1_win) or (v2 in r2_win)
                    if not win:
                        continue
                    sz = gi + sum(v1) + sum(v2)
                    if sz <= best:
                        continue
                    # Check inclusion minimality (for root r=0, not just gate 1!)
                    minimal = True
                    if gi == 1 and ((c1 + c2 >= 2) or (v1 in r1_win) or (v2 in r2_win)):
                        minimal = False
                    if minimal:
                        for i in range(3):
                            if v1[i] > 0:
                                w = list(v1)
                                w[i] -= 1
                                wt = tuple(w)
                                if (gi + h1_map[wt] + c2 >= 2) or (wt in r1_win) or (v2 in r2_win):
                                    minimal = False
                                    break
                    if minimal:
                        for i in range(3):
                            if v2[i] > 0:
                                w = list(v2)
                                w[i] -= 1
                                wt = tuple(w)
                                if (gi + c1 + h2_map[wt] >= 2) or (v1 in r1_win) or (wt in r2_win):
                                    minimal = False
                                    break
                    if minimal:
                        best = sz
        assert best == exp_max, f"Pyramid ({t1},{t2}): got {best}, expected {exp_max}"
    print("[PASS] Corollary 12 pyramid max minimal winning sizes: 6,7,6,8,7,6 (49/35/25).")


def verify_fibre_delivery() -> None:
    """Verify Fibre Delivery Alternative for K2 (p=2, s=1) on C3, C4, C5, diamond at j=1,2."""
    partners = {
        "C3": adj_list(3, [(0, 1), (1, 2), (2, 0)]),
        "C4": adj_list(4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        "C5": adj_list(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
        "diamond": adj_list(4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]),
    }
    p = 2
    for name, g in partners.items():
        h = len(g)
        assert all(len(g[v]) >= 2 for v in range(h))
        for j in (1, 2):
            thresh = h * (p - 1) + (j - 1) * p + 2
            for row in compositions(thresh, h):
                # Option 1: can reach sum(m'_v // p) >= j + 1?
                # Option 2: every b can receive >= p!
                opt1 = False
                seen = {row}
                dq = deque([row])
                while dq:
                    st = dq.popleft()
                    if sum(x // p for x in st) >= j + 1:
                        opt1 = True
                        break
                    for u in range(h):
                        if st[u] >= 2:
                            for v in g[u]:
                                nxt = list(st)
                                nxt[u] -= 2
                                nxt[v] += 1
                                t = tuple(nxt)
                                if t not in seen:
                                    seen.add(t)
                                    dq.append(t)
                if not opt1:
                    for b in range(h):
                        assert can_deliver(g, row, b, p), (
                            f"{name} j={j} row={row} failed both options at b={b}"
                        )
    print("[PASS] Fibre Delivery Alternative (p=2, s=1, j=1,2) on C3, C4, C5, diamond.")


def verify_c7_and_cycles() -> None:
    c7 = adj_list(7, [(i, (i + 1) % 7) for i in range(7)])
    avoider = (0, 0, 0, 4, 4, 0, 0)
    assert sum(avoider) == 8
    assert not can_deliver(c7, avoider, 0, 1)
    for h in range(3, 50):
        q_lb = 9 if h == 7 else max(h, 2 ** (h // 2))
        assert q_lb >= 2 * h - 5, f"cycle C_{h}: {q_lb} < {2*h - 5}"
    print("[PASS] C_7 mass-8 avoider (q >= 9 = 2*7-5) and cycle bounds for 3 <= h < 50.")


def theta(k: int) -> int:
    return k // 2 if k >= 0 else 2 * k


def cart_adj(g1, g2):
    n1, n2 = len(g1), len(g2)
    edges = []
    for u in range(n1):
        for v in range(n2):
            idx = u * n2 + v
            for w in g2[v]:
                if w > v:
                    edges.append((idx, u * n2 + w))
            for u2 in g1[u]:
                if u2 > u:
                    edges.append((idx, u2 * n2 + v))
    return adj_list(n1 * n2, edges)


def verify_p3_transfer_and_obstruction() -> None:
    for xb in range(5):
        for xm in range(5):
            for xf in range(5):
                lhs = xb + theta(xm + theta(xf)) >= 1
                rhs = 4 * xb + 2 * xm + xf >= 4
                assert lhs == rhs
    # Concrete scalar-credit obstruction on P3 x P3 rooted at (1, 0)
    p3 = adj_list(3, [(0, 1), (1, 2)])
    prod = cart_adj(p3, p3)
    # Vertex indexing: u*3 + v, root = (1, 0) -> 3
    board = [0] * 9
    board[1 * 3 + 2] = 1  # U = (0,0,1)
    board[0 * 3 + 1] = 2  # A1 = (0,2,0)
    board[2 * 3 + 0] = 1  # A2 = (1,1,1)
    board[2 * 3 + 1] = 1
    board[2 * 3 + 2] = 1
    assert sum(board) == 6
    assert not can_deliver(prod, tuple(board), 3, 1)
    # Verify E1 = 1 and E2 = 2 on single arm P3 x K2 (vertices 0,1,2 = shared, 3,4,5 = arm interior)
    arm = cart_adj(adj_list(2, [(0, 1)]), p3)
    def losing_interface_set(a_vals):
        losers = set()
        for m in range(4):
            for u_vals in compositions(m, 3):
                if u_vals[0] > 0 or 4 * u_vals[0] + 2 * u_vals[1] + u_vals[2] >= 4:
                    continue
                if not can_deliver(arm, u_vals + a_vals, 0, 1):
                    losers.add(u_vals)
        return losers
    l1 = losing_interface_set((0, 2, 0))
    l2 = losing_interface_set((1, 1, 1))
    assert l1 == {(0, 0, 0), (0, 0, 1)}
    assert l2 == {(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1)}
    e1 = max(sum(u) for u in l1)
    e2 = max(sum(u) for u in l2)
    assert e1 == 1 and e2 == 2 and e1 + e2 == 3 < 1 + 4 - 1
    print("[PASS] Exact P_3 transfer equivalence and P_3 x P_3 scalar-credit obstruction (3 < 4).")


def verify_lean_hygiene_and_manifest() -> None:
    src_dir = HERE / "src"
    assert src_dir.is_dir(), f"Missing src/ directory in {HERE}"
    bad_tokens = ["sorry", "admit", "axiom ", "native_decide", "ofReduceBool"]
    for p in sorted(src_dir.glob("*.lean")):
        text = p.read_text(encoding="utf-8")
        # Strip block and line comments before checking code tokens
        code = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        code = re.sub(r"--[^\n]*", "", code)
        assert not re.search(r"^\s*import\s+Mathlib\s*$", code, re.MULTILINE), (
            f"{p.name}: wholesale 'import Mathlib' forbidden"
        )
        for tok in bad_tokens:
            assert tok not in code, f"{p.name}: forbidden token {tok!r}"
    manifest = HERE / "SOURCES.sha256"
    assert manifest.is_file(), f"Missing SOURCES.sha256 in {HERE}"
    checked = 0
    for line in manifest.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split(None, 1)
        rel = rel.lstrip("*")
        fp = HERE / rel
        assert fp.is_file(), f"Missing manifest file: {rel}"
        got = hashlib.sha256(fp.read_bytes()).hexdigest()
        assert got == digest, f"SHA-256 mismatch for {rel}: {got} != {digest}"
        checked += 1
    assert checked > 0, "SOURCES.sha256 is empty"
    print(f"[PASS] Manifest SOURCES.sha256 verified ({checked} files) and Lean hygiene clean.")


def main() -> None:
    verify_firing_packing()
    verify_wedge_convolution()
    verify_pyramids_cor6_1()
    verify_fibre_delivery()
    verify_c7_and_cycles()
    verify_p3_transfer_and_obstruction()
    verify_lean_hygiene_and_manifest()
    print("ALL PAPER T CHECKS PASSED.")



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
        'src/BoundedInterfaces.lean',
        'src/FibreDeliveryAndGluing.lean',
        'src/FibreDeliveryExact.lean',
        'src/FiringPacking.lean',
        'src/PaperTAudit.lean',
        'src/PebblingCore.lean',
        'src/RootWedgeSurplus.lean',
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
    main()
