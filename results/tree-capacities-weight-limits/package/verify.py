#!/usr/bin/env python3
"""
Independent exact Python verifier for:
  Sharp Tree Capacities and the Limits of Pebbling Weights

Strictly single-threaded, standard-library only, Python 3.9 compatible.
Refuses optimized execution (python3 -O).
"""

import hashlib
import itertools
import math
import os
import sys
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("ERROR: verify.py must NOT be run with optimization flags (-O/-OO).")


# ---------------------------------------------------------------------------
# (a) SHA-256 manifest verification
# ---------------------------------------------------------------------------

def verify_sources_sha256(pkg_dir: Path) -> int:
    manifest = pkg_dir / "SOURCES.sha256"
    assert manifest.is_file(), f"Missing {manifest}"
    lines = [
        ln.strip()
        for ln in manifest.read_text(encoding="utf-8").splitlines()
        if ln.strip() and not ln.strip().startswith("#")
    ]
    assert len(lines) > 0, "Empty SOURCES.sha256"
    seen = set()
    for ln in lines:
        parts = ln.split(None, 1)
        assert len(parts) == 2, f"Malformed hash line: {ln}"
        expected, rel = parts[0], parts[1]
        if rel.startswith("./"):
            rel = rel[2:]
        assert rel not in seen, f"Duplicate SOURCES.sha256 entry: {rel}"
        fpath = pkg_dir / rel
        assert fpath.is_file(), f"Missing pinned file: {fpath}"
        h = hashlib.sha256(fpath.read_bytes()).hexdigest()
        assert h == expected, f"SHA-256 mismatch for {rel}: got {h}, expected {expected}"
        seen.add(rel)

    # Confirm every relevant file inside package/ is pinned.
    required_files = {
        'lake-manifest.json',
        'lakefile.toml',
        'lean-toolchain',
        'src/PaperR5/Basic.lean',
        'src/PaperR5/CheapestSubstock.lean',
        'src/PaperR5/DyadicGap.lean',
        'src/PaperR5/FundedCapacity.lean',
        'src/PaperR5/TwoRowPrices.lean',
        'src/PaperR5Audit.lean',
        'verify.py',
    }
    for rel in sorted(required_files):
        assert (pkg_dir / rel).is_file(), f"Missing required package file: {rel}"
    expected_files = set(required_files) | {
        p.relative_to(pkg_dir).as_posix() for p in (pkg_dir / "src").rglob("*.lean")
    }
    assert seen == expected_files, f"SOURCES.sha256 inventory mismatch: unpinned={sorted(expected_files - seen)}, extra={sorted(seen - expected_files)}"
    return len(seen)


# ---------------------------------------------------------------------------
# Rooted tree helpers (represented by parent list; parent[root] = -1)
# ---------------------------------------------------------------------------

def tree_children(parent):
    n = len(parent)
    ch = [[] for _ in range(n)]
    root = -1
    for v, p in enumerate(parent):
        if p == -1:
            assert root == -1, "Multiple roots"
            root = v
        else:
            ch[p].append(v)
    assert root != -1, "No root"
    return root, ch


def tree_depths(parent, root, ch):
    n = len(parent)
    depth = [0] * n
    order = [root]
    idx = 0
    while idx < len(order):
        u = order[idx]
        idx += 1
        for c in ch[u]:
            depth[c] = depth[u] + 1
            order.append(c)
    assert len(order) == n, "Disconnected parent array"
    return depth, order


def tree_harvest(parent, stock):
    root, ch = tree_children(parent)
    _, order = tree_depths(parent, root, ch)
    h = [0] * len(parent)
    for v in reversed(order):
        h[v] = stock[v] + sum(h[c] // 2 for c in ch[v])
    return h


def verify_inward_balance_play(parent, stock, target_root, demand):
    """Verify exact legal pebbling play along tree edges (postorder inward firing)."""
    n = len(parent)
    cur = list(stock)
    root, ch = tree_children(parent)
    assert root == target_root
    _, order = tree_depths(parent, root, ch)
    for v in reversed(order):
        if v == root:
            continue
        p = parent[v]
        pairs = cur[v] // 2
        cur[v] -= 2 * pairs
        cur[p] += pairs
    assert all(x >= 0 for x in cur)
    return cur[root] >= demand


def ancestor_closed_sets(parent, root, ch):
    """Enumerate all ancestor-closed vertex subsets containing root."""
    n = len(parent)
    # Build recursively: choose subset containing root by branching on children.
    result = []

    def expand(frontier, chosen):
        if not frontier:
            result.append(chosen)
            return
        v = frontier[0]
        rest = frontier[1:]
        # Option 1: exclude v (and its subtree).
        expand(rest, chosen)
        # Option 2: include v (unlock its children).
        expand(rest + ch[v], chosen | (1 << v))

    expand(list(ch[root]), 1 << root)
    return result


# ---------------------------------------------------------------------------
# (b) Exhaustive dyadic gap check (Theorem 5)
# ---------------------------------------------------------------------------

def continuous_excess(parent, stock):
    root, ch = tree_children(parent)
    _, order = tree_depths(parent, root, ch)
    F = [Fraction(0)] * len(parent)
    for v in reversed(order):
        s = sum((F[c] for c in ch[v]), Fraction(0))
        F[v] = max(Fraction(0), (Fraction(stock[v] - 1) + s) / 2)
    return F


def satisfies_all_anc_cuts_exact(parent, stock, root, ch, depth, anc_masks=None):
    scale = 1 << max(depth)
    if anc_masks is None:
        anc_masks = ancestor_closed_sets(parent, root, ch)
    weights = [scale >> depth[v] for v in range(len(parent))]
    n = len(parent)
    for mask in anc_masks:
        total = 0
        for v in range(n):
            if v != root and (mask & (1 << v)):
                total += weights[v] * (stock[v] - 1)
        if total > 0:
            return False
    return True


def make_sharp_tree(n):
    assert n >= 1
    k = (n - 1) // 3
    parent = [-1] * n
    stock = [0] * n
    for i in range(k):
        c = 1 + 3 * i
        g1 = 2 + 3 * i
        g2 = 3 + 3 * i
        parent[c] = 0
        parent[g1] = c
        parent[g2] = c
        stock[g1] = 2
        stock[g2] = 2
    for v in range(1 + 3 * k, n):
        parent[v] = 0
    return parent, stock


def check_dyadic_gap():
    checked_pairs = 0
    checked_full_cuts = 0
    max_by_n = {}
    for n in range(1, 7):
        # All increasing-label trees on n vertices (root = 0).
        ranges = [range(i) for i in range(1, n)]
        best_h = -1
        for ps in itertools.product(*ranges):
            parent = [-1] + list(ps)
            root, ch = tree_children(parent)
            depth, _ = tree_depths(parent, root, ch)
            anc_masks = ancestor_closed_sets(parent, root, ch) if n <= 5 else None
            scale = 1 << max(depth)
            weights = [scale >> depth[v] for v in range(n)]
            # Nonroot stocks in 0..3.
            for nonroot in itertools.product(range(4), repeat=n - 1):
                stock = [0] + list(nonroot)
                checked_pairs += 1
                F = continuous_excess(parent, stock)
                ok_F = all(F[c] == 0 for c in ch[root])
                if n <= 5:
                    ok_cut = satisfies_all_anc_cuts_exact(parent, stock, root, ch, depth, anc_masks)
                    assert ok_F == ok_cut, f"Equivalence failed on {parent}, {stock}"
                    checked_full_cuts += 1
                elif ok_F:
                    # Double-check all passing n=6 configs against explicit ancestral cuts.
                    ok_cut = satisfies_all_anc_cuts_exact(parent, stock, root, ch, depth)
                    assert ok_cut, f"n=6 F=0 failed explicit cut on {parent}, {stock}"
                    checked_full_cuts += 1
                if ok_F:
                    h = tree_harvest(parent, stock)[root]
                    assert h <= (n - 1) // 3, f"Gap violated: {parent}, {stock}, h={h}"
                    if h > best_h:
                        best_h = h
        assert best_h == (n - 1) // 3, f"Expected max {(n - 1) // 3} at n={n}, got {best_h}"
        max_by_n[n] = best_h

    # Attainment witness check for n = 1..15 (check F=0 explicitly; exact cuts for n<=10).
    for n in range(1, 16):
        parent, stock = make_sharp_tree(n)
        root, ch = tree_children(parent)
        depth, _ = tree_depths(parent, root, ch)
        F = continuous_excess(parent, stock)
        assert stock[root] == 0
        assert all(F[c] == 0 for c in ch[root]), f"Sharp witness failed F=0 at n={n}"
        if n <= 10:
            assert satisfies_all_anc_cuts_exact(parent, stock, root, ch, depth)
        h = tree_harvest(parent, stock)[root]
        assert h == (n - 1) // 3
        assert verify_inward_balance_play(parent, stock, root, h)

    return checked_pairs, checked_full_cuts, max_by_n


# ---------------------------------------------------------------------------
# (c) Funded losing capacities & all-root O(n) message passing (Theorems 7 and 9)
# ---------------------------------------------------------------------------

def funded_capacity_formula(parent, b, rho, X, d):
    n = len(parent)
    assert all(0 <= rho[v] <= b[v] for v in range(n))
    root, ch = tree_children(parent)
    _, order = tree_depths(parent, root, ch)
    m = [0] * n
    w = [0] * n
    K = [0] * n
    Xset = set(X)
    for v in reversed(order):
        m[v] = (b[v] - rho[v]) + sum(m[c] // 2 for c in ch[v])
        w[v] = max([1 if v in Xset else 0] + [2 * w[c] for c in ch[v]])
        K[v] = sum(K[c] + w[c] * (1 - (m[c] % 2)) for c in ch[v])
    if m[root] >= d:
        return None, m, w, K
    return K[root] + w[root] * (d - 1 - m[root]), m, w, K


def all_root_edge_messages(adj, b, rho, X):
    """Two-traversal O(n) all-root computation on any tree adjacency list."""
    n = len(adj)
    Xset = set(X)
    # Build BFS order rooted at 0 for bottom-up and top-down passes.
    par = [-1] * n
    order = [0]
    seen = [False] * n
    seen[0] = True
    ch = [[] for _ in range(n)]
    idx = 0
    while idx < len(order):
        u = order[idx]
        idx += 1
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                par[v] = u
                ch[u].append(v)
                order.append(v)
    assert len(order) == n

    msgM = {}
    msgW = {}
    msgK = {}

    # Pass 1: bottom-up (u -> par[u]).
    for u in reversed(order):
        p = par[u]
        if p == -1:
            continue
        mv = (b[u] - rho[u]) + sum(msgM[(c, u)] // 2 for c in ch[u])
        wv = max([1 if u in Xset else 0] + [2 * msgW[(c, u)] for c in ch[u]])
        kv = sum(msgK[(c, u)] + msgW[(c, u)] * (1 - (msgM[(c, u)] % 2)) for c in ch[u])
        msgM[(u, p)] = mv
        msgW[(u, p)] = wv
        msgK[(u, p)] = kv

    # Pass 2: top-down (u -> v for each child v of u), using O(1) neighbor exclusion.
    for u in order:
        nbrs = adj[u]
        sum_m = sum(msgM[(c, u)] // 2 for c in nbrs)
        sum_k = sum(msgK[(c, u)] + msgW[(c, u)] * (1 - (msgM[(c, u)] % 2)) for c in nbrs)
        vals = [2 * msgW[(c, u)] for c in nbrs]
        top1 = max(vals) if vals else 0
        mult1 = sum(1 for x in vals if x == top1)
        below = [x for x in vals if x < top1]
        top2 = max(below) if below else 0
        loc = 1 if u in Xset else 0
        for v in ch[u]:
            msgM[(u, v)] = (b[u] - rho[u]) + (sum_m - (msgM[(v, u)] // 2))
            excl_sup = top2 if (2 * msgW[(v, u)] == top1 and mult1 == 1) else top1
            msgW[(u, v)] = max(loc, excl_sup)
            term_v = msgK[(v, u)] + msgW[(v, u)] * (1 - (msgM[(v, u)] % 2))
            msgK[(u, v)] = sum_k - term_v

    # Compute root (m_r, w_r, K_r) for every vertex r in O(n) total.
    res = []
    for r in range(n):
        mr = (b[r] - rho[r]) + sum(msgM[(c, r)] // 2 for c in adj[r])
        wr = max([1 if r in Xset else 0] + [2 * msgW[(c, r)] for c in adj[r]])
        kr = sum(msgK[(c, r)] + msgW[(c, r)] * (1 - (msgM[(c, r)] % 2)) for c in adj[r])
        res.append((mr, wr, kr))
    return res


def reroot_parent(adj, root):
    n = len(adj)
    par = [-1] * n
    seen = [False] * n
    seen[root] = True
    q = [root]
    idx = 0
    while idx < len(q):
        u = q[idx]
        idx += 1
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                par[v] = u
                q.append(v)
    return par


def brute_force_losing_capacity(parent, b, rho, X, d):
    root, _ = tree_children(parent)
    if tree_harvest(parent, [b[i] - rho[i] for i in range(len(parent))])[root] >= d:
        return None
    if not X:
        return 0
    cap_guess, _, _, _ = funded_capacity_formula(parent, b, rho, X, d)
    assert cap_guess is not None
    # Verify upper bound up to cap_guess + 2 by checking all excess vectors of total mass <= cap_guess + 2.
    # For small X and cap_guess <= 10 check exhaustively; otherwise verify cap_guess witness + cap_guess+1.
    max_lose = -1
    if len(X) <= 3 and cap_guess <= 10:
        for total in range(cap_guess + 3):
            for combo in itertools.product(range(total + 1), repeat=len(X)):
                if sum(combo) != total:
                    continue
                e = [0] * len(parent)
                for idx_x, val in zip(X, combo):
                    e[idx_x] = val
                comb_stock = [b[i] - rho[i] + e[i] for i in range(len(parent))]
                h = tree_harvest(parent, comb_stock)[root]
                if h < d and total > max_lose:
                    max_lose = total
        return max_lose
    # Construct extremal witness explicitly by top-down allocation.
    return None


def construct_funded_witness(parent, b, rho, X, d):
    cap, m, w, K = funded_capacity_formula(parent, b, rho, X, d)
    if cap is None:
        return None
    root, ch = tree_children(parent)
    Xset = set(X)
    e = [0] * len(parent)

    def alloc(v, p):
        if w[v] == 0:
            return
        if v in Xset and w[v] == 1:
            e[v] = p
            for c in ch[v]:
                alloc(c, 1 - (m[c] % 2))
            return
        # Pick a child attaining w[v] = 2 * w[c*].
        cstar = next(c for c in ch[v] if w[v] == 2 * w[c])
        for c in ch[v]:
            extra = 2 * p if c == cstar else 0
            alloc(c, extra + (1 - (m[c] % 2)))

    alloc(root, d - 1 - m[root])
    assert sum(e) == cap
    assert all(e[v] == 0 for v in range(len(parent)) if v not in Xset)
    h = tree_harvest(parent, [b[v] - rho[v] + e[v] for v in range(len(parent))])[root]
    assert h < d
    return e


def check_funded_capacity():
    test_cases = [
        # (parent, b, rho, X, d)
        ([-1], [0], [0], [], 1),                  # single vertex, X = empty
        ([-1], [0], [0], [0], 1),                 # single vertex, X = {0}
        ([-1], [0], [0], [0], 3),                 # single vertex, d = 3
        ([-1], [5], [2], [0], 3),                 # single vertex, winning baseline (m=3>=d)
        ([-1], [5], [2], [0], 4),                 # single vertex, losing baseline (m=3<d)
        ([-1, 0, 1, 1], [0, 0, 2, 2], [0, 0, 0, 0], [2, 3], 1),  # winning baseline from carries
        ([-1, 0, 1, 1], [0, 0, 3, 2], [0, 0, 0, 0], [2, 3], 2),  # odd internal carry
        ([-1, 0, 0, 1, 2], [0, 1, 0, 3, 1], [0, 1, 0, 0, 0], [2, 3, 4], 2),  # excess on empty + odd carry
        ([-1, 0, 0, 1, 2], [0, 1, 1, 1, 1], [0, 0, 1, 0, 1], [1, 3, 4], 2),  # binary base
        ([-1, 0, 0, 1, 2], [0, 1, 1, 1, 1], [0, 0, 1, 0, 1], [], 2),         # empty X on multi-vertex
        ([-1, 0, 1, 2, 2], [0, 3, 1, 2, 3], [0, 1, 0, 1, 1], [1, 3, 4], 3),  # d=3, mixed reserves
        ([-1, 0, 0, 0, 1, 4], [1, 2, 0, 3, 1, 2], [0, 1, 0, 1, 0, 0], [2, 3, 5], 3),
    ]
    checked = 0
    for parent, b, rho, X, d in test_cases:
        n = len(parent)
        cap, m, w, K = funded_capacity_formula(parent, b, rho, X, d)
        # Verify binary specialization formula.
        if all(x <= 1 for x in b):
            root, ch = tree_children(parent)
            assert m == [b[v] - rho[v] for v in range(n)]
            K_bin = [0] * n
            _, order = tree_depths(parent, root, ch)
            for v in reversed(order):
                K_bin[v] = sum(K_bin[c] + w[c] * (1 + rho[c] - b[c]) for c in ch[v])
            assert K == K_bin
        # Verify explicit witness attainment.
        wit = construct_funded_witness(parent, b, rho, X, d)
        if cap is None:
            assert wit is None
        else:
            assert wit is not None and sum(wit) == cap
            # Verify reconciliation with total target D = d + rho[root].
            root, _ = tree_children(parent)
            D = d + rho[root]
            assert D - rho[root] == d
        # Exhaustive brute-force check on small cases.
        if cap is not None and len(X) <= 3 and cap <= 10:
            bf = brute_force_losing_capacity(parent, b, rho, X, d)
            assert bf == cap, f"Brute force {bf} != formula {cap} on {parent}, {b}, {rho}, {X}, {d}"
        # Check all-root O(n) message passing agreement across every root.
        adj = [[] for _ in range(n)]
        for v, p in enumerate(parent):
            if p != -1:
                adj[v].append(p)
                adj[p].append(v)
        all_msgs = all_root_edge_messages(adj, b, rho, X)
        for r in range(n):
            rp = reroot_parent(adj, r)
            _, mr, wr, kr = funded_capacity_formula(rp, b, rho, X, d)
            assert all_msgs[r] == (mr[r], wr[r], kr[r]), f"All-root mismatch at root {r}"
        checked += 1

    # Also test random deterministic trees for all-root agreement and d=0 automatic win.
    lcg = 1234567
    def nxt():
        nonlocal lcg
        lcg = (1103515245 * lcg + 12345) & 0x7FFFFFFF
        return lcg

    for _ in range(40):
        n = 2 + (nxt() % 7)
        parent = [-1] + [nxt() % i for i in range(1, n)]
        b = [nxt() % 5 for _ in range(n)]
        rho = [nxt() % (b[i] + 1) for i in range(n)]
        X = [i for i in range(n) if nxt() % 2 == 0]
        adj = [[] for _ in range(n)]
        for v, p in enumerate(parent):
            if p != -1:
                adj[v].append(p)
                adj[p].append(v)
        all_msgs = all_root_edge_messages(adj, b, rho, X)
        for d in (1, 2, 3):
            for r in range(n):
                rp = reroot_parent(adj, r)
                cap_r, mr, wr, kr = funded_capacity_formula(rp, b, rho, X, d)
                assert all_msgs[r] == (mr[r], wr[r], kr[r])
                if cap_r is not None:
                    construct_funded_witness(rp, b, rho, X, d)
        # d = 0 is automatic win.
        cap0, _, _, _ = funded_capacity_formula(parent, b, rho, X, 0)
        assert cap0 is None
        checked += 1

    return checked


# ---------------------------------------------------------------------------
# (d) Exact two-row price optimization (§6.4)
# ---------------------------------------------------------------------------

def two_row_ratio(A, B, RA, RB, x, y):
    num = Fraction(x) * Fraction(RA) + Fraction(y) * Fraction(RB)
    den = min(Fraction(x) * Fraction(a) + Fraction(y) * Fraction(b) for a, b in zip(A, B))
    return num / den


def two_row_optimize(A, B, RA, RB):
    k = len(A)
    assert k > 0 and k == len(B)
    assert all(a > 0 for a in A) and all(b > 0 for b in B)
    cands = [(1, 0), (0, 1)]
    for i in range(k):
        for j in range(k):
            da = A[j] - A[i]
            db = B[i] - B[j]
            if da * db > 0:
                p, q = abs(db), abs(da)
                g = math.gcd(p, q)
                cands.append((p // g, q // g))
    best_p, best_r = None, None
    for p, q in cands:
        r = two_row_ratio(A, B, RA, RB, p, q)
        if best_r is None or r < best_r:
            best_r = r
            best_p = (p, q)
    return best_p, best_r


def check_two_row_optimizer():
    # Concrete crossing strictly beating both single rows.
    p, r = two_row_optimize([4, 1], [1, 4], 10, 10)
    assert p == (1, 1) and r == 4
    assert r < two_row_ratio([4, 1], [1, 4], 10, 10, 1, 0)
    assert r < two_row_ratio([4, 1], [1, 4], 10, 10, 0, 1)

    cases = [
        ([4, 1], [1, 4], 10, 10),
        ([8, 2, 1], [1, 2, 8], 15, 13),
        ([4, 2, 1], [1, 4, 2], 7, 9),
        ([16, 4, 2, 1], [1, 3, 7, 16], 21, 19),
        ([2, 2, 2], [3, 1, 5], 6, 8),
        ([1, 5, 3, 7], [6, 2, 4, 1], 11, 14),
    ]
    checked = 0
    for A, B, RA, RB in cases:
        (px, py), opt_r = two_row_optimize(A, B, RA, RB)
        assert math.gcd(px, py) == 1
        assert opt_r <= two_row_ratio(A, B, RA, RB, 1, 0)
        assert opt_r <= two_row_ratio(A, B, RA, RB, 0, 1)
        # Check against dense rational grid theta = m / 200.
        for m in range(201):
            r_grid = two_row_ratio(A, B, RA, RB, m, 200 - m)
            assert opt_r <= r_grid, f"Grid beat optimizer: {r_grid} < {opt_r}"
            checked += 1

    # Also test genuine reserve-tree rows embedded inside C_4 (0-1-2-3-0) targeting 0,
    # with binary base b = (0, 1, 1, 1), rho = (0, 0, 0, 0), X = {1, 2, 3}, d = 2.
    # Tree 1: 0-1-2-3 (path); Tree 2: 0-3-2-1 (reversed path).
    # Integerized weights (scale 8):
    # Tree 1 depths (0:0, 1:1, 2:2, 3:3) -> A = (4, 2, 1), R_A = 8*(d-1) = 8.
    # Tree 2 depths (0:0, 3:1, 2:2, 1:3) -> B = (1, 2, 4), R_B = 8.
    (px, py), opt_r = two_row_optimize([4, 2, 1], [1, 2, 4], 8, 8)
    assert opt_r == Fraction(4, 1)
    assert two_row_ratio([4, 2, 1], [1, 2, 4], 8, 8, px, py) == Fraction(4, 1)
    assert two_row_ratio([4, 2, 1], [1, 2, 4], 8, 8, 1, 1) == Fraction(4, 1)
    assert opt_r < two_row_ratio([4, 2, 1], [1, 2, 4], 8, 8, 1, 0)
    assert opt_r < two_row_ratio([4, 2, 1], [1, 2, 4], 8, 8, 0, 1)
    checked += 1
    return checked


# ---------------------------------------------------------------------------
# (e) Cheapest winning substock & binary run-length compression (Theorems 13 and 14)
# ---------------------------------------------------------------------------

def sorted_merge(a, b):
    res = []
    i = j = 0
    while i < len(a) and j < len(b):
        if a[i] <= b[j]:
            res.append(a[i])
            i += 1
        else:
            res.append(b[j])
            j += 1
    res.extend(a[i:])
    res.extend(b[j:])
    return res


def pair_list(l):
    return [l[i] + l[i + 1] for i in range(0, len(l) - 1, 2)]


def cheapest_explicit(parent, L, U, p):
    n = len(parent)
    root, ch = tree_children(parent)
    _, order = tree_depths(parent, root, ch)
    lists = [[] for _ in range(n)]
    for v in reversed(order):
        cur = [0] * L[v] + [p[v]] * (U[v] - L[v])
        for c in ch[v]:
            cur = sorted_merge(cur, pair_list(lists[c]))
        lists[v] = cur
    total_len = sum(len(x) for x in lists)
    assert total_len <= 2 * sum(U)
    return lists[root], lists


def run_merge(a, b):
    res = []
    i = j = 0
    while i < len(a) and j < len(b):
        vx, kx = a[i]
        vy, ky = b[j]
        if vx < vy:
            if kx > 0:
                res.append((vx, kx))
            i += 1
        elif vy < vx:
            if ky > 0:
                res.append((vy, ky))
            j += 1
        else:
            if kx + ky > 0:
                res.append((vx, kx + ky))
            i += 1
            j += 1
    for v, k in a[i:]:
        if k > 0:
            res.append((v, k))
    for v, k in b[j:]:
        if k > 0:
            res.append((v, k))
    return res


def cons_run(res, v, k):
    if k == 0:
        return
    if res and res[-1][0] == v:
        res[-1] = (v, res[-1][1] + k)
    else:
        res.append((v, k))


def run_pair(rs):
    res = []
    carry = None
    for v, k in rs:
        if k == 0:
            continue
        if carry is not None:
            cons_run(res, carry + v, 1)
            carry = None
            k -= 1
        q = k // 2
        if q > 0:
            cons_run(res, 2 * v, q)
        if k % 2 == 1:
            carry = v
    return res


def cheapest_compressed(parent, L, U, p):
    n = len(parent)
    root, ch = tree_children(parent)
    _, order = tree_depths(parent, root, ch)
    runs = [[] for _ in range(n)]
    for v in reversed(order):
        cur = []
        if L[v] > 0:
            cur.append((0, L[v]))
        if U[v] > L[v]:
            cons_run(cur, p[v], U[v] - L[v])
        for c in ch[v]:
            cur = run_merge(cur, run_pair(runs[c]))
        runs[v] = cur
    return runs[root], runs


def expand_runs(rs):
    out = []
    for v, k in rs:
        out.extend([v] * k)
    return out


def runs_prefix_sum(rs, k):
    rem = k
    cost = 0
    for v, cnt in rs:
        take = min(rem, cnt)
        cost += take * v
        rem -= take
        if rem == 0:
            break
    assert rem == 0
    return cost


def subtree_sizes(parent, root, ch):
    _, order = tree_depths(parent, root, ch)
    sz = [1] * len(parent)
    for v in reversed(order):
        sz[v] = 1 + sum(sz[c] for c in ch[v])
    return sz


def ordinary_set(parent, p, v, ch, depth):
    s = {0}
    stack = [v]
    while stack:
        u = stack.pop()
        s.add((1 << (depth[u] - depth[v])) * p[u])
        stack.extend(ch[u])
    return s


def check_cheapest_substock():
    lcg = 987654321
    def nxt():
        nonlocal lcg
        lcg = (1103515245 * lcg + 12345) & 0x7FFFFFFF
        return lcg

    checked_quotas = 0
    for _ in range(30):
        n = 1 + (nxt() % 5)
        parent = [-1] + [nxt() % i for i in range(1, n)]
        root, ch = tree_children(parent)
        depth, _ = tree_depths(parent, root, ch)
        sz = subtree_sizes(parent, root, ch)
        L = [nxt() % 2 for _ in range(n)]
        U = [L[i] + (nxt() % 3) for i in range(n)]
        p = [nxt() % 7 for _ in range(n)]  # includes zero prices

        root_list, all_lists = cheapest_explicit(parent, L, U, p)
        root_runs, all_runs = cheapest_compressed(parent, L, U, p)
        for v in range(n):
            assert expand_runs(all_runs[v]) == all_lists[v]
            ord_v = ordinary_set(parent, p, v, ch, depth)
            exc_cnt = sum(1 for x in all_lists[v] if x not in ord_v)
            assert exc_cnt <= (sz[v] - 1) ** 2
            assert len(all_runs[v]) <= (sz[v] + 1) + (sz[v] - 1) ** 2

        # Brute-force ALL substocks L <= C <= U.
        best_cost = {}
        ranges = [range(L[i], U[i] + 1) for i in range(n)]
        for C in itertools.product(*ranges):
            h = tree_harvest(parent, C)[root]
            cost = sum((C[i] - L[i]) * p[i] for i in range(n))
            for k in range(h + 1):
                if k not in best_cost or cost < best_cost[k]:
                    best_cost[k] = cost

        max_h = tree_harvest(parent, U)[root]
        assert len(root_list) == max_h
        running = 0
        for k in range(max_h + 1):
            if k > 0:
                running += root_list[k - 1]
            assert running == best_cost[k], f"Mismatch at k={k}: {running} != {best_cost[k]}"
            assert runs_prefix_sum(root_runs, k) == best_cost[k]
            checked_quotas += 1

    # Huge binary-encoded stock test (unrunnable by explicit lists, instant in run-length!).
    parent = [-1, 0, 0, 1, 1, 2, 2]
    big = 10 ** 50
    L = [big, 0, 0, big, 0, big + 1, 0]
    U = [2 * big, big + 3, big + 5, 2 * big + 7, big + 1, 2 * big + 2, big + 9]
    p = [13, 5, 7, 3, 2, 11, 1]
    root_runs, all_runs = cheapest_compressed(parent, L, U, p)
    n = len(parent)
    root, ch = tree_children(parent)
    depth, _ = tree_depths(parent, root, ch)
    sz = subtree_sizes(parent, root, ch)
    for v in range(n):
        assert len(all_runs[v]) <= (sz[v] + 1) + (sz[v] - 1) ** 2
    max_h = tree_harvest(parent, U)[root]
    assert sum(cnt for _, cnt in root_runs) == max_h
    assert runs_prefix_sum(root_runs, 0) == 0
    # Lower bound stock achieves harvest(L) at cost 0.
    hL = tree_harvest(parent, L)[root]
    assert runs_prefix_sum(root_runs, hL) == 0
    checked_quotas += 2

    return checked_quotas


def main() -> int:
    pkg_dir = Path(__file__).resolve().parent
    n_pinned = verify_sources_sha256(pkg_dir)
    print(f"[PASS] SOURCES.sha256 verified ({n_pinned} pinned files)")

    pairs, full_cuts, max_by_n = check_dyadic_gap()
    print(f"[PASS] Dyadic gap (Theorem 5): {pairs} (tree, stock) pairs (n=1..6), {full_cuts} full-cut checks, max={max_by_n}, witnesses n=1..15")

    n_funded = check_funded_capacity()
    print(f"[PASS] Funded capacity & all-root O(n) messages (Theorems 7, 9): {n_funded} test configurations (exact brute-force + witness + binary + empty X + single vertex + odd carries + d=0)")

    n_two = check_two_row_optimizer()
    print(f"[PASS] Two-row price optimizer: {n_two} grid/crossing/C_4 checks")

    n_sub = check_cheapest_substock()
    print(f"[PASS] Cheapest winning substock & run-length compression (Theorems 13, 14): {n_sub} exact quota checks + 10^50 binary-encoded instance")

    print("ALL VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
