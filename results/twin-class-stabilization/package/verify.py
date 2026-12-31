#!/usr/bin/env python3
"""
Standalone read-only verifier for Paper R3:
"Twin-Class Stabilization and Finite Verification Principles for Product Pebbling"

Verifies:
1. True-twin deletion & edge redundancy on small graphs (orders 3-5):
   - K_3 sharpness: pi(K_3) = 3 < 4 = pi(K_3 - e)
   - True-twin edge redundancy on K_4, K_4 - e, and pendant triangle (K_3 + leaf)
   - Domination checks at selected enlargements (no standalone test of both one-addition bounds)
2. Exact row-capacity formula b_{v,r}(C) on K_2 x K_2 -> (K_2 + twin) x K_2
3. Twin-class shift identity on K_2 (clique/independent) x K_2 for (n,1)/(1,n), n=1..3 (no P_3 sweep)
4. Eventual diameter-2 threshold arithmetic & order-48 parity-exception family:
   - Exact dominating-edge bound 30N + 4Q - 33 <= NQ for N >= 48, Q >= 32 (tight check 96 >= 95)
   - Dominating-edge preservation under selected twin enlargements of C_4 and C_3 x K_2
   - Odd-cycle fixed-order threshold n(p - 1) + d(P_H - 1) + 1 <= p * P_H for ell = 1..5, P_H >= 4n - 3
5. Minimum-parent-set depth-2 tree formula p(T, a) = |V(T)| + c_min on sorted-parent depth-2 trees
   of 1-3 gates and 1-3 leaves (verified by recursive DFS)
6. Tree-product weak-map obstruction onto (D x D, (a, a)):
   - Confirms |V(D)| = 7, deg_D(a) = 4, |N_{D x D}(a, a)| = 8 > 6, and dist(a, v) = 3
7. Donor-fibre lower bound on Q_m x Q_m:
   - Exact integer checks at m = 24 (42 donor lines) and m = 64 (195,755 donor lines)
8. Package manifest pin verification (SOURCES.sha256)
"""

if not __debug__:
    raise SystemExit("ERROR: verify.py must not be run with -O (assertions required).")

import hashlib
import itertools
import math
from collections import deque
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def adj_from_edges(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].add(v)
        adj[v].add(u)
    return adj


def box_prod(n1, adj1, n2, adj2):
    n = n1 * n2
    adj = [set() for _ in range(n)]
    for u in range(n1):
        for v in range(n2):
            p = u * n2 + v
            for u2 in adj1[u]:
                adj[p].add(u2 * n2 + v)
            for v2 in adj2[v]:
                adj[p].add(u * n2 + v2)
    return n, adj


def template_graph(t, f_edges, is_clique, mults):
    offsets = []
    cur = 0
    for m in mults:
        assert m >= 1
        offsets.append(range(cur, cur + m))
        cur += m
    n = cur
    adj = [set() for _ in range(n)]
    for i in range(t):
        if is_clique[i]:
            for u, v in itertools.combinations(offsets[i], 2):
                adj[u].add(v)
                adj[v].add(u)
    for i, j in f_edges:
        for u in offsets[i]:
            for v in offsets[j]:
                adj[u].add(v)
                adj[v].add(u)
    return n, adj, offsets


def bfs_dists(n, adj, src):
    dist = [-1] * n
    dist[src] = 0
    q = deque([src])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def is_connected(n, adj):
    return all(d >= 0 for d in bfs_dists(n, adj, 0))


def can_win(n, adj, target, stock, memo):
    if stock[target] >= 1:
        return True
    key = tuple(stock)
    if key in memo:
        return memo[key]
    for u in range(n):
        if stock[u] >= 2:
            stock[u] -= 2
            for v in adj[u]:
                stock[v] += 1
                if can_win(n, adj, target, stock, memo):
                    stock[v] -= 1
                    stock[u] += 2
                    memo[key] = True
                    return True
                stock[v] -= 1
            stock[u] += 2
    memo[key] = False
    return False


def has_avoider_of_mass(n, adj, target, mass, memo):
    """Exact DFS for an avoiding stock of given mass (uses distance-weight cap)."""
    dists = bfs_dists(n, adj, target)
    caps = [0 if i == target else (1 << dists[i]) - 1 for i in range(n)]
    order = [i for i in range(n) if i != target]
    stock = [0] * n

    def rec(idx, rem):
        if rem == 0:
            return not can_win(n, adj, target, stock, memo)
        if idx == len(order):
            return False
        v = order[idx]
        # Remaining capacity
        rem_cap = sum(caps[w] for w in order[idx + 1:])
        lo = max(0, rem - rem_cap)
        hi = min(rem, caps[v])
        for x in range(lo, hi + 1):
            stock[v] = x
            if rec(idx + 1, rem - x):
                return True
        stock[v] = 0
        return False

    return rec(0, mass)


def rooted_pebbling_number(n, adj, target):
    memo = {}
    m = n
    while has_avoider_of_mass(n, adj, target, m, memo):
        m += 1
    return m


def global_pebbling_number(n, adj):
    return max(rooted_pebbling_number(n, adj, r) for r in range(n))


def verify_true_twin_edge_redundancy():
    # Sharpness at n = 3: K_3 has pi = 3, K_3 - e = P_3 has pi = 4.
    k3 = adj_from_edges(3, [(0, 1), (1, 2), (0, 2)])
    p3 = adj_from_edges(3, [(0, 1), (1, 2)])
    assert global_pebbling_number(3, k3) == 3
    assert global_pebbling_number(3, p3) == 4

    # n = 4: K_4 with true twins (0, 1), delete edge (0, 1) -> diamond.
    k4 = adj_from_edges(4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
    diam = adj_from_edges(4, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
    assert is_connected(4, diam)
    for r in range(4):
        assert rooted_pebbling_number(4, k4, r) == rooted_pebbling_number(4, diam, r) == 4

    # n = 4: pendant triangle {0, 1, 2} with leaf 3 on vertex 2; true twins (0, 1).
    ptri = adj_from_edges(4, [(0, 1), (0, 2), (1, 2), (2, 3)])
    ptri_del = adj_from_edges(4, [(0, 2), (1, 2), (2, 3)])
    assert is_connected(4, ptri_del)
    for r in range(4):
        assert rooted_pebbling_number(4, ptri, r) == rooted_pebbling_number(4, ptri_del, r)

    # n = 5: true twins (0, 1) with common neighborhood {2, 3}, 3 ~ 4.
    g5 = adj_from_edges(5, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4)])
    g5_del = adj_from_edges(5, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4)])
    assert is_connected(5, g5_del)
    for r in range(5):
        assert rooted_pebbling_number(5, g5, r) == rooted_pebbling_number(5, g5_del, r)


def verify_template_shifts():
    k2 = adj_from_edges(2, [(0, 1)])
    # K_2 template (clique vs independent) x K_2 partner:
    # For K_n x K_2 (n >= 2), pi = 2n, so shift per added copy is h = 2.
    prev = None
    for n0 in [1, 2, 3]:
        n, g, _ = template_graph(2, [(0, 1)], [True, True], [n0, 1])
        pn, pg = box_prod(n, g, 2, k2)
        val = global_pebbling_number(pn, pg)
        assert val == 2 * n, f"Expected {2 * n}, got {val}"
        if prev is not None:
            assert val - prev == 2
        prev = val

    # Independent-set template K_{1, m} x K_2: for m >= 2, p(K_{1,m} x K_2, center) = 2(m+1).
    for m in [1, 2, 3]:
        n, g, offsets = template_graph(2, [(0, 1)], [False, False], [1, m])
        pn, pg = box_prod(n, g, 2, k2)
        val = rooted_pebbling_number(pn, pg, 0)
        assert val == 2 * (m + 1), f"K_{{1,{m}}} x K_2 center expected {2*(m+1)}, got {val}"


def verify_row_capacity_example():
    # K_2 x K_2 with target r = (0, 0): max avoider mass 3.
    # Extending by true twin row of vertex 0 gives K_3 x K_2 with rooted number 6.
    k2 = adj_from_edges(2, [(0, 1)])
    k2k2_n, k2k2 = box_prod(2, k2, 2, k2)
    assert rooted_pebbling_number(k2k2_n, k2k2, 0) == 4
    k3 = adj_from_edges(3, [(0, 1), (1, 2), (0, 2)])
    k3k2_n, k3k2 = box_prod(3, k3, 2, k2)
    assert rooted_pebbling_number(k3k2_n, k3k2, 0) == 6
    # Verify exact row capacity b_{0,(0,0)}(C) on a maximal avoider C = (0, 1, 1, 1):
    # Adding row (u0, u1) avoids (0,0) iff u0 <= 1 and u1 <= 1 (max mass 2).
    memo = {}
    max_ok = 0
    for u0 in range(5):
        for u1 in range(5):
            # vertex order in K_3 x K_2: (0,0)=0, (0,1)=1, (1,0)=2, (1,1)=3, (2,0)=4, (2,1)=5
            stock = [0, 1, 1, 1, u0, u1]
            if not can_win(k3k2_n, k3k2, 0, stock, memo):
                max_ok = max(max_ok, u0 + u1)
    assert max_ok == 2


def verify_dominating_and_order48():
    # Tight boundary check at N = 48, Q = 32: 48 * (32 - 30) = 96 >= 95 = 4 * 32 - 33.
    assert 48 * (32 - 30) == 96
    assert 4 * 32 - 33 == 95
    assert 96 >= 95
    for N in range(48, 80):
        for Q in range(32, 50):
            assert 30 * N + 4 * Q - 33 <= N * Q

    # Dominating edge in C_4 and prism C_3 x K_2 persists under twin enlargement.
    c4_edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    for mults in [(1, 1, 1, 1), (2, 1, 2, 1), (2, 2, 1, 3)]:
        n, adj, offsets = template_graph(4, c4_edges, [False, True, False, True], mults)
        a, z = offsets[0][0], offsets[1][0]
        assert z in adj[a]
        dom = adj[a] | adj[z] | {a, z}
        assert len(dom) == n

    prism_edges = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]
    for mults in [(1, 1, 1, 1, 1, 1), (2, 1, 1, 2, 1, 1), (1, 2, 1, 1, 1, 3)]:
        n, adj, offsets = template_graph(6, prism_edges, [True] * 6, mults)
        a, z = offsets[0][0], offsets[3][0]
        assert z in adj[a]
        dom = adj[a] | adj[z] | {a, z}
        assert len(dom) == n

    # Odd-cycle fixed-order threshold (Corollary 18) for ell = 1..5, n = 1..30.
    for ell in range(1, 6):
        d = 1 << ell
        sgn = 1 if ell % 2 == 0 else -1
        assert (4 * d - sgn) % 3 == 0
        p = (4 * d - sgn) // 3
        for n in range(1, 31):
            for PH in range(4 * n - 3, 4 * n + 5):
                assert n * (p - 1) + d * (PH - 1) + 1 <= p * PH


def verify_depth_two_trees():
    # Enumerate all parent assignments for U in {1, 2, 3}, L in {1, 2, 3} (nonempty active set).
    checked = 0
    for u_sz in [1, 2, 3]:
        for l_sz in [1, 2, 3]:
            for parents in itertools.product(range(u_sz), repeat=l_sz):
                if parents != tuple(sorted(parents)):
                    continue
                n = 1 + u_sz + l_sz
                edges = [(0, 1 + g) for g in range(u_sz)]
                edges += [(1 + parents[l], 1 + u_sz + l) for l in range(l_sz)]
                adj = adj_from_edges(n, edges)
                c_min = len(set(parents))
                p_val = rooted_pebbling_number(n, adj, 0)
                assert p_val == n + c_min, f"Depth-2 mismatch: {parents} got {p_val} != {n + c_min}"
                checked += 1
    assert checked >= 15


def verify_tree_product_obstruction_and_donor_bound():
    # Graph D = K_{2,4} with pendant leaf v on pole u, rooted at pole a = 0.
    # Vertices: a=0, g1..g4=1..4, u=5, v=6.
    d_edges = [(0, g) for g in range(1, 5)] + [(5, g) for g in range(1, 5)] + [(5, 6)]
    d_adj = adj_from_edges(7, d_edges)
    d_dist = bfs_dists(7, d_adj, 0)
    assert d_dist == [0, 1, 1, 1, 1, 2, 3]
    dd_n, dd_adj = box_prod(7, d_adj, 7, d_adj)
    dd_dist = bfs_dists(dd_n, dd_adj, 0)
    assert dd_dist.count(1) == 8
    assert max(dd_dist) == 6
    # Any length-6 box of nontrivial paths has at most 6 rank-1 vertices < 8.
    assert 6 < dd_dist.count(1)

    # Exact integer donor-fibre lower bound (Theorem 25):
    # ceil(4^k / (A * B)) where k maximizes 4^k * C(m, k), B = C(m, k), A = ceil(4^m / B^2).
    for m, expected in [(24, 42), (64, 195755)]:
        best_k = max(range(m + 1), key=lambda k: (1 << (2 * k)) * math.comb(m, k))
        B = math.comb(m, best_k)
        four_m = 1 << (2 * m)
        four_k = 1 << (2 * best_k)
        A = (four_m + B * B - 1) // (B * B)
        exact_lines = (four_k + A * B - 1) // (A * B)
        analytic_lb = Fraction(5 ** m, 2 * (m + 1) * four_m)
        assert exact_lines == expected, f"m={m}: expected {expected}, got {exact_lines}"
        assert exact_lines >= analytic_lb


def verify_manifest():
    manifest = ROOT / "SOURCES.sha256"
    if not manifest.exists():
        raise AssertionError("SOURCES.sha256 missing")
    count = 0
    for line in manifest.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected_hash, rel_path = line.split("  ", 1)
        fpath = ROOT / rel_path
        assert fpath.exists(), f"Missing manifest file: {rel_path}"
        actual_hash = hashlib.sha256(fpath.read_bytes()).hexdigest()
        assert actual_hash == expected_hash, f"Hash mismatch for {rel_path}"
        count += 1
    assert count > 0


def main():
    verify_true_twin_edge_redundancy()
    verify_template_shifts()
    verify_row_capacity_example()
    verify_dominating_and_order48()
    verify_depth_two_trees()
    verify_tree_product_obstruction_and_donor_bound()
    verify_manifest()
    print("ALL PAPER R3 VERIFICATION CHECKS PASSED.")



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
        'src/DominatingProducts.lean',
        'src/FiniteTestsAndObstructions.lean',
        'src/PaperR3Audit.lean',
        'src/PebblingBase.lean',
        'src/TwinReduction.lean',
        'src/TwinStabilization.lean',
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
