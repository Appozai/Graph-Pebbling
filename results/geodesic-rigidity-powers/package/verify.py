#!/usr/bin/env python3
"""
Standalone read-only verifier for Paper R4:
"Geodesic Rigidity, Single-Helper Thresholds, and Exact Cartesian Powers".

Checks (pure integer, single-threaded, < 500 MB RAM):
1. Exact single-helper threshold formula across ALL (z, v, r) triples with z != v
   (including the helper-at-root case v == r) on:
     - P_4 (4 vertices, 3 edges)
     - C_5 (5 vertices, 5 edges)
     - K_{2,3} (5 vertices, 6 edges)
     - F = P_3 [] P_3 - {(2,2)} (8 vertices, 10 edges)
   Verified against exact pebbling reachability search at both P = threshold
   (reachable) and P = threshold - 1 (unreachable when threshold >= 1).
2. Graph F exact structure:
     - 8 vertices, 10 edges, connected, diameter 4, unique diametric pair {3, 5}
     - geodesic-interval property on F
     - exact all-root pebbling prices [10, 10, 10, 16, 8, 16, 10, 10]
     - exact graph homomorphism Q_4 -> P_3 [] P_3 -> F and right inverse F -> Q_4
     - dyadic weight inequalities weightF[b] <= 2 * weightF[a] for all edges
3. Exact Cartesian power arithmetic and non-converse interval witnesses:
     - 16^k = 2^(4k) for k in {0, 1, 2, 3, 4, 5} (explicitly k=0 -> 1, k=2 -> 256)
     - Q_4 -> F power check on edges and surjectivity for k = 1, 2
     - Non-converse witness K_{2,2,2} (octahedron): diam 2, interval property holds,
       pi(K_{2,2,2}) = 6 > 4 = 2^2
     - Non-converse check on K_{2,2,2,2}: diam 2, interval property holds, pi >= 8 > 4
     - Off-geodesic barrier on F at root 0: 7 e_7 + e_6 (mass 8 = 2^3) fails root 0
4. Package integrity: verifies every entry in SOURCES.sha256 (required).
"""

if not __debug__:
    raise SystemExit("ERROR: verify.py must be run WITHOUT -O (assertions required).")

import hashlib
import itertools
import sys
from collections import deque
from pathlib import Path


def bfs_distances(n, adj):
    dist = [[-1] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if dist[s][w] == -1:
                    dist[s][w] = dist[s][u] + 1
                    q.append(w)
    for s in range(n):
        for t in range(n):
            assert dist[s][t] >= 0, "graph must be connected"
    return dist


def build_adj(n, edges):
    adj = [[] for _ in range(n)]
    seen = set()
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        key = (min(u, v), max(u, v))
        assert key not in seen, f"duplicate edge {key}"
        seen.add(key)
        adj[u].append(v)
        adj[v].append(u)
    return adj


def can_reach_one(adj, init, root):
    """Exact memoized reachability search for 1 pebble at `root`."""
    if init[root] >= 1:
        return True
    n = len(adj)
    # Canonical pruning: drop unreachable states via exact DFS memoization.
    memo = {}

    def dfs(state):
        if state[root] >= 1:
            return True
        if state in memo:
            return memo[state]
        lst = list(state)
        for u in range(n):
            if lst[u] >= 2:
                lst[u] -= 2
                for v in adj[u]:
                    lst[v] += 1
                    nxt = tuple(lst)
                    if dfs(nxt):
                        memo[state] = True
                        return True
                    lst[v] -= 1
                lst[u] += 2
        memo[state] = False
        return False

    return dfs(tuple(init))


def can_reach_fast_two_site(dist, adj, z, v, r, P):
    """Exact reachability for P e_z + e_v -> r via DFS with potential pruning.
    Because total mass decreases by 1 per move, the reachable state space
    for small graphs is tiny when bounded by exact token potential."""
    n = len(adj)
    init = [0] * n
    init[z] += P
    init[v] += 1
    if init[r] >= 1:
        return True
    # Exact DFS with distance-weighted potential pruning (sound & complete!).
    max_d = max(dist[u][r] for u in range(n))
    w = [1 << (max_d - dist[u][r]) for u in range(n)]
    target_pot = w[r]
    memo_fail = set()

    def dfs(state):
        if state[r] >= 1:
            return True
        pot = 0
        for u in range(n):
            pot += state[u] * w[u]
        if pot < target_pot:
            return False
        if state in memo_fail:
            return False
        lst = list(state)
        for u in range(n):
            if lst[u] >= 2:
                lst[u] -= 2
                for nxt_u in adj[u]:
                    lst[nxt_u] += 1
                    if dfs(tuple(lst)):
                        return True
                    lst[nxt_u] -= 1
                lst[u] += 2
        memo_fail.add(state)
        return False

    return dfs(tuple(init))


def single_helper_formula(dist, z, v, r):
    if dist[z][v] + dist[v][r] == dist[z][r]:
        return (1 << dist[z][r]) - (1 << dist[z][v])
    return 1 << dist[z][r]


def verify_single_helper_graph(name, n, edges):
    adj = build_adj(n, edges)
    dist = bfs_distances(n, adj)
    checked = 0
    root_cases = 0
    on_interval = 0
    off_interval = 0
    for z in range(n):
        for v in range(n):
            if z == v:
                continue
            for r in range(n):
                th = single_helper_formula(dist, z, v, r)
                if v == r:
                    assert th == 0, f"{name}: v==r threshold must be 0"
                    root_cases += 1
                if dist[z][v] + dist[v][r] == dist[z][r]:
                    on_interval += 1
                else:
                    off_interval += 1
                ok_at_th = can_reach_fast_two_site(dist, adj, z, v, r, th)
                assert ok_at_th, f"{name}: failed at threshold for (z={z},v={v},r={r},th={th})"
                if th > 0:
                    ok_below = can_reach_fast_two_site(dist, adj, z, v, r, th - 1)
                    assert not ok_below, f"{name}: succeeded below threshold for (z={z},v={v},r={r},th={th})"
                checked += 1
    assert checked == n * (n - 1) * n
    print(f"[OK] Single-helper exactness on {name}: {checked} triples "
          f"(on={on_interval}, off={off_interval}, v=r={root_cases})")
    return checked


def has_interval_property(dist):
    n = len(dist)
    diam = max(dist[i][j] for i in range(n) for j in range(n))
    for i in range(n):
        for j in range(n):
            if dist[i][j] == diam:
                for v in range(n):
                    if dist[i][v] + dist[v][j] != diam:
                        return False, diam
    return True, diam


def exact_rooted_price(n, adj, dist, root, lo, hi):
    """Verify pi(G, root) == lo == hi by exhibiting a losing board at mass lo - 1
    and exhaustively checking that no losing board exists at mass hi."""
    max_d = max(dist[u][root] for u in range(n))
    w = [1 << (max_d - dist[u][root]) for u in range(n)]
    target_pot = w[root]
    # Direct dominance search with exact memoization on non-root configs.
    memo_fail = set()
    memo_win = set()

    def can_win(state):
        if state[root] >= 1:
            return True
        if state in memo_win:
            return True
        if state in memo_fail:
            return False
        pot = 0
        for u in range(n):
            pot += state[u] * w[u]
        if pot < target_pot:
            memo_fail.add(state)
            return False
        lst = list(state)
        for u in range(n):
            if lst[u] >= 2:
                lst[u] -= 2
                for v in adj[u]:
                    lst[v] += 1
                    if can_win(tuple(lst)):
                        memo_win.add(state)
                        return True
                    lst[v] -= 1
                lst[u] += 2
        memo_fail.add(state)
        return False

    other_verts = [u for u in range(n) if u != root]
    caps = [((1 << dist[u][root]) - 1) for u in other_verts]

    def find_loser(mass):
        state = [0] * n

        def rec(idx, rem):
            if idx == len(other_verts):
                if rem == 0:
                    st = tuple(state)
                    if not can_win(st):
                        return st
                return None
            u = other_verts[idx]
            cap = min(rem, caps[idx])
            # For remaining vertices, max possible sum:
            rem_cap = sum(caps[idx + 1:])
            min_val = max(0, rem - rem_cap)
            for val in range(cap, min_val - 1, -1):
                state[u] = val
                res = rec(idx + 1, rem - val)
                if res is not None:
                    return res
            state[u] = 0
            return None

        return rec(0, mass)

    loser = find_loser(lo - 1)
    assert loser is not None, f"expected losing board at mass {lo - 1} for root {root}"
    assert sum(loser) == lo - 1
    assert not can_win(loser)
    # Confirm no losing board exists at mass hi (here lo == hi).
    assert lo == hi
    loser_hi = find_loser(hi)
    assert loser_hi is None, f"found unexpected losing board {loser_hi} at mass {hi} for root {root}"
    return lo, loser


def verify_graph_F():
    n = 8
    edges = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5),
             (3, 6), (4, 6), (4, 7), (5, 7)]
    assert len(edges) == 10
    adj = build_adj(n, edges)
    dist = bfs_distances(n, adj)
    iv, diam = has_interval_property(dist)
    assert iv and diam == 4, f"F must have interval property and diam 4, got {(iv, diam)}"
    diam_pairs = [(i, j) for i in range(n) for j in range(n) if dist[i][j] == 4]
    assert diam_pairs == [(3, 5), (5, 3)]

    # Verify point / retractGrid / cubeToF / cubeSection maps
    point = {0: (0, 0), 1: (1, 0), 2: (0, 1), 3: (2, 0),
             4: (1, 1), 5: (0, 2), 6: (2, 1), 7: (1, 2)}
    retract = {(0, 0): 0, (1, 0): 1, (0, 1): 2, (2, 0): 3,
               (1, 1): 4, (0, 2): 5, (2, 1): 6, (1, 2): 7, (2, 2): 4}
    for v in range(8):
        assert retract[point[v]] == v
        for u in range(8):
            l1 = abs(point[u][0] - point[v][0]) + abs(point[u][1] - point[v][1])
            assert dist[u][v] == l1
            assert ((v in adj[u]) == (l1 == 1))

    def p3_sq_adj(a, b):
        return abs(a[0] - b[0]) + abs(a[1] - b[1]) == 1

    grid_verts = [(x, y) for x in range(3) for y in range(3)]
    for a in grid_verts:
        for b in grid_verts:
            if p3_sq_adj(a, b):
                assert retract[b] in adj[retract[a]]

    # Q_4 -> P_3 [] P_3 -> F and section F -> Q_4
    q4_verts = list(itertools.product((0, 1), repeat=4))
    assert len(q4_verts) == 16

    def q4_adj(a, b):
        return sum(1 for i in range(4) if a[i] != b[i]) == 1

    def cube_to_grid(b):
        return (b[0] + b[1], b[2] + b[3])

    def cube_to_F(b):
        return retract[cube_to_grid(b)]

    coord_bits = {0: (0, 0), 1: (1, 0), 2: (1, 1)}

    def cube_section(v):
        x, y = point[v]
        return coord_bits[x] + coord_bits[y]

    q4_edges = 0
    for a in q4_verts:
        for b in q4_verts:
            if q4_adj(a, b):
                q4_edges += 1
                assert p3_sq_adj(cube_to_grid(a), cube_to_grid(b))
                assert cube_to_F(b) in adj[cube_to_F(a)]
    assert q4_edges == 64  # 32 undirected edges
    for v in range(8):
        assert cube_to_F(cube_section(v)) == v

    # Weight inequalities for weightF = 2^(4 - d(v, 5))
    weightF = [1 << (4 - dist[v][5]) for v in range(8)]
    assert weightF == [4, 2, 8, 1, 4, 16, 2, 8]
    for a in range(8):
        for b in adj[a]:
            assert weightF[b] <= 2 * weightF[a]

    # Exact all-root prices of F: [10, 10, 10, 16, 8, 16, 10, 10]
    expected_prices = [10, 10, 10, 16, 8, 16, 10, 10]
    losers = []
    for r in range(8):
        p, loser = exact_rooted_price(n, adj, dist, r, expected_prices[r], expected_prices[r])
        assert p == expected_prices[r]
        losers.append((r, p, list(loser)))
    assert max(expected_prices) == 16

    # Verify off-geodesic helper obstruction at root 0: 7 e_7 + e_6 (mass 8 = 2^3)
    assert dist[7][0] == 3 and dist[6][0] == 3 and dist[7][6] == 2
    assert dist[7][6] + dist[6][0] != dist[7][0]
    assert not can_reach_fast_two_site(dist, adj, 7, 6, 0, 7)

    # Check exact power arithmetic including k=0 and k=2
    for k in range(6):
        assert 16 ** k == 2 ** (4 * k)
    assert 16 ** 0 == 1
    assert 16 ** 1 == 16
    assert 16 ** 2 == 256

    # Explicit k=2 power homomorphism Q_8 -> F [] F (256 vertices, 64 images, 2048 directed edges) and section
    q8_verts = list(itertools.product((0, 1), repeat=8))
    assert len(q8_verts) == 256
    f2_images = set()
    q8_dir_edges = 0
    for a in q8_verts:
        fa = (cube_to_F(a[:4]), cube_to_F(a[4:]))
        f2_images.add(fa)
        for bit in range(8):
            b = list(a)
            b[bit] ^= 1
            fb = (cube_to_F(tuple(b[:4])), cube_to_F(tuple(b[4:])))
            q8_dir_edges += 1
            # Edge in F [] F: exactly one coordinate moves along an edge of F
            same0 = (fa[0] == fb[0])
            same1 = (fa[1] == fb[1])
            assert (same0 and fb[1] in adj[fa[1]]) or (same1 and fb[0] in adj[fa[0]])
    assert len(f2_images) == 64 and q8_dir_edges == 2048
    for u in range(8):
        for v in range(8):
            sec = cube_section(u) + cube_section(v)
            assert (cube_to_F(sec[:4]), cube_to_F(sec[4:])) == (u, v)

    print("[OK] Graph F verified: 8v/10e, diam=4, interval=True, Q4 map & right-inverse section OK")
    print("[OK] Explicit power map Q8 -> F [] F verified: 256 vertices, 64 images, 2048 directed edges, right-inverse section OK")
    print(f"[OK] Graph F all-root prices: {expected_prices} (global pi(F)=16)")
    for r, p, w in losers:
        print(f"     root {r}: pi(F,{r})={p}, losing mass-{p-1} board={w}")
    print("[OK] Arithmetic identities 16^k = 2^(4k) checked for k=0..5 (general theorem proved in Lean/manuscript)")


def verify_interval_non_converse():
    # Octahedron K_{2,2,2}
    n = 6
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if u // 2 != v // 2]
    assert len(edges) == 12
    adj = build_adj(n, edges)
    dist = bfs_distances(n, adj)
    iv, diam = has_interval_property(dist)
    assert iv and diam == 2
    p, loser = exact_rooted_price(n, adj, dist, 0, 6, 6)
    assert p == 6 and p > (1 << diam)
    # By vertex-transitivity, check all roots have price 6
    for r in range(n):
        pr, _ = exact_rooted_price(n, adj, dist, r, 6, 6)
        assert pr == 6
    print(f"[OK] Non-converse witness K_{{2,2,2}}: diam=2, interval=True, pi=6 > 4=2^2, loser={list(loser)}")

    # Also check K_{2,2,2,2} (8 vertices, 24 edges, diam 2, interval=True, pi >= 8 > 4)
    n8 = 8
    edges8 = [(u, v) for u in range(n8) for v in range(u + 1, n8) if u // 2 != v // 2]
    adj8 = build_adj(n8, edges8)
    dist8 = bfs_distances(n8, adj8)
    iv8, diam8 = has_interval_property(dist8)
    assert iv8 and diam8 == 2
    board8 = [0] + [1] * 7
    assert sum(board8) == 7 and not can_reach_one(adj8, board8, 0)
    print(f"[OK] Non-converse witness K_{{2,2,2,2}}: diam=2, interval=True, pi>=8 > 4=2^2")


def verify_checksums():
    pkg_dir = Path(__file__).resolve().parent
    sha_file = pkg_dir / "SOURCES.sha256"
    assert sha_file.is_file(), f"Missing SOURCES.sha256 in {pkg_dir}"
    count = 0
    for line in sha_file.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        expected, rel = line.split(None, 1)
        target = pkg_dir / rel
        assert target.exists(), f"missing file in SOURCES.sha256: {rel}"
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        assert actual == expected, f"SHA-256 mismatch for {rel}: {actual} != {expected}"
        count += 1
    print(f"[OK] SOURCES.sha256 verified: {count} files match")


def main():
    total = 0
    # P_4
    total += verify_single_helper_graph("P_4", 4, [(0, 1), (1, 2), (2, 3)])
    # C_5
    total += verify_single_helper_graph("C_5", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])
    # K_{2,3}
    k23_edges = [(u, v) for u in (0, 1) for v in (2, 3, 4)]
    total += verify_single_helper_graph("K_{2,3}", 5, k23_edges)
    # F = P_3 [] P_3 - corner
    f_edges = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5),
               (3, 6), (4, 6), (4, 7), (5, 7)]
    total += verify_single_helper_graph("F", 8, f_edges)
    print(f"[OK] Total single-helper triples verified: {total}")

    verify_graph_F()
    verify_interval_non_converse()
    verify_checksums()
    print("[PASS] Paper R4 standalone verification complete.")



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
        'src/CartesianAndCube.lean',
        'src/Core.lean',
        'src/GraphFAndPowers.lean',
        'src/MetricAndDelivery.lean',
        'src/PaperR4Audit.lean',
        'src/SingleHelper.lean',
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
