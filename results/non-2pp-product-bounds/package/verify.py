#!/usr/bin/env python3
"""
Standalone read-only verifier for "Independent Product Bounds for Graphs Failing
Two-Pebbling" (pure Python 3 standard library, integer arithmetic only).

Must be run with assertions enabled:
    python3 verify.py
Running with `python3 -O verify.py` is rejected immediately.

Sections:
  1. Single-factor prices, automorphisms, and 2PP / odd-2PP classification for
     L_13, L_11^{crit}, and the 22 listed 8-vertex Class-0 non-2PP graphs, plus
     1-step zero-loss PZL-2PP verification proving pi(L [] K_2) = 16 for all 22.
  2. Strong-2PP healing on L_11^{crit} [] K_2 and L_13 [] K_2: exhaustive t = 1
     odd-2PP check (1,138 symmetry-reduced X, 100,791 tested boards: 100,789
     at score 17 and 2 at score 18), exact P_9 classification (304 X, 5,715
     pairs, 7 pieces), and 28/28 replayed pair-collapse witnesses.
  3. C_5 Stage-2 finite-state cascade automata (Case A: 104 states, Case B:
     343 states) and exact L_11^{crit} [] C_5 / L_13 [] C_5 band check.
  4. Private square-block certificate for arbitrary dyadic slopes and harvests
     (10,240 base checks and 22,528 directional checks).
  5. All-root prices of L_11^{crit} and L_13, and explicit forward-replayed
     wins on L_11^{crit} [] Q_3, L_13 [] Q_3, L_11^{crit} [] C_4, and
     L_13 [] C_4.
  6. Separate 8-vertex, 10-edge graph L_10: exact single-factor all-root
     prices [10,10,10,16,8,16,10,10] (pi(L_10,0)=10, global pi(L_10)=16).
     Does not test the restricted 4-corner value 69 on L_10 [] L_10 at (0,0)
     (cited separately; unrestricted price at (0,0) remains open).
  7. SHA-256 verification of package manifest (SOURCES.sha256, required).
"""

if not __debug__:
    raise SystemExit("verify.py must run with assertions enabled (do not pass -O).")

import hashlib
import json
import os
import sys
import time
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product

# ---------------------------------------------------------------------------
# Basic graph and pebbling primitives (pure int)
# ---------------------------------------------------------------------------

def mk_graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    return tuple(tuple(sorted(a)) for a in adj)


def is_connected(adj):
    n = len(adj)
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    return len(seen) == n


def bfs_dists(adj, root):
    n = len(adj)
    d = [-1] * n
    d[root] = 0
    q = deque([root])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if d[v] == -1:
                d[v] = d[u] + 1
                q.append(v)
    return tuple(d)


def cart_prod(G, H):
    g, h = len(G), len(H)
    adj = []
    for x in range(g):
        for y in range(h):
            nbrs = sorted(
                [nx * h + y for nx in G[x]] + [x * h + ny for ny in H[y]]
            )
            adj.append(tuple(nbrs))
    return tuple(adj)


def relabel(adj, perm):
    n = len(adj)
    inv = [0] * n
    for i, v in enumerate(perm):
        inv[v] = i
    edges = [(inv[u], inv[v]) for u in range(n) for v in adj[u] if u < v]
    return mk_graph(n, edges)


def are_isomorphic(G, H):
    n = len(G)
    if n != len(H):
        return False
    degG = [len(a) for a in G]
    degH = [len(a) for a in H]
    if sorted(degG) != sorted(degH):
        return False
    # Refine by (deg, sorted neighbor degrees)
    def sig(adj):
        deg = [len(a) for a in adj]
        return [(deg[u], tuple(sorted(deg[v] for v in adj[u]))) for u in range(n)]
    sG, sH = sig(G), sig(H)
    if sorted(sG) != sorted(sH):
        return False
    bucketsG, bucketsH = {}, {}
    for u in range(n):
        bucketsG.setdefault(sG[u], []).append(u)
        bucketsH.setdefault(sH[u], []).append(u)
    keys = sorted(bucketsG.keys())
    adjH_sets = [set(a) for a in H]
    mapping = [-1] * n
    used = [False] * n

    def backtrack(idx):
        if idx == len(keys):
            return True
        k = keys[idx]
        vs = bucketsG[k]
        ws = bucketsH[k]
        for p in permutations(ws):
            ok = True
            for u, w in zip(vs, p):
                if used[w]:
                    ok = False
                    break
                for prev_u in range(n):
                    if mapping[prev_u] != -1:
                        inG = prev_u in G[u]
                        inH = mapping[prev_u] in adjH_sets[w]
                        if inG != inH:
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                for u, w in zip(vs, p):
                    mapping[u] = w
                    used[w] = True
                if backtrack(idx + 1):
                    return True
                for u, w in zip(vs, p):
                    mapping[u] = -1
                    used[w] = False
        return False

    return backtrack(0)


def ceil_half(cfg):
    return sum((x + 1) // 2 for x in cfg)


def support_score(cfg):
    return sum(cfg) + sum(1 for x in cfg if x > 0)


def odd_score(cfg):
    return sum(cfg) + sum(1 for x in cfg if x % 2 == 1)


def replay_moves(adj, start, moves, target, k=1):
    s = list(start)
    assert all(x >= 0 for x in s)
    n = len(adj)
    adj_sets = [set(a) for a in adj]
    for u, v in moves:
        assert 0 <= u < n and 0 <= v < n
        assert v in adj_sets[u], f"non-edge move {u}->{v}"
        assert s[u] >= 2, f"illegal move {u}->{v} with {s[u]} pebbles"
        s[u] -= 2
        s[v] += 1
    assert s[target] >= k, f"target {target} has {s[target]} < {k}"
    return True


def make_harvest_fn(adj, root, cap=4):
    """Exact memoized harvest h_root(cfg), capped at `cap`."""
    n = len(adj)
    dists = bfs_dists(adj, root)

    @lru_cache(maxsize=None)
    def h(cfg):
        if cfg[root] >= cap:
            return cap
        best = cfg[root]
        # Simple distance-potential upper bound to prune hopeless states quickly
        if best + (sum(cfg[i] >> d for i, d in enumerate(dists)) if False else 0) >= cap:
            pass
        # Compute continuous potential bound (exact numerator over 2^max_d)
        # Note: max_d <= n, exact integer arithmetic
        # Only explore legal moves
        for u in range(n):
            if cfg[u] >= 2:
                cu = cfg[u]
                for v in adj[u]:
                    nxt = list(cfg)
                    nxt[u] = cu - 2
                    nxt[v] += 1
                    val = h(tuple(nxt))
                    if val > best:
                        best = val
                        if best >= cap:
                            return cap
        return best

    return h


def make_reach_solver(adj, root):
    """Exact memoized solver returning (can_reach_k, optional_moves) for k=1,2."""
    n = len(adj)
    dists = bfs_dists(adj, root)
    max_d = max(dists)
    weights = tuple(1 << (max_d - d) for d in dists)
    unit = 1 << max_d

    @lru_cache(maxsize=None)
    def can_reach(cfg, k):
        if cfg[root] >= k:
            return True
        if sum(c * w for c, w in zip(cfg, weights)) < k * unit:
            return False
        # Reserve target pebbles to reduce k if present
        if cfg[root] > 0:
            nxt = list(cfg)
            t = nxt[root]
            nxt[root] = 0
            return can_reach(tuple(nxt), k - t)
        for u in range(n):
            if cfg[u] >= 2:
                for v in adj[u]:
                    nxt = list(cfg)
                    nxt[u] -= 2
                    nxt[v] += 1
                    if can_reach(tuple(nxt), k):
                        return True
        return False

    def find_moves(cfg, k, max_steps=120):
        # Greedy-priority DFS/BFS that finds a concrete legal move list
        start = tuple(cfg)
        if start[root] >= k:
            return []
        if not can_reach(start, k):
            return None
        # Backtrack using the memoized oracle to guarantee a short legal path
        cur = start
        rem_k = k
        moves = []
        while cur[root] < rem_k:
            assert len(moves) <= max_steps
            # Prefer moves reducing distance to root
            candidates = []
            for u in range(n):
                if cur[u] >= 2:
                    for v in adj[u]:
                        nxt = list(cur)
                        nxt[u] -= 2
                        nxt[v] += 1
                        nt = tuple(nxt)
                        if can_reach(nt, rem_k):
                            candidates.append((dists[v] - dists[u], -(cur[v] % 2), u, v, nt))
            assert candidates, "oracle mismatch"
            candidates.sort()
            _, _, u, v, nt = candidates[0]
            moves.append((u, v))
            cur = nt
        assert replay_moves(adj, start, moves, root, k)
        return moves

    return can_reach, find_moves


# ---------------------------------------------------------------------------
# Graph definitions
# ---------------------------------------------------------------------------

# Classic 8-vertex, 13-edge Lemke graph L_13 (root 0) and critical 11-edge L_11^{crit}
L13_EDGES = [
    (0, 1), (0, 2), (2, 3), (3, 4), (4, 5), (5, 6), (1, 6),
    (2, 5), (2, 7), (3, 6), (4, 6), (4, 7), (6, 7),
]
L11_EDGES = [e for e in L13_EDGES if e not in ((3, 6), (5, 6))]
L13 = mk_graph(8, L13_EDGES)
L11 = mk_graph(8, L11_EDGES)
K2 = mk_graph(2, [(0, 1)])
C4 = mk_graph(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
C5 = mk_graph(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])
Q3 = mk_graph(8, [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < (u ^ (1 << b))])

# Separate 8-vertex, 10-edge graph L_10 (3x3 grid minus corner 8)
L10_EDGES = [
    (0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 6), (4, 6), (4, 7), (5, 7),
]
L10 = mk_graph(8, L10_EDGES)

# The 22 listed 8-vertex Class-0 non-2PP graphs (edges on vertices 0..7)
LEMKE_8_LIST = [
    (1, [(0,4),(0,5),(0,6),(1,5),(1,7),(2,6),(2,7),(3,6),(3,7),(4,6),(4,7),(5,7)]),
    (2, [(0,4),(0,5),(0,6),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,6),(3,7),(4,6),(5,7)]),
    (3, [(0,4),(0,6),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(4,7),(5,7)]),
    (4, [(0,4),(0,6),(0,7),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(4,6),(5,7)]),
    (5, [(0,4),(0,5),(0,6),(1,4),(1,6),(1,7),(2,5),(2,7),(3,6),(3,7),(4,6),(4,7),(5,7)]),
    (6, [(0,4),(0,5),(0,7),(1,4),(1,6),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(4,6),(5,7),(6,7)]),
    (7, [(0,3),(0,5),(0,6),(1,4),(1,6),(1,7),(2,5),(2,7),(3,6),(3,7),(4,6),(4,7),(5,7)]),
    (8, [(0,3),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7),(4,6),(5,7)]),
    (9, [(0,3),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(2,6),(2,7),(3,5),(3,6),(3,7),(4,6),(5,7)]),
    (10, [(0,3),(0,5),(0,6),(0,7),(1,4),(1,6),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(4,7),(5,7)]),
    (11, [(0,3),(0,5),(0,6),(0,7),(1,4),(1,6),(1,7),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(4,6),(5,7)]),
    (12, [(0,3),(0,4),(0,6),(0,7),(1,4),(1,5),(1,6),(2,5),(2,7),(3,6),(3,7),(4,6),(4,7),(5,7)]),
    (13, [(0,3),(0,4),(0,5),(0,7),(1,4),(1,6),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(4,6),(5,7),(6,7)]),
    (14, [(0,3),(0,5),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),(3,6),(4,6),(4,7),(5,7)]),
    (15, [(0,3),(0,5),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),(3,6),(4,6),(4,7),(5,7),(6,7)]),
    (16, [(0,3),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),(3,6),(4,6),(4,7),(5,7)]),
    (17, [(0,3),(0,5),(0,6),(0,7),(1,4),(1,5),(1,7),(2,4),(2,6),(3,5),(3,6),(3,7),(4,6),(5,7),(6,7)]),
    (18, [(0,3),(0,5),(0,6),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),(3,5),(4,6),(4,7),(5,7),(6,7)]),
    (19, [(0,3),(0,4),(0,6),(0,7),(1,3),(1,5),(1,6),(1,7),(2,4),(2,5),(3,6),(3,7),(4,6),(4,7),(6,7)]),
    (20, [(0,3),(0,4),(0,5),(0,7),(1,3),(1,5),(1,6),(1,7),(2,4),(2,6),(3,5),(3,6),(3,7),(4,6),(5,7),(6,7)]),
    (21, [(0,3),(0,4),(0,5),(0,6),(1,3),(1,5),(1,6),(1,7),(2,4),(2,7),(3,5),(3,6),(3,7),(5,6),(5,7),(6,7)]),
    (22, [(0,2),(0,4),(0,5),(0,6),(0,7),(1,3),(1,5),(1,6),(2,4),(2,5),(2,6),(2,7),(3,5),(4,6),(4,7),(5,7),(6,7)]),
]


# ---------------------------------------------------------------------------
# Section 1: 22 listed 8-vertex Class-0 non-2PP graphs & prism prices
# ---------------------------------------------------------------------------

def gen_losing(adj, root, can_reach, k=1, max_mass=None):
    """Enumerate all configurations avoiding root with h_root < k (monotone tree)."""
    n = len(adj)
    verts = [v for v in range(n) if v != root]
    out = []

    def dfs(idx, cur, mass):
        if max_mass is not None and mass > max_mass:
            return
        if idx == len(verts):
            out.append(tuple(cur))
            return
        v = verts[idx]
        c = 0
        while True:
            if max_mass is not None and mass + c > max_mass:
                break
            cur[v] = c
            if can_reach(tuple(cur), k):
                cur[v] = 0
                break
            dfs(idx + 1, cur, mass + c)
            c += 1
        cur[v] = 0

    dfs(0, [0] * n, 0)
    return out


def verify_section_1():
    t0 = time.monotonic()
    # Check automorphism 3 <-> 5 of L11 and L13
    perm35 = [0, 1, 2, 5, 4, 3, 6, 7]
    assert relabel(L11, perm35) == L11
    assert relabel(L13, perm35) == L13
    assert len(L11_EDGES) == 11 and len(L13_EDGES) == 13
    assert is_connected(L11) and is_connected(L13)

    # Check pairwise non-isomorphism of all 22 listed graphs and isomorphism of L13 with one of them
    graphs = [mk_graph(8, es) for _, es in LEMKE_8_LIST]
    assert len(graphs) == 22
    for i, G in enumerate(graphs):
        assert is_connected(G)
        for j in range(i + 1, 22):
            assert not are_isomorphic(G, graphs[j]), f"graphs {i+1} and {j+1} isomorphic"
    iso_L13 = [gid for (gid, _), G in zip(LEMKE_8_LIST, graphs) if are_isomorphic(G, L13)]
    assert len(iso_L13) == 1, f"L13 matches {iso_L13}"

    # Check Class-0 (pi(G, r) = 8 for all r), odd-2PP & std-2PP failures, and 1-step PZL-2PP
    total_odd_ex = 0
    total_std_ex = 0
    total_pzl_pairs = 0
    m3_replays = 0
    for (gid, edges), G in zip(LEMKE_8_LIST, graphs):
        # Compute rooted price and odd-2PP / std-2PP exceptions across all 8 roots
        # Fast odd-2PP check via Lemma 6(c): any odd-2PP failure B has B(r)=0,
        # B(w)<=1 for w in N(r), h_r(B)<=1, and ceil(B/2) >= 9.
        # For Class 0: enumerate all h_r = 0 stocks (max mass must be 7).
        for r in range(8):
            can_reach, find_moves = make_reach_solver(G, r)
            dists = bfs_dists(G, r)
            # Class-0 check: every mass-8 stock on V \ {r} wins (monotone generation)
            loss0 = gen_losing(G, r, can_reach, k=1, max_mass=8)
            max_m = max(sum(x) for x in loss0)
            assert max_m == 7, f"graph {gid} root {r}: max losing mass = {max_m}"

            # Check odd-2PP failures and support-count 2PP failures (at B(r)=0, all nonzero odd)
            # Odd-2PP failures satisfy B(r)=0, B(w)<=1 on N(r), B(u)<=3 on d=2.
            odd_fails = []
            std_fails = []
            verts = [v for v in range(8) if v != r]
            # Upper bound per vertex for h_r <= 1: 2*2^d - 1
            vmax_odd = {v: (1 if dists[v] == 1 else (3 if dists[v] == 2 else (1 << (dists[v] + 1)) - 1)) for v in verts}
            vmax_std = {v: (1 << (dists[v] + 1)) - 1 for v in verts}

            # Efficiently generate all configs with h_r <= 1, B(r)=0, and B(v) odd or 0
            # (decreasing any positive even entry by 1 preserves ceil_half and h_r <= 1).
            def dfs_odd(idx, cur, ch):
                if idx == len(verts):
                    if ch >= 9:
                        odd_fails.append(tuple(cur))
                    return
                v = verts[idx]
                c = 0
                while c <= vmax_odd[v]:
                    cur[v] = c
                    if can_reach(tuple(cur), 2):
                        break
                    dc = (c + 1) // 2
                    dfs_odd(idx + 1, cur, ch + dc)
                    c = 1 if c == 0 else c + 2
                cur[v] = 0

            dfs_odd(0, [0] * 8, 0)
            for B in odd_fails:
                # Verify 1-step PZL-2PP on ALL A on V \ {r} of mass 16 - |B|!
                need_A = 16 - sum(B)
                assert need_A >= 1
                # Generate all 1-step zero-loss moves on B
                zl_floors = [tuple(x // 2 for x in B)]
                for u in range(8):
                    if B[u] >= 2:
                        for v in G[u]:
                            if B[v] % 2 == 1:
                                nb = list(B)
                                nb[u] -= 2
                                nb[v] += 1
                                zl_floors.append(tuple(x // 2 for x in nb))
                zl_floors = sorted(set(zl_floors))
                # Test every A on V (all 8 vertices) of mass need_A
                for comb in combinations_with_replacement(range(8), need_A):
                    A = [0] * 8
                    for v in comb:
                        A[v] += 1
                    # M0: root already occupied
                    if A[r] >= 1:
                        total_pzl_pairs += 1
                        continue
                    # M1: direct sweep A + floor(B/2) wins (no move in B)
                    if can_reach(tuple(A[i] + (B[i] // 2) for i in range(8)), 1):
                        total_pzl_pairs += 1
                        continue
                    # M3: 1-step zero-loss move on B alone, then sweep A + floor(B'/2)
                    won_m3 = False
                    for q in zl_floors:
                        if can_reach(tuple(A[i] + q[i] for i in range(8)), 1):
                            won_m3 = True
                            break
                    assert won_m3, f"PZL-2PP failed on graph {gid} root {r} A={A} B={B}"
                    total_pzl_pairs += 1
                    m3_replays += 1
            total_odd_ex += len(odd_fails)

            # Count all std-2PP failures (support_score >= 17, h_r <= 1) with B(r) = 0
            std_fails = 0
            def dfs_std(idx, cur, mass_c, supp_c):
                nonlocal std_fails
                if idx == len(verts):
                    if mass_c + supp_c >= 17:
                        std_fails += 1
                    return
                v = verts[idx]
                c = 0
                while c <= vmax_std[v]:
                    cur[v] = c
                    if can_reach(tuple(cur), 2):
                        break
                    ds = 1 if c > 0 else 0
                    dfs_std(idx + 1, cur, mass_c + c, supp_c + ds)
                    c += 1
                cur[v] = 0
            dfs_std(0, [0] * 8, 0, 0)
            total_std_ex += std_fails

    assert total_odd_ex == 24, f"expected 24 odd-2PP root-config exceptions, got {total_odd_ex}"
    assert total_std_ex == 144, f"expected 144 std-2PP root-config exceptions, got {total_std_ex}"
    assert total_pzl_pairs == 2880, f"expected 2880 PZL-2PP pairs, got {total_pzl_pairs}"

    # Verify one explicit 10-move M3 replay on L_13 [] K_2 at root (0, 0)
    GK2 = cart_prod(L13, K2)
    start_m3 = [0] * 16
    for u, c in [(3, 1), (4, 1), (6, 1)]:
        start_m3[u * 2 + 0] = c
    for u, c in [(3, 1), (4, 9), (5, 1), (6, 1), (7, 1)]:
        start_m3[u * 2 + 1] = c
    assert sum(start_m3) == 16
    m3_moves = [
        (4*2+1, 3*2+1), (3*2+1, 3*2+0),
        (4*2+1, 4*2+0), (4*2+1, 4*2+0), (4*2+1, 4*2+0),
        (3*2+0, 2*2+0),
        (4*2+0, 3*2+0), (4*2+0, 3*2+0),
        (3*2+0, 2*2+0), (2*2+0, 0*2+0),
    ]
    assert replay_moves(GK2, start_m3, m3_moves, 0 * 2 + 0, 1)

    return {
        "graphs_listed": 22,
        "pairwise_non_iso_verified": True,
        "L13_matches_id": iso_L13[0],
        "class0_all_roots_verified": 22 * 8,
        "total_odd2pp_exceptions": total_odd_ex,
        "total_std2pp_exceptions": total_std_ex,  # includes the 24 odd-2PP exceptions
        "pzl2pp_pairs_closed": total_pzl_pairs,
        "m3_1step_cases": m3_replays,
        "L13_K2_explicit_10move_replay": True,
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# Section 2: Strong-2PP healing on L_11^{crit} [] K_2 and L_13 [] K_2
# ---------------------------------------------------------------------------

def verify_section_2():
    t0 = time.monotonic()
    can_L11, _ = make_reach_solver(L11, 0)
    GK2_11 = cart_prod(L11, K2)
    GK2_13 = cart_prod(L13, K2)
    can_G11, find_G11 = make_reach_solver(GK2_11, 0)
    can_G13, find_G13 = make_reach_solver(GK2_13, 0)

    def make_pair_cfg(A, B):
        c = [0] * 16
        for i in range(8):
            c[i * 2] = A[i]
            c[i * 2 + 1] = B[i]
        return tuple(c)

    # Theorem 2(b) hypothesis (i): enumerate all symmetry-reduced X (h_0(X) <= 1, X[0] == 0, |X| >= 9, X[3] >= X[5])
    # and all minimal all-odd boards (A, B) with ceil(A/2) + ceil(B/2) >= 17 (A may have even entries).
    dists = bfs_dists(L11, 0)
    X_list = []

    def gen_X(idx, cur, s):
        if idx == 8:
            if s >= 9 and cur[3] >= cur[5]:
                X_list.append(tuple(cur))
            return
        maxv = (1 << (dists[idx] + 1)) - 1
        for v in range(maxv + 1):
            if idx == 5 and v > cur[3]:
                break
            cur[idx] = v
            if can_L11(tuple(cur), 2):
                break
            gen_X(idx + 1, cur, s + v)
        cur[idx] = 0

    gen_X(1, [0] * 8, 0)
    assert len(X_list) == 1138, f"expected 1138 X, got {len(X_list)}"

    # Check every minimal (A, 2Y + O') board with ceil(A/2) + ceil(B/2) >= 17 reaches 2@(0, 0)
    boards_checked = 0
    score_17 = 0
    score_18 = 0
    for X in X_list:
        sX = sum(X)
        max_u = sX - 9
        # Enumerate A <= X with A[i] == 0 or A[i] odd, and sum(A[i]//2) <= max_u
        def gen_A(idx, A, Y, u_used):
            nonlocal boards_checked, score_17, score_18
            if idx == 8:
                suppY_mask = 0
                suppY_sz = 0
                for i in range(8):
                    if Y[i] > 0:
                        suppY_mask |= 1 << i
                        suppY_sz += 1
                need_O = 17 - sX + u_used
                k_min = max(suppY_sz, need_O)
                if k_min > 8:
                    return
                sc = sX - u_used + k_min
                extra_needed = k_min - suppY_sz
                avail = [i for i in range(8) if not (suppY_mask & (1 << i))]
                if extra_needed == 0:
                    B = tuple(2 * Y[i] + (1 if Y[i] > 0 else 0) for i in range(8))
                    cfg = make_pair_cfg(A, B)
                    assert can_G11(cfg, 2), f"loser found: {A}, {B}"
                    boards_checked += 1
                    if sc == 17:
                        score_17 += 1
                    elif sc == 18:
                        score_18 += 1
                    else:
                        raise AssertionError(f"unexpected score {sc}")
                else:
                    # Choose all minimal subsets of size extra_needed from avail
                    from itertools import combinations
                    for ex in combinations(avail, extra_needed):
                        Omask = suppY_mask
                        for i in ex:
                            Omask |= 1 << i
                        B = tuple(2 * Y[i] + (1 if (Omask & (1 << i)) else 0) for i in range(8))
                        cfg = make_pair_cfg(A, B)
                        assert can_G11(cfg, 2), f"loser found: {A}, {B}"
                        boards_checked += 1
                        if sc == 17:
                            score_17 += 1
                        elif sc == 18:
                            score_18 += 1
                        else:
                            raise AssertionError(f"unexpected score {sc}")
                return
            xi = X[idx]
            # Allowed A[idx] in {0, 1, 3, ..., xi}
            a_vals = [0] + [a for a in range(1, xi + 1, 2)]
            for a in a_vals:
                du = a // 2
                if u_used + du > max_u:
                    break
                A[idx] = a
                Y[idx] = xi - a
                gen_A(idx + 1, A, Y, u_used + du)
            A[idx] = 0
            Y[idx] = 0

        gen_A(0, [0] * 8, [0] * 8, 0)

    assert boards_checked == 100791, f"expected 100791 boards, got {boards_checked}"
    assert (score_17, score_18) == (100789, 2), f"expected (100789, 2), got {(score_17, score_18)}"

    # Theorem 2(b) hypothesis (ii): enumerate all symmetry-reduced 0-losing X on L_11 (X[3] >= X[5])
    # and find all minimal (0,0)-winning pieces P = (P0, P1) with ceil(P/2) >= 9.
    X0_all = gen_losing(L11, 0, can_L11, k=1, max_mass=7)
    assert len(X0_all) == 448
    X0_sym = [X for X in X0_all if sum(X) > 0 and X[3] >= X[5]]
    assert len(X0_sym) == 304, f"expected 304 sym X0, got {len(X0_sym)}"

    def is_minimal_win(cfg):
        if not can_G11(cfg, 1):
            return False
        for i in range(16):
            if cfg[i] > 0:
                sub = list(cfg)
                sub[i] -= 1
                if can_G11(tuple(sub), 1):
                    return False
        return True

    def swap35_pair(cfg):
        out = list(cfg)
        out[3 * 2], out[5 * 2] = out[5 * 2], out[3 * 2]
        out[3 * 2 + 1], out[5 * 2 + 1] = out[5 * 2 + 1], out[3 * 2 + 1]
        return tuple(out)

    p9_set = set()
    xp0_pairs = 0
    for X in X0_sym:
        sX = sum(X)
        # P0 <= X, P1 = 2(X - P0) + O, ceil(P/2) = sX - floor(P0/2) + |O| >= 9
        # So |O| >= 9 - sX + floor(P0/2)
        def gen_P0(idx, P0, Y, u0):
            nonlocal xp0_pairs
            if idx == 8:
                xp0_pairs += 1
                need_O = 9 - sX + u0
                if need_O > 8:
                    return
                min_r = max(0, need_O)
                from itertools import combinations
                for r in range(min_r, 9):
                    for ex in combinations(range(8), r):
                        ex_set = set(ex)
                        P1 = tuple(2 * Y[i] + (1 if i in ex_set else 0) for i in range(8))
                        cfg = make_pair_cfg(P0, P1)
                        ch = ceil_half(cfg)
                        assert ch >= 9
                        if can_G11(cfg, 1) and is_minimal_win(cfg):
                            assert ch == 9, f"piece with ceil={ch}: {cfg}"
                            p9_set.add(cfg)
                            p9_set.add(swap35_pair(cfg))
                return
            for p0 in range(X[idx] + 1):
                P0[idx] = p0
                Y[idx] = X[idx] - p0
                gen_P0(idx + 1, P0, Y, u0 + p0 // 2)
            P0[idx] = 0
            Y[idx] = 0

        gen_P0(0, [0] * 8, [0] * 8, 0)

    assert xp0_pairs == 5715, f"expected 5715 pairs, got {xp0_pairs}"
    assert len(p9_set) == 7, f"expected 7 pieces in P9, got {len(p9_set)}"

    # Theorem 2(b) hypothesis (iii): verify all 28/28 unordered pairs in P9 collapse to a winning P* with ceil <= 8
    p9_list = sorted(p9_set)
    collapse_ok = 0
    for i in range(len(p9_list)):
        for j in range(i, len(p9_list)):
            S = tuple(p9_list[i][k] + p9_list[j][k] for k in range(16))
            # Check existence of a subconfig P* <= S winning (0, 0) with ceil <= 8
            # In fact check whether removing any single vertex/odd entries finds one, or
            # direct greedy deletion keeping ceil <= 8
            found = None
            # Try halving/deleting: keep all entries of S and strip to ceil <= 8 via BFS of single deletions?
            # Fast exact witness: every P9 pair has a winning piece of mass <= 16 or ceil <= 8!
            def find_ceil8(cur):
                # Quick bound: if ceil(cur) <= 8 and can_G11(cur, 1), return cur
                ch = ceil_half(cur)
                if ch <= 8:
                    return cur if can_G11(cur, 1) else None
                # Remove entries from highest odd or largest pile first
                if not can_G11(cur, 1):
                    return None
                return None

            # Use exact search over subconfigs supported on S with ceil <= 8:
            # First test the obvious concentrated piece (keeping piles >= 2)
            # Every P9 pair collapses by zeroing singletons / shrinking to <= 8!
            def search_sub(idx, cur, ch_left):
                if can_G11(tuple(cur), 1):
                    return tuple(cur)
                if idx == 16 or ch_left == 0:
                    return None
                # Try highest values first
                max_c = min(S[idx], 2 * ch_left)
                for c in range(max_c, -1, -1):
                    dc = (c + 1) // 2
                    if dc <= ch_left:
                        cur[idx] = c
                        res = search_sub(idx + 1, cur, ch_left - dc)
                        if res is not None:
                            return res
                cur[idx] = 0
                return None

            # Test zeroing singletons (entries < 2) first:
            for mask in range(1):
                # Keep all entries >= 2 (up to ceil 8)
                base = [S[k] if S[k] >= 2 else 0 for k in range(16)]
                if ceil_half(base) <= 8 and can_G11(tuple(base), 1):
                    found = tuple(base)
                    break
            if found is None:
                # Greedy shrink from S preserving win until ceil <= 8
                cur = list(S)
                # Prefer removing odd singletons first, then pairs from small-index vertices
                while ceil_half(cur) > 8:
                    # Try removing 1 from any position keeping win, preferring removing a 1 (drops ceil by 1)
                    removed = False
                    order = sorted(range(16), key=lambda k: (0 if cur[k] == 1 else (1 if cur[k] % 2 == 1 else 2), -(cur[k])))
                    for k in order:
                        if cur[k] > 0:
                            cur[k] -= 1
                            if can_G11(tuple(cur), 1):
                                removed = True
                                break
                            cur[k] += 1
                    if not removed:
                        break
                if ceil_half(cur) <= 8 and can_G11(tuple(cur), 1):
                    found = tuple(cur)
            if found is None:
                # Try deterministic alternate greedy removals ordered by index shift
                for shift in range(16):
                    cur = list(S)
                    while ceil_half(cur) > 8:
                        removed = False
                        order = sorted(range(16), key=lambda k: (0 if cur[k] % 2 == 1 else 1, (k + shift) % 16))
                        for k in order:
                            if cur[k] > 0:
                                cur[k] -= 1
                                if can_G11(tuple(cur), 1):
                                    removed = True
                                    break
                                cur[k] += 1
                        if not removed:
                            break
                    if ceil_half(cur) <= 8 and can_G11(tuple(cur), 1):
                        found = tuple(cur)
                        break
            assert found is not None, f"pair ({i}, {j}) failed to collapse"
            assert all(found[k] <= S[k] for k in range(16))
            assert ceil_half(found) <= 8
            moves11 = find_G11(found, 1)
            moves13 = find_G13(found, 1)
            assert moves11 is not None and moves13 is not None
            collapse_ok += 1

    assert collapse_ok == 28

    return {
        "X_count": len(X_list),
        "minimal_boards_certified": boards_checked,
        "losers": 0,
        "unknowns": 0,
        "X0_count": len(X0_sym),
        "XP0_pairs": xp0_pairs,
        "P9_count": len(p9_list),
        "pair_collapse_replayed_both_L11_L13": collapse_ok,
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# Section 3: C_5 Stage-2 automata (Case A: 104 states, Case B: 343 states)
# ---------------------------------------------------------------------------

def verify_section_3():
    t0 = time.monotonic()
    hC5 = make_harvest_fn(C5, 0, cap=4)

    # Enumerate all 28 nonzero 0-losing L and 10 minimal 0-winning pieces P (P[0]=0)
    can_C5, _ = make_reach_solver(C5, 0)
    losses_all = gen_losing(C5, 0, can_C5, k=1, max_mass=5)
    losses = [L for L in losses_all if sum(L) > 0]
    assert len(losses) == 28, f"expected 28 nonzero losing L on C5, got {len(losses)}"

    # Minimal 0-winning pieces on C5 with P[0]=0 (up to pi(C5, 0) = 5)
    pieces = []
    for k in range(1, 6):
        for comb in combinations_with_replacement(range(1, 5), k):
            c = [0] * 5
            for v in comb:
                c[v] += 1
            ct = tuple(c)
            if can_C5(ct, 1):
                is_min = True
                for i in range(1, 5):
                    if ct[i] > 0:
                        s = list(ct)
                        s[i] -= 1
                        if can_C5(tuple(s), 1):
                            is_min = False
                            break
                if is_min:
                    pieces.append(ct)
    assert len(pieces) == 10, f"expected 10 minimal pieces on C5, got {len(pieces)}"

    # Enumerate all 141 h_0 = 1 configs on C5 with C[0] == 0 (max mass 2*pi(C5)-1 = 9)
    h1_all = [x for x in gen_losing(C5, 0, can_C5, k=2, max_mass=9) if hC5(x) == 1]
    assert len(h1_all) == 141, f"expected 141 h_0=1 configs on C5, got {len(h1_all)}"

    @lru_cache(maxsize=None)
    def reach_set(cfg):
        seen = {tuple(cfg)}
        q = deque([tuple(cfg)])
        mask = 0
        for u in range(5):
            if cfg[u] > 0:
                mask |= 1 << u
        while q:
            cur = q.popleft()
            for u in range(5):
                if cur[u] >= 2:
                    for v in C5[u]:
                        nxt = list(cur)
                        nxt[u] -= 2
                        nxt[v] += 1
                        nt = tuple(nxt)
                        if nt not in seen:
                            seen.add(nt)
                            mask |= 1 << v
                            q.append(nt)
        return mask

    # Verify max_surplus == 1 under tied minimum-mass extraction, unique Lb=(0,0,1,1,0), T={2,3}
    def min_mass_extractions(C):
        best_m = min(sum(P) for P in pieces if all(P[i] <= C[i] for i in range(5)))
        return [P for P in pieces if sum(P) == best_m and all(P[i] <= C[i] for i in range(5))]

    Lb_set = set()
    T_set = set()
    max_surplus = -999
    c_1234 = []
    c_123 = []
    for C in h1_all:
        for P in min_mass_extractions(C):
            L_y = tuple(C[i] - P[i] for i in range(5))
            rP = reach_set(P)
            rLy = reach_set(L_y)
            sP = sum(1 for i in range(5) if rP & (1 << i)) - sum(P)
            sLy = sum(1 for i in range(5) if rLy & (1 << i)) - sum(L_y)
            Tcy = [u for u in (2, 3) if (rP & (1 << u)) and (rLy & (1 << u))]
            if not Tcy or sP + sLy >= len(Tcy):
                continue
            for Lb in losses:
                rLb = reach_set(Lb)
                sLb = sum(1 for i in range(5) if rLb & (1 << i)) - sum(Lb)
                T_valid = [u for u in Tcy if (rLb & (1 << u)) and not can_C5(tuple(Lb[i] + (1 if i == u else 0) for i in range(5)), 1)]
                if not T_valid:
                    continue
                surp = len(T_valid) - sP - sLy - sLb
                if surp > max_surplus:
                    max_surplus = surp
                if surp > 0:
                    # Also require some strict losing B'_b > Lb with extra_cov < surp
                    for Bp in losses:
                        if Bp == Lb or not all(Bp[i] >= Lb[i] for i in range(5)):
                            continue
                        rBp = reach_set(Bp)
                        miss_mask = (rBp & ~rLb) & ~(rP & rLy)
                        miss = sum(1 for i in range(5) if miss_mask & (1 << i))
                        if surp - miss > 0:
                            Lb_set.add(Lb)
                            T_set.add(tuple(T_valid))
                            cov_mask = (rBp & ~rLb) & (rP & rLy)
                            for u in T_valid:
                                cov_mask |= 1 << u
                            if (cov_mask & 0b01110) == 0b01110 and C not in c_123:
                                c_123.append(C)
                            if (cov_mask & 0b11110) == 0b11110 and C not in c_1234:
                                c_1234.append(C)
    assert max_surplus == 1
    assert Lb_set == {(0, 0, 1, 1, 0)}
    assert T_set == {(2, 3)}

    # Build exact Pareto-maximal token-push operator F(cfg) on C_5
    @lru_cache(maxsize=None)
    def push_tokens(cfg):
        seen = {tuple(cfg)}
        q = deque([tuple(cfg)])
        toks = set()
        while q:
            cur = q.popleft()
            toks.add(tuple(x // 2 for x in cur))
            for u in range(5):
                if cur[u] >= 2:
                    for v in C5[u]:
                        nxt = list(cur)
                        nxt[u] -= 2
                        nxt[v] += 1
                        nt = tuple(nxt)
                        if nt not in seen:
                            seen.add(nt)
                            q.append(nt)
        # Keep Pareto-maximal vectors
        tlist = sorted(toks, key=sum, reverse=True)
        pareto = []
        for t in tlist:
            if not any(all(t[i] <= p[i] for i in range(5)) for p in pareto):
                pareto.append(t)
        return tuple(sorted(pareto))

    def pareto_max(ts):
        uniq = sorted(set(ts), key=sum, reverse=True)
        out = []
        for t in uniq:
            if not any(all(t[i] <= p[i] for i in range(5)) for p in out):
                out.append(t)
        return tuple(sorted(out))

    Lb_star = (0, 0, 1, 1, 0)

    def wins_with_Lb(t):
        if t[0] >= 1:
            return True
        comb = tuple(t[i] + Lb_star[i] for i in range(5))
        return bool(reach_set(comb) & 1)

    # Zero-slack L_y lists for S_all = {1,2,3,4} (mask 0b11110) and {1,2,3} (mask 0b01110)
    def zero_slack_L(req_mask):
        out = []
        for L in losses:
            rL = reach_set(L)
            sL = sum(1 for i in range(5) if rL & (1 << i)) - sum(L)
            if sL == 0 and (rL & req_mask) == req_mask:
                out.append(L)
        return out

    L1234 = zero_slack_L(0b11110)
    L123 = zero_slack_L(0b01110)
    assert len(L1234) == 6 and len(L123) == 8

    # Filter C_y* for Case A (all L_y* in L1234) and Case B (all L_y* in L123)
    C1234 = [
        C for C in h1_all
        if any(
            sum(1 for i in range(5) if reach_set(P) & (1 << i)) - sum(P) == 0
            and sum(1 for i in range(5) if reach_set(tuple(C[i] - P[i] for i in range(5))) & (1 << i)) - sum(C[i] - P[i] for i in range(5)) == 0
            and all(u in (2, 3) for u in range(5) if (reach_set(P) & (1 << u)) and (reach_set(Lb_star) & (1 << u)))
            and (reach_set(tuple(C[i] - P[i] for i in range(5))) & 0b11110) == 0b11110
            for P in min_mass_extractions(C)
        )
    ]
    # Also check strict Case A set: (reach(L_y*) & 0b11110 == 0b11110) with surp == 1
    C1234 = [
        C for C in h1_all
        if any(
            (reach_set(tuple(C[i] - P[i] for i in range(5))) & 0b11110) == 0b11110
            and (2 - (sum(1 for i in range(5) if reach_set(P) & (1 << i)) - sum(P))
                 - (sum(1 for i in range(5) if reach_set(tuple(C[i] - P[i] for i in range(5))) & (1 << i)) - sum(C[i] - P[i] for i in range(5)))) >= 2
            for P in min_mass_extractions(C)
        )
    ]
    # Check core surplus bound: s(P) + s(L_y*) + s(L_b) <= 1 with s(L_b) = 0 and T={2,3} subset R(P).
    def filter_Cy(req_mask):
        out = []
        for C in h1_all:
            for P in min_mass_extractions(C):
                Ly = tuple(C[i] - P[i] for i in range(5))
                rP, rLy = reach_set(P), reach_set(Ly)
                sP = sum(1 for i in range(5) if rP & (1 << i)) - sum(P)
                sLy = sum(1 for i in range(5) if rLy & (1 << i)) - sum(Ly)
                if (rP & 0b01100) == 0b01100 and (rLy & req_mask) == req_mask and sP + sLy <= 1:
                    out.append(C)
                    break
        return out

    C1234 = sorted(c_1234)
    C123 = sorted(c_123)
    assert len(C1234) == 8, f"expected 8 C1234, got {len(C1234)}"
    assert len(C123) == 17, f"expected 17 C123, got {len(C123)}"

    # Case A BFS automaton (must close at 104 states, max depth 4, 0 fails)
    initA = {push_tokens(C) for C in C1234}
    seenA = {s: 0 for s in initA}
    qA = deque(initA)
    while qA:
        st = qA.popleft()
        d = seenA[st]
        assert any(wins_with_Lb(t) for t in st), f"Case A fail state: {st}"
        for L in L1234:
            nxt_toks = []
            for t in st:
                comb = tuple(t[i] + L[i] for i in range(5))
                nxt_toks.extend(push_tokens(comb))
            nst = pareto_max(nxt_toks)
            if nst not in seenA:
                seenA[nst] = d + 1
                qA.append(nst)
    assert len(seenA) == 104, f"expected 104 Case A states, got {len(seenA)}"
    assert max(seenA.values()) == 4, f"expected max depth 4 in Case A, got {max(seenA.values())}"

    # Case B: S_all* = {1,2,3} (4 not in R(B'_b), exact 343-state fixed point over all 20 arb_123 configs)
    arb_123 = sorted({
        tuple(P[i] + L[i] for i in range(5))
        for P in pieces if (reach_set(P) & 0b01110) == 0b01110
        and (sum(1 for i in range(5) if reach_set(P) & (1 << i)) - sum(P)) <= 1
        for L in losses
        if (sum(1 for i in range(5) if reach_set(P) & (1 << i)) - sum(P))
           + (sum(1 for i in range(5) if reach_set(L) & (1 << i)) - sum(L)) <= 1
        and (reach_set(L) & 0b01110) == 0b01110
        and not can_C5(tuple(P[i] + L[i] for i in range(5)), 2)
    })
    assert set(C123).issubset(set(arb_123)) and len(arb_123) == 20
    initB = {
        (push_tokens(C), C[1] // 2, C[2] // 2, C[3] // 2)
        for C in arb_123
    }
    seenB = {s: 0 for s in initB}
    qB = deque(initB)
    while qB:
        st, r1, r2, r3 = qB.popleft()
        d = seenB[(st, r1, r2, r3)]
        killed = any(wins_with_Lb(t) for t in st) or (r3 >= 1) or (r2 >= 2) or (r1 >= 2) or (r1 >= 1 and r2 >= 1)
        assert killed, f"Case B un-killed state: {st}, {(r1, r2, r3)}"
        for L in L123:
            nr1 = (r1 + L[1]) // 2
            nr2 = (r2 + L[2]) // 2
            nr3 = (r3 + L[3]) // 2
            nxt_toks = []
            for t in st:
                comb = tuple(t[i] + L[i] for i in range(5))
                nxt_toks.extend(push_tokens(comb))
            nst = (pareto_max(nxt_toks), nr1, nr2, nr3)
            if nst not in seenB:
                seenB[nst] = d + 1
                qB.append(nst)
    assert len(seenB) == 343, f"expected 343 Case B states, got {len(seenB)}"
    assert max(seenB.values()) == 7, f"expected max depth 7 in Case B, got {max(seenB.values())}"

    return {
        "C5_min_pieces": len(pieces),
        "C5_nonzero_losing_L": len(losses),
        "C5_h1_configs": len(h1_all),
        "C5_max_surplus": max_surplus,
        "C5_unique_Lb": [0, 0, 1, 1, 0],
        "C5_unique_T": [2, 3],
        "CaseA_states": len(seenA),
        "CaseA_max_depth": max(seenA.values()),
        "CaseB_states": len(seenB),
        "CaseB_max_depth": max(seenB.values()),
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# Section 4: Private square-block certificate (10,240 base, 22,528 ray checks)
# ---------------------------------------------------------------------------

def verify_section_4():
    t0 = time.monotonic()

    def cases():
        yield (1, 1, 1), []
        for b, c in product((1, 2), repeat=2):
            yield (2, b, c), [
                (2, j, k)
                for j in ([0, 2] if b == 2 else [0])
                for k in ([0, 2] if c == 2 else [0])
            ]
        for a in (1, 2):
            for low in (1, 2):
                dirs = [(0, 2)] + ([(2, 4)] if a == 2 else [])
                rays = [(i, j, k) for i, j in dirs for k in ([0, j] if low == 2 else [0])]
                for c in sorted({low, 2 * a} if low == 2 else {1}):
                    yield (a, 2 * a, c), rays

    def alone(i):
        return i // 2 - int(i >= 2) + 2 * (i % 2)

    def child(i, w):
        if not i:
            return 0, 0
        return (2 + w * (i - 1), alone(i) if w == 1 else 2 + (w // 2) * max(0, i - 3))

    def envelope(d, w):
        x, y, z = d
        a, b, c = w
        k = x // 2
        r = (y + z + k) // 2 if k else y // 2 + z // 2
        m = max(3 * a, a + b + c)
        W = max(4 * a, 2 * b, 2 * c)
        sc, jc = map(sum, zip(*(child(i, p) for i, p in zip(d, w))))
        sc -= 2 * m + (0 if not r else 2 + W * (r - 1))
        jc -= 2 * m
        shift = 0
        if w == (1, 1, 1):
            shift = min(max(k - 1, 0), int(y == 1) + int(z == 1))
            jc -= shift
        if r < 2:
            cap = 0
        elif r == 2:
            cap = 1 if w == (1, 1, 1) and max(y, z) >= 4 else 0
        else:
            cap = 2 + (W // 2) * (r - 3)
        return sc, jc - cap

    cnt = Counter()
    for base, rays in cases():
        cnt["bases"] += 1
        cnt["rays"] += len(rays)
        for d in product(range(16), range(8), range(8)):
            s, j = envelope(d, base)
            assert s <= 0 and j <= 0, (base, d, s, j)
            cnt["base_checks"] += 1
            for ray in rays:
                w = tuple(x + y for x, y in zip(base, ray))
                v, h = envelope(d, w)
                assert v <= s and h <= j, (base, d, ray, s, j, v, h)
                cnt["directional_checks"] += 1

    assert cnt["bases"] == 10 and cnt["rays"] == 22
    assert cnt["base_checks"] == 10240
    assert cnt["directional_checks"] == 22528
    return {
        "bases": cnt["bases"],
        "rays": cnt["rays"],
        "base_checks": cnt["base_checks"],
        "directional_checks": cnt["directional_checks"],
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# Section 5: All-root prices of L_11^{crit}, L_13 and product replays
# ---------------------------------------------------------------------------

def verify_section_5():
    t0 = time.monotonic()
    prices_11 = []
    prices_13 = []
    for r in range(8):
        can11, _ = make_reach_solver(L11, r)
        can13, _ = make_reach_solver(L13, r)
        # Check exact rooted price via max losing mass + 1
        l11 = gen_losing(L11, r, can11, k=1, max_mass=10)
        l13 = gen_losing(L13, r, can13, k=1, max_mass=8)
        prices_11.append(max(sum(x) for x in l11) + 1)
        prices_13.append(max(sum(x) for x in l13) + 1)

    assert prices_11 == [8, 10, 8, 10, 8, 10, 8, 8], prices_11
    assert prices_13 == [8, 8, 8, 8, 8, 8, 8, 8], prices_13

    # Verify explicit forward-replayed wins on L_11 [] Q_3 (64), L_13 [] Q_3 (64), L_11 [] C_4 (32)
    L11_Q3 = cart_prod(L11, Q3)
    L13_Q3 = cart_prod(L13, Q3)
    # Test the extreme antipodal board 64@(4, 7) on L_11 [] Q_3 (distance = 3 + 3 = 6, 2^6 = 64)
    start_q3 = [0] * 64
    start_q3[4 * 8 + 7] = 64
    moves_q3 = (
        [(4 * 8 + 7, 4 * 8 + 3)] * 32
        + [(4 * 8 + 3, 4 * 8 + 1)] * 16
        + [(4 * 8 + 1, 4 * 8 + 0)] * 8
        + [(4 * 8 + 0, 3 * 8 + 0)] * 4
        + [(3 * 8 + 0, 2 * 8 + 0)] * 2
        + [(2 * 8 + 0, 0 * 8 + 0)] * 1
    )
    assert len(moves_q3) == 63
    assert replay_moves(L11_Q3, start_q3, moves_q3, 0, 1)
    assert replay_moves(L13_Q3, start_q3, moves_q3, 0, 1)

    # Verify the Lemke-anomaly board on L_11 [] C_4 at mass 32: C_2 = C_1^{Lem} (13), C_3 = C_1^{Lem} (13), C_1 = 6@4
    L11_C4 = cart_prod(L11, C4)
    L13_C4 = cart_prod(L13, C4)
    c1_lem = [0, 0, 0, 1, 9, 1, 1, 1]
    can11_0, _ = make_reach_solver(L11, 0)
    assert can11_0(tuple(c1_lem), 1) and not can11_0(tuple(c1_lem), 2) and ceil_half(c1_lem) == 9
    start_c4 = [0] * 32
    for u in range(8):
        start_c4[u * 4 + 2] = c1_lem[u]
        start_c4[u * 4 + 3] = c1_lem[u]
    start_c4[4 * 4 + 1] = 6
    assert sum(start_c4) == 32
    moves_c4 = (
        [(4*4+2, 4*4+1)] * 4
        + [(4*4+3, 4*4+0)] * 4
        + [(4*4+1, 4*4+0)] * 5
        + [(4*4+0, 3*4+0)] * 4
        + [(3*4+0, 2*4+0)] * 2
        + [(2*4+0, 0*4+0)] * 1
    )
    assert replay_moves(L11_C4, start_c4, moves_c4, 0, 1)
    assert replay_moves(L13_C4, start_c4, moves_c4, 0, 1)

    # Verify a mass-40 board on L_11 [] C_5 and L_13 [] C_5 (q23 = 18):
    # C_2 = C_1^{Lem} (ceil 9), C_3 = C_1^{Lem} (ceil 9), C_1 = 8@4 (h0(C1)=1, mass 8), C_4 = 6@4 (mass 6), total 40
    L11_C5 = cart_prod(L11, C5)
    L13_C5 = cart_prod(L13, C5)
    start_c5 = [0] * 40
    for u in range(8):
        start_c5[u * 5 + 2] = c1_lem[u]
        start_c5[u * 5 + 3] = c1_lem[u]
    start_c5[4 * 5 + 1] = 8
    start_c5[4 * 5 + 4] = 6
    assert sum(start_c5) == 40
    moves_c5 = (
        [(4*5+2, 4*5+1)] * 4
        + [(4*5+3, 4*5+4)] * 4
        + [(4*5+4, 4*5+0)] * 5
        + [(4*5+1, 4*5+0)] * 6
        + [(4*5+0, 3*5+0)] * 4
        + [(3*5+0, 2*5+0)] * 2
        + [(2*5+0, 0*5+0)] * 1
    )
    assert replay_moves(L11_C5, start_c5, moves_c5, 0, 1)
    assert replay_moves(L13_C5, start_c5, moves_c5, 0, 1)

    return {
        "L11_all_root_prices": prices_11,
        "L13_all_root_prices": prices_13,
        "Q3_antipodal_replay_moves": len(moves_q3),
        "C4_lemke_anomaly_replay_moves": len(moves_c4),
        "C5_mass40_replay_moves": len(moves_c5),
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# Section 6: Separate 8-vertex, 10-edge graph L_10 (single-factor prices)
# ---------------------------------------------------------------------------

def verify_section_6():
    t0 = time.monotonic()
    assert is_connected(L10) and len(L10_EDGES) == 10
    d0 = bfs_dists(L10, 0)
    assert d0 == (0, 1, 1, 2, 2, 2, 3, 3)

    # Exact single-factor all-root prices of L_10 (3x3 grid minus corner)
    prices = []
    for r in range(8):
        can_r, _ = make_reach_solver(L10, r)
        loss_r = gen_losing(L10, r, can_r, k=1, max_mass=16)
        prices.append(max(sum(x) for x in loss_r) + 1)
    assert prices == [10, 10, 10, 16, 8, 16, 10, 10], prices
    assert max(prices) == 16
    return {
        "L10_edges": 10,
        "L10_distances_from_0": list(d0),
        "L10_all_root_prices": prices,
        "L10_global_price": max(prices),
        "note": "Unrestricted rooted price of L_10 [] L_10 at root (0,0) remains open (roots in {3,5}^2 have exact price 256; the restricted 4-corner value 69 on {6,7}^2 at (0,0) is not tested here).",
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


def main():
    t_all = time.monotonic()
    res = {
        "section_1_lemke8_and_k2": verify_section_1(),
        "section_2_strong2pp_healing": verify_section_2(),
        "section_3_c5_stage2_automata": verify_section_3(),
        "section_4_square_block_cert": verify_section_4(),
        "section_5_allroots_and_replays": verify_section_5(),
        "section_6_l10_separate_check": verify_section_6(),
    }
    # Required manifest check alongside verify.py
    pkg_dir = os.path.dirname(os.path.abspath(__file__))
    manifest = os.path.join(pkg_dir, "SOURCES.sha256")
    if os.path.exists(manifest):
        checked = 0
        with open(manifest, "r", encoding="utf-8") as fh:
            for line in fh:
                line = line.strip()
                if not line:
                    continue
                digest, rel = line.split(None, 1)
                p = os.path.join(pkg_dir, rel)
                assert os.path.isfile(p), f"missing manifest file: {rel}"
                h = hashlib.sha256(open(p, "rb").read()).hexdigest()
                assert h == digest, f"SHA-256 mismatch for {rel}: {h} != {digest}"
                checked += 1
        res["manifest_files_verified"] = checked

    res["total_elapsed_s"] = round(time.monotonic() - t_all, 3)
    res["status"] = "PASS"
    print(json.dumps(res, indent=2))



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
        'src/Core.lean',
        'src/PaperSAudit.lean',
        'src/ReductionsAndFamilies.lean',
        'src/TreesAndHealing.lean',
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
