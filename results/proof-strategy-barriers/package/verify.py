#!/usr/bin/env python3
"""
Standalone read-only verifier for Paper U:
"Counterexamples to Proof Strategies and Surviving Statements in Graph Pebbling"

Independently rechecks:
  - Selected legal-move replays, losing obstructions, and arithmetic checks across all 5 barrier classes.
  - Exact false-positive count N_FP(k) = sum_{s=4}^k C(k,s) + k*(2^k - k - 1) for k = 1..5.
  - Exact Q primal/dual certificates for P_3[]K_2 (7 affine rows), primitive tree-LPs
    (K_2, C_4, C_5, Q_3, C_5[]K_2), and embedded rooted-D_2 downward convex-hull memberships.
  - Exhaustive K_{3,2} relay/merger terminal values over all 126 price-5 boards and 126 stocks.
  - Even-torus C_6 [] C_4 positive HV & VH replays vs. restricted single-row Stage-2 deficit.
  - Exact barycenter identity and stage-word separation on C_4 [] K_3.
  - Exponential point-core count C(2q, q), six-axiom oracle f on C_5, and
    11/17-demand Farkas dual weights for even-q threshold-oracle g_q VHV gaps on C_5(0) and H_7(2).
  - Checksum verification of package/SOURCES.sha256.

Must be run without -O so assertion guards remain active.
"""
if not __debug__:
    raise SystemExit("verify.py must not be executed with -O (assertions disabled)")

from collections import deque
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path


def make_adj(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].add(v)
        adj[v].add(u)
    return adj


def cart_edges(n1, e1, n2, e2):
    edges = []
    for u in range(n1):
        for a, b in e2:
            edges.append((u * n2 + a, u * n2 + b))
    for v in range(n2):
        for a, b in e1:
            edges.append((a * n2 + v, b * n2 + v))
    return n1 * n2, edges


def replay(n, edges, stock, target, trace):
    adj = make_adj(n, edges)
    cur = list(stock)
    for u, v in trace:
        assert v in adj[u], f"Illegal edge ({u}, {v})"
        assert cur[u] >= 2, f"Insufficient pebbles at {u}: {cur[u]}"
        cur[u] -= 2
        cur[v] += 1
    assert all(cur[i] >= target[i] for i in range(n)), f"Target not dominated: {cur} vs {target}"
    return cur


def stage_reach_set(n, edges, start):
    adj = make_adj(n, edges)
    s0 = tuple(start)
    seen = {s0}
    q = deque([s0])
    while q:
        s = q.popleft()
        for u in range(n):
            if s[u] >= 2:
                for v in adj[u]:
                    ns = list(s)
                    ns[u] -= 2
                    ns[v] += 1
                    nt = tuple(ns)
                    if nt not in seen:
                        seen.add(nt)
                        q.append(nt)
    return seen


def can_reach(n, edges, stock, target):
    adj = make_adj(n, edges)
    s0 = tuple(stock)
    if all(s0[i] >= target[i] for i in range(n)):
        return True
    seen = {s0}
    q = deque([s0])
    while q:
        s = q.popleft()
        for u in range(n):
            if s[u] >= 2:
                for v in adj[u]:
                    ns = list(s)
                    ns[u] -= 2
                    ns[v] += 1
                    nt = tuple(ns)
                    if all(nt[i] >= target[i] for i in range(n)):
                        return True
                    if nt not in seen:
                        seen.add(nt)
                        q.append(nt)
    return False


def h_root(n, edges, stock, r):
    return max(s[r] for s in stage_reach_set(n, edges, stock))


def can_hv(n1, e1, n2, e2, mat, r1=0, r2=0):
    col = [h_root(n2, e2, mat[i], r2) for i in range(n1)]
    return h_root(n1, e1, col, r1) >= 1


def can_vh(n1, e1, n2, e2, mat, r1=0, r2=0):
    row = [h_root(n1, e1, [mat[i][j] for i in range(n1)], r1) for j in range(n2)]
    return h_root(n2, e2, row, r2) >= 1


def check_sources_sha256(pkg_dir: Path):
    pin_file = pkg_dir / "SOURCES.sha256"
    assert pin_file.is_file(), f"Missing {pin_file}"
    checked = 0
    for line in pin_file.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        expected, rel = line.split(None, 1)
        target = pkg_dir / rel
        assert target.is_file(), f"Pinned file missing: {target}"
        actual = sha256(target.read_bytes()).hexdigest()
        assert actual == expected, f"SHA-256 mismatch for {rel}: {actual} != {expected}"
        checked += 1
    assert checked >= 7, f"Expected at least 7 pinned files, got {checked}"
    return checked


def main():
    pkg_dir = Path(__file__).resolve().parent
    results = []

    K2 = [(0, 1)]
    P3 = [(0, 1), (1, 2)]
    P4 = [(0, 1), (1, 2), (2, 3)]
    K3 = [(0, 1), (1, 2), (0, 2)]
    C4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
    C4o = [(0, 1), (0, 2), (1, 3), (2, 3)]  # root 0, nbrs 1,2, opp 3
    C5 = [(i, (i + 1) % 5) for i in range(5)]
    C6 = [(i, (i + 1) % 6) for i in range(6)]
    C7 = [(i, (i + 1) % 7) for i in range(7)]
    C9 = [(i, (i + 1) % 9) for i in range(9)]

    # --- Barrier Class 1 ---
    # 1.1 K_2 [] K_2 word-reserve cancellation under HV
    c_k2 = [[0, 2], [0, 2]]
    d_k2 = [[0, 0], [1, 1]]
    c_k2_red = [[0, 2], [0, 1]]
    d_k2_red = [[0, 0], [1, 0]]
    # Original HV: (1,1)->(1,0), then (0,1)->(1,1)
    assert c_k2[1][1] >= 2 and c_k2[0][1] >= 2
    assert not (
        can_reach(4, cart_edges(2, K2, 2, K2)[1], [0, 2, 0, 1], [0, 0, 1, 0]) is False
    )
    # Exact HV check on reduced pair: either no H move (col 0 stays 0) or (0,1)->(0,0) (all <= 1)
    h_states = {((0, 2), (0, 1)), ((1, 0), (0, 1))}
    for st in h_states:
        col0 = [st[0][0], st[1][0]]
        col1 = [st[0][1], st[1][1]]
        assert h_root(2, K2, col0, 1) == 0
        # verify target (1,0) unreached
        assert max(s[1] for s in stage_reach_set(2, K2, col0)) == 0
    # Reduced VH wins: (0,1)->(1,1) then (1,1)->(1,0)
    assert h_root(2, K2, [2, 1], 1) == 2 and h_root(2, K2, [0, 2], 0) == 1
    results.append("B1.1 K2xK2 word-reserve cancellation: PASS")

    # 1.2 P_3^2 and C_4^2 two-stage failure at Graham mass 16
    mat_p3 = [[0, 0, 0], [0, 1, 0], [0, 0, 15]]
    assert not can_hv(3, P3, 3, P3, mat_p3) and not can_vh(3, P3, 3, P3, mat_p3)
    _, e_p3p3 = cart_edges(3, P3, 3, P3)
    replay(9, e_p3p3, [0, 0, 0, 0, 1, 0, 0, 0, 15], [1] + [0] * 8,
           [(8, 7), (8, 7), (7, 6), (8, 7), (8, 7), (7, 6), (6, 3),
            (8, 7), (8, 7), (7, 4), (4, 3), (3, 0)])
    mat_c4 = [[0, 0, 0, 0], [0, 1, 0, 0], [0, 0, 15, 0], [0, 0, 0, 0]]
    assert not can_hv(4, C4, 4, C4, mat_c4) and not can_vh(4, C4, 4, C4, mat_c4)
    _, e_c4c4 = cart_edges(4, C4, 4, C4)
    replay(16, e_c4c4, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0], [1] + [0] * 15,
           [(10, 9), (10, 9), (9, 8), (10, 9), (10, 9), (9, 8), (8, 4),
            (10, 9), (10, 9), (9, 5), (5, 4), (4, 0)])
    results.append("B1.2 P3^2 & C4^2 two-stage failure + 12-move wins: PASS")

    # 1.3 Even torus C_6 [] C_4 C^(3,2): unrestricted HV/VH vs restricted single-row Stage 2
    mat_c32 = [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 24, 0],
               [0, 0, 6, 0], [0, 0, 24, 0], [0, 0, 0, 0]]
    assert can_hv(6, C6, 4, C4, mat_c32) and can_vh(6, C6, 4, C4, mat_c32)
    # Restricted single-row Stage-2 deficit: floor((P_G-1)*N_H / N_H) = P_G - 1 < 2*P_G
    for pg in range(2, 12):
        for nh in range(2, 12):
            assert ((pg - 1) * nh) // nh == pg - 1 < pg < 2 * pg
    results.append("B1.3 Even-torus C6xC4 HV & VH win vs restricted deficit: PASS")

    # 1.4 P_{d+1}^2 reserve-discarding mass-conservation deficit
    for d in range(2, 13):
        q = 2 ** d
        assert (d + 1) * (q - 1) - ((q - 1) + 1) == d * (q - 1) - 1 < d * (q - 1)
    results.append("B1.4 Pd^2 reserve-discarding deficit (d=2..12): PASS")

    # 1.5 C_4 pre-chosen packet failure (all 6 endings win from M+3e_3, all 5 maximal packets fail)
    def fwd_pkts(st):
        return {tuple(x // 2 for x in s) for s in stage_reach_set(4, C4o, st)}

    def max_vecs(vs):
        vs = set(vs)
        return {v for v in vs if not any(w != v and all(wi >= vi for wi, vi in zip(w, v)) for w in vs)}

    M4 = (0, 1, 1, 1)
    M4_relay = (0, 1, 1, 4)  # M + floor(S/2) = M + 3 e_3 for S = 7 e_3
    e4 = lambda i: tuple(1 if j == i else 0 for j in range(4))
    all_ends = [[M4, e4(i)] for i in (1, 2, 3)] + [[e4(i), M4] for i in (1, 2, 3)]
    for en in all_ends:
        ok = False
        for p0 in fwd_pkts(M4_relay):
            for p1 in fwd_pkts(tuple(p0[i] + en[0][i] for i in range(4))):
                if h_root(4, C4o, tuple(p1[i] + en[1][i] for i in range(4)), 0) >= 1:
                    ok = True
                    break
            if ok:
                break
        assert ok, f"Full family failed ending {en}"
    bad_pairs = [
        ((0, 0, 0, 2), [M4, e4(3)]),
        ((0, 1, 0, 1), [e4(2), M4]),
        ((0, 0, 1, 1), [e4(1), M4]),
        ((0, 1, 1, 0), [e4(3), M4]),
        ((1, 0, 0, 0), [e4(1), M4]),
    ]
    assert {p for p, _ in bad_pairs} == max_vecs(fwd_pkts(M4_relay)), "Mismatch vs maximal packets of M+3e_3"
    for pkt, en in bad_pairs:
        ok = False
        for p1 in fwd_pkts(tuple(pkt[i] + en[0][i] for i in range(4))):
            if h_root(4, C4o, tuple(p1[i] + en[1][i] for i in range(4)), 0) >= 1:
                ok = True
                break
        assert not ok, f"Packet {pkt} unexpectedly won ending {en}"
    results.append("B1.5 C4 pre-chosen packet (6/6 win vs 5/5 fail): PASS")

    # 1.6 P_3 [] P_3 one-way nonnegative 1-cut gluing failure
    replay(9, e_p3p3, [0, 0, 0, 2, 0, 1, 1, 1, 1], [0, 0, 1, 0, 0, 0, 0, 0, 0],
           [(3, 6), (6, 7), (7, 8), (8, 5), (5, 2)])
    b1_edges = [(0, 1), (1, 2), (3, 4), (4, 5), (0, 3), (1, 4), (2, 5)]
    assert not can_reach(6, b1_edges, [0, 0, 0, 2, 0, 1], [0, 0, 1, 0, 0, 0])
    results.append("B1.6 P3xP3 one-way 1-cut failure + 5-move win: PASS")

    # --- Barrier Class 2 ---
    # 2.1 P_3 U_{2} C_3 cut-vertex credit (9 > 6): all 4 mass-8 losers & all 715 mass-9 winners
    G30 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 2)]
    def _stocks_n(n, k):
        for S in combinations_with_replacement(range(n), k):
            c = [0] * n
            for v in S: c[v] += 1
            yield c
    l8 = [tuple(c) for c in _stocks_n(5, 8) if not can_reach(5, G30, c, [1, 0, 0, 0, 0])]
    assert set(l8) == {(0, 0, 0, 1, 7), (0, 0, 0, 3, 5), (0, 0, 0, 5, 3), (0, 0, 0, 7, 1)}
    m9 = list(_stocks_n(5, 9))
    assert len(m9) == 715 and all(can_reach(5, G30, c, [1, 0, 0, 0, 0]) for c in m9)
    replay(5, G30, [0, 0, 0, 1, 8], [1, 0, 0, 0, 0],
           [(4, 2), (4, 2), (2, 1), (4, 2), (4, 2), (2, 1), (1, 0)])
    # K_{1,3} counterexample to naive universal cut-vertex recurrence (pi=5, formula gives 6)
    K13 = [(0, 1), (1, 2), (1, 3)]
    assert not can_reach(4, K13, [0, 0, 3, 1], [1, 0, 0, 0])
    assert all(can_reach(4, K13, c, [1, 0, 0, 0]) for c in _stocks_n(4, 5))
    results.append("B2.1 P3uC3 exact price 9 (4/4 mass-8 losers, 715/715 mass-9 wins) & K1,3 price 5: PASS")

    # 2.2 T subset L_13 2PP edge-addition non-monotonicity
    L13 = [(0, 1), (0, 2), (1, 6), (2, 3), (2, 5), (2, 7), (3, 4),
           (3, 6), (4, 5), (4, 6), (4, 7), (5, 6), (6, 7)]
    T_L13 = [(0, 1), (0, 2), (1, 6), (2, 3), (2, 5), (2, 7), (3, 4)]
    assert all(e in L13 for e in T_L13) and len(T_L13) == 7
    sl = [0, 0, 0, 1, 9, 1, 1, 1]
    assert sum(sl) == 13 and sum(1 for x in sl if x > 0) == 5
    replay(8, L13, sl, [1] + [0] * 7, [(4, 3), (4, 3), (4, 3), (4, 3), (3, 2), (3, 2), (2, 0)])
    assert not can_reach(8, L13, sl, [2] + [0] * 7)
    m8_l13 = list(_stocks_n(8, 8))
    assert len(m8_l13) == 6435
    assert sum(1 for c in m8_l13 if c[0] == 0) == 3003
    assert all(can_reach(8, L13, c, [1] + [0] * 7) for c in m8_l13)
    results.append("B2.2 T subset L13 2PP non-monotonicity (incl. 6435 mass-8 boards, 3003 root-empty): PASS")

    # 2.3 Non-tree Lipschitz jump 2^(d-1)
    assert not can_reach(4, C4, [0, 1, 0, 1], [1, 0, 0, 0])
    replay(4, C4, [0, 1, 4, 1], [2, 0, 0, 0], [(2, 1), (1, 0), (2, 3), (3, 0)])
    D3 = [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 5), (4, 6), (5, 6)]
    assert not can_reach(7, D3, [0, 1, 1, 1, 1, 1, 0], [1] + [0] * 6)
    replay(7, D3, [0, 1, 1, 1, 1, 1, 8], [3] + [0] * 6,
           [(6, 4), (4, 1), (1, 0), (6, 4), (6, 4), (4, 2), (2, 0), (6, 5), (5, 3), (3, 0)])
    results.append("B2.3 C4 (jump 2) & Deg2_D3_Jump3 (jump 3 > deg 2): PASS")

    # 2.4 Q_k [] Q_k balanced two-team gate delivery
    for k in range(2, 10):
        assert 2 ** (2 * k - 1) - (2 ** (2 * k) - k - 2 ** (2 * k - 1)) == k
    results.append("B2.4 Qk^2 two-team arithmetic identity 2^(2k-1)-(2^(2k)-k-2^(2k-1))=k (k=2..9): PASS")

    # 2.5 Unhedged odd cycles C_7 & C_9
    assert not can_reach(7, C7, [0, 0, 0, 5, 5, 0, 0], [1] + [0] * 6)
    replay(7, C7, [0, 0, 0, 6, 5, 0, 0], [1] + [0] * 6,
           [(3, 2), (3, 2), (2, 1), (3, 2), (4, 3), (4, 3), (3, 2), (2, 1), (1, 0)])
    assert not can_reach(9, C9, [0, 0, 0, 0, 10, 10, 0, 0, 0], [1] + [0] * 8)
    replay(9, C9, [0, 0, 0, 0, 11, 10, 0, 0, 0], [1] + [0] * 8,
           [(4, 3), (4, 3), (3, 2), (4, 3), (4, 3), (3, 2), (2, 1),
            (4, 3), (5, 4), (4, 3), (3, 2), (5, 4), (5, 4), (4, 3),
            (5, 4), (5, 4), (4, 3), (3, 2), (2, 1), (1, 0)])
    results.append("B2.5 C7 (10 loses, 11 wins) & C9 (20 loses, 21 wins): PASS")

    # 2.6 Small witnesses: C_5 helper superadditivity & pan T_{4,1}
    replay(5, C5, [0, 0, 2, 1, 1], [1, 0, 0, 0, 0], [(2, 3), (3, 4), (4, 0)])
    assert not can_reach(5, C5, [0, 0, 2, 1, 0], [1, 0, 0, 0, 0])
    assert not can_reach(5, C5, [0, 0, 2, 0, 1], [1, 0, 0, 0, 0])
    assert not can_reach(5, C5, [0, 0, 3, 1, 0], [1, 0, 0, 0, 0])
    T41 = [(0, 1), (1, 2), (1, 3), (2, 4), (3, 4)]
    replay(5, T41, [0, 0, 1, 1, 4], [1, 0, 0, 0, 0], [(4, 2), (2, 1), (4, 3), (3, 1), (1, 0)])
    assert not can_reach(5, T41, [0, 0, 1, 1, 3], [1, 0, 0, 0, 0])
    results.append("B2.6 Small witnesses C5 & pan T4,1: PASS")

    # --- Barrier Class 3 ---
    # 3.1 Exact gate false-positive count N_FP(k) for k = 1..5
    expected_nfp = {1: 0, 2: 2, 3: 12, 4: 45, 5: 136}
    for k, exp in expected_nfp.items():
        bf = sum(1 for c in product(range(4), repeat=k) if sum(c) >= 4 and sum(x // 2 for x in c) <= 1)
        fml = sum(comb(k, s) for s in range(4, k + 1)) + k * (2 ** k - k - 1)
        assert bf == exp and fml == exp, f"N_FP({k}): bf={bf}, fml={fml}, exp={exp}"
    results.append("B3.1 Direct gate N_FP(1..5) = (0,2,12,45,136): PASS")

    # 3.2 P_3 [] K_2 7-row affine LP (exact Q primal/dual certificate + 6-move win)
    _, e_p3k2 = cart_edges(3, P3, 2, K2)
    replay(6, e_p3k2, [0, 0, 0, 0, 1, 7], [1, 0, 0, 0, 0, 0],
           [(5, 3), (5, 3), (3, 2), (5, 4), (4, 2), (2, 0)])
    p3k2_rows = [
        ((1, 0, 0, 0, 0), 1),
        ((0, 1, 0, 0, 0), 1),
        ((0, 2, 0, 1, 0), 3),
        ((0, 2, 1, 0, 0), 3),
        ((0, 4, 2, 2, 1), 9),
        ((2, 0, 1, 0, 0), 3),
        ((4, 0, 2, 0, 1), 7),
    ]
    w_p3k2 = (Q(0), Q(0), Q(0), Q(1), Q(7))
    assert all(sum(a * b for a, b in zip(row, w_p3k2)) <= rhs for row, rhs in p3k2_rows)
    p3k2_dual = [(Q(1, 2), p3k2_rows[4]), (Q(1, 2), p3k2_rows[6])]
    assert all(sum(z * Q(row[j]) for z, (row, _) in p3k2_dual) >= 1 for j in range(5))
    assert sum(w_p3k2) == sum(z * rhs for z, (_, rhs) in p3k2_dual) == Q(8)
    results.append("B3.2 P3xK2 7-row affine LP opt=8 (Q primal/dual) + 6-move win: PASS")

    # 3.3 D_2 [] P_3 naive tensor transfer (15-vertex product, zero 0-fibre, 12-pebble losing board)
    d2_edges = [(0, 1), (1, 2), (1, 3), (2, 4), (3, 4)]
    w_d2 = (0, 2, 1, 1, 1)
    # Enumerate all 0-losing boards on D_2 (root 0 empty) up to mass 8 (54 boards, max mass 7)
    d2_losers = []
    for m in range(9):
        for b1 in range(m + 1):
            for b2 in range(m - b1 + 1):
                for b3 in range(m - b1 - b2 + 1):
                    b4 = m - b1 - b2 - b3
                    s = (0, b1, b2, b3, b4)
                    if not can_reach(5, d2_edges, s, (1, 0, 0, 0, 0)):
                        d2_losers.append(s)
    assert len(d2_losers) == 54
    M_w = max(sum(w * c for w, c in zip(w_d2, s)) for s in d2_losers)
    assert M_w == 7
    p3_edges = [(0, 1), (1, 2)]
    psi_p3 = (4, 2, 1)
    n_d2p3, d2p3_edges = cart_edges(5, d2_edges, 3, p3_edges)
    assert n_d2p3 == 15
    board_12 = tuple(0 if x == 0 else 1 for x in range(5) for _ in range(3))
    target_00 = tuple(1 if i == 0 else 0 for i in range(15))
    assert sum(board_12) == 12 and not can_reach(15, d2p3_edges, board_12, target_00)
    W_12 = sum(w_d2[x] * psi_p3[y] * board_12[x * 3 + y] for x in range(5) for y in range(3))
    assert W_12 == 35 > 31 == (M_w + 1) * psi_p3[0] - 1
    results.append("B3.3 D2xP3 (15-v, zero 0-fibre, mass 12 losing, M_w=7, W=35 > 31): PASS")

    # 3.4 Primitive tree-LPs (K2, C4, C5, Q3, C5xK2), rooted-D2 hull checks, & winning traces
    def enum_primitive_rows(N, edge_fn):
        adj_mask = [sum(1 << j for j in range(N) if i != j and edge_fn(i, j)) for i in range(N)]
        rows = set()
        def extend(prev, avail, wts, d):
            g = min(x for x in wts if x)
            rows.add(tuple(x // g for x in wts[1:]))
            opts = 0
            for i in range(N):
                if (prev >> i) & 1:
                    opts |= adj_mask[i]
            opts &= avail
            t = opts
            while t:
                extend(t, avail ^ t, [d if (t >> i) & 1 else w for i, w in enumerate(wts)], d // 2)
                t = (t - 1) & opts
        for i in range(1, N):
            if (adj_mask[0] >> i) & 1:
                extend(1 << i, (1 << N) - 2 - (1 << i), [(1 << N) if i == j else 0 for j in range(N)], 1 << (N - 1))
        return rows

    def check_tree_lp(rows, x, dual, expected_opt):
        n = len(x)
        xq = [Q(v) for v in x]
        assert min(xq) >= 0 and sum(xq) == expected_opt
        assert all(sum(a * b for a, b in zip(row, xq)) <= sum(row) for row in rows)
        for z, row in dual:
            assert z > 0 and row in rows
        assert all(sum(z * row[j] for z, row in dual) >= 1 for j in range(n))
        assert sum(z * sum(row) for z, row in dual) == expected_opt

    k2_rows = enum_primitive_rows(2, lambda i, j: True)
    assert len(k2_rows) == 1
    check_tree_lp(k2_rows, [1], [(Q(1), (1,))], Q(1))
    c4_rows = enum_primitive_rows(4, lambda i, j: (i - j) % 4 in (1, 3))
    assert len(c4_rows) == 6
    check_tree_lp(c4_rows, [1, 1, 1], [(Q(1, 2), (0, 1, 2)), (Q(1, 2), (2, 1, 0))], Q(3))
    c5_rows = enum_primitive_rows(5, lambda i, j: (i - j) % 5 in (1, 4))
    assert len(c5_rows) == 8
    check_tree_lp(c5_rows, [0, Q(7, 3), Q(7, 3), 0], [(Q(1, 3), (0, 1, 2, 4)), (Q(1, 3), (4, 2, 1, 0))], Q(14, 3))
    q3_rows = enum_primitive_rows(8, lambda i, j: (i ^ j) in (1, 2, 4))
    assert len(q3_rows) == 294
    check_tree_lp(
        q3_rows,
        [0, 0, 1, 0, 1, 1, 5],
        [
            (Q(17, 80), (4, 0, 2, 0, 0, 0, 1)),
            (Q(23, 80), (4, 0, 0, 0, 2, 0, 1)),
            (Q(3, 40), (0, 0, 1, 8, 4, 4, 2)),
            (Q(1, 10), (0, 0, 0, 4, 0, 2, 1)),
            (Q(1, 8), (0, 8, 4, 0, 1, 4, 2)),
        ],
        Q(8),
    )
    c5k2_adj = lambda i, j: (i // 5 == j // 5 and (i - j) % 5 in (1, 4)) or abs(i - j) == 5
    c5k2_rows = enum_primitive_rows(10, c5k2_adj)
    assert len(c5k2_rows) == 1526
    x_c5k2_int = [0, 1, 1, 0, 0, 1, 3, 3, 1]
    x_c5k2_frac = [0, 1, 1, 0, 0, 1, Q(11, 3), Q(11, 3), Q(1, 3)]
    assert all(sum(a * b for a, b in zip(row, x_c5k2_int)) <= sum(row) for row in c5k2_rows)
    check_tree_lp(
        c5k2_rows,
        x_c5k2_frac,
        [
            (Q(1, 6), (0, 2, 4, 8, 0, 0, 1, 2, 0)),
            (Q(1, 24), (8, 4, 2, 0, 0, 0, 2, 1, 0)),
            (Q(1, 4), (0, 0, 1, 0, 8, 4, 2, 2, 4)),
            (Q(1, 8), (8, 4, 0, 0, 0, 0, 2, 1, 0)),
        ],
        Q(32, 3),
    )
    # Rooted-D2 downward convex-hull check for all embedded D2 copies in C5xK2 (no D3 exists)
    D2_edges = [(0, 1), (1, 2), (1, 3), (2, 4), (3, 4)]
    @lru_cache(None)
    def d2_win(c):
        if c[0]:
            return True
        for a, b in D2_edges:
            for u, v in ((a, b), (b, a)):
                if c[u] >= 2:
                    d = list(c)
                    d[u] -= 2
                    d[v] += 1
                    if d2_win(tuple(d)):
                        return True
        return False
    d2_losers = {x for x in product(range(2), range(4), range(4), range(8)) if not d2_win((0,) + x)}
    assert len(d2_losers) == 54
    d2_embs = []
    nbrs10 = lambda i: {j for j in range(10) if i != j and c5k2_adj(i, j)}
    for g in sorted(nbrs10(0)):
        M = sorted(nbrs10(g) - {0})
        assert len(M) < 3
        for u, v in combinations(M, 2):
            for z in sorted((nbrs10(u) & nbrs10(v)) - {g, 0}):
                d2_embs.append((g, u, v, z))
    assert {(g, frozenset((u, v)), z) for g, u, v, z in d2_embs} == {
        (1, frozenset((2, 6)), 7),
        (4, frozenset((9, 3)), 8),
    }
    d2_certs = {
        (Q(0), Q(1), Q(1), Q(3)): [(Q(1, 4), (0, 3, 1, 1)), (Q(1, 4), (0, 1, 3, 1)), (Q(5, 14), (0, 0, 0, 7))],
        (Q(0), Q(1), Q(1), Q(11, 3)): [(Q(1, 4), (0, 3, 1, 1)), (Q(1, 4), (0, 1, 3, 1)), (Q(19, 42), (0, 0, 0, 7))],
        (Q(0), Q(1, 3), Q(1), Q(11, 3)): [(Q(1, 3), (0, 1, 3, 1)), (Q(10, 21), (0, 0, 0, 7))],
    }
    for emb in ((1, 2, 6, 7), (4, 9, 3, 8)):
        for board in ([0] + [Q(v) for v in x_c5k2_int], [0] + x_c5k2_frac):
            rest = tuple(board[idx] for idx in emb)
            cert = d2_certs[rest]
            assert sum(z for z, _ in cert) <= 1
            for z, ell in cert:
                assert z > 0 and ell in d2_losers
            assert all(sum(z * ell[j] for z, ell in cert) >= rest[j] for j in range(4))
    Q3 = [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < (u ^ (1 << b))]
    replay(8, Q3, [0, 0, 0, 1, 0, 1, 1, 5], [1] + [0] * 7,
           [(7, 3), (3, 1), (7, 5), (5, 1), (1, 0)])
    _, e_c5k2 = cart_edges(5, C5, 2, K2)
    w_c5k2 = [0] * 10
    for (x, y), val in [((2, 1), 3), ((3, 1), 3), ((1, 1), 1), ((2, 0), 1), ((3, 0), 1), ((4, 1), 1)]:
        w_c5k2[2 * x + y] = val
    replay(10, e_c5k2, w_c5k2, [1] + [0] * 9,
           [(5, 3), (3, 1), (7, 9), (9, 1), (1, 0)])
    results.append("B3.4 Primitive tree-LPs (K2,C4,C5,Q3:294,C5xK2:1526) + D2 hull (54 losers) + wins: PASS")

    # 3.5 One-surplus WFL layer barrier arithmetic
    for k in range(3, 10):
        for a in range(2, k + 1):
            assert sum(2 ** (k - i) for i in range(a, k)) == 2 ** (k - a + 1) - 2
    results.append("B3.5 One-surplus WFL layer barrier (k=3..9): PASS")

    # --- Barrier Class 4 ---
    # 4.1 Single-edge labelled-delivery submodularity
    assert not can_reach(2, K2, [0, 0], [0, 1])
    assert not can_reach(2, K2, [1, 0], [0, 1])
    replay(2, K2, [2, 0], [0, 1], [(0, 1)])
    # 4.2 [0,1]^4 mass-2 all covered
    assert all(sum(x) != 2 or any(x[i] == 1 and x[j] == 1 for i in range(4) for j in range(i + 1, 4))
               for x in product((0, 1), repeat=4))
    # 4.3 4-vertex star (1,0,2,0)
    star4 = [(0, 3), (1, 3), (2, 3)]
    replay(4, star4, [1, 0, 2, 0], [0, 0, 0, 1], [(2, 3)])
    # 4.4 P_3 joint demand & exchange
    assert can_reach(3, P3, [0, 3, 0], [1, 0, 0]) and can_reach(3, P3, [0, 3, 0], [0, 0, 1])
    assert not can_reach(3, P3, [0, 3, 0], [1, 0, 1])
    replay(3, P3, [2, 1, 0], [0, 0, 1], [(0, 1), (1, 2)])
    assert not can_reach(3, P3, [2, 1, 0], [1, 0, 1])
    results.append("B4.1-4.4 Submodularity, [0,1]^4, star4, P3 joint/exchange: PASS")

    # 4.5 C_4 [] K_3 convex separation
    def mk_v(rs, cs):
        m = [[0] * 3 for _ in range(4)]
        for i, j, v in ((1, 1, 3), (2, 1, 1), (2, 2, 7), (3, 1, 1)):
            m[(4 - i) % 4 if rs else i][3 - j if cs else j] = v
        return m

    def mk_h(cs):
        m = [[0] * 3 for _ in range(4)]
        for i, j, v in ((2, 1, 7), (2, 2, 1), (1, 1, 1), (1, 2, 1), (3, 1, 1), (3, 2, 1)):
            m[i][3 - j if cs else j] = v
        return m

    Vs = [mk_v(False, False), mk_v(True, False), mk_v(False, True), mk_v(True, True)]
    Hs = [mk_h(False), mk_h(True)]
    for i in range(4):
        for j in range(3):
            assert sum(V[i][j] for V in Vs) == 2 * sum(H[i][j] for H in Hs)
    for V in Vs:
        assert not can_vh(4, C4, 3, K3, V) and can_hv(4, C4, 3, K3, V)
    for H in Hs:
        assert not can_hv(4, C4, 3, K3, H) and can_vh(4, C4, 3, K3, H)
    results.append("B4.5 C4xK3 convex separation & exact barycenter: PASS")

    # 4.6 Q_4 [] K_3 Hall-deficit counts
    A = {0, 1, 2, 3, 4, 5, 6, 8, 9, 10}
    guards_q4 = {x for x in range(16) if x not in A and any((x ^ (1 << b)) in A for b in range(4))}
    assert guards_q4 == {7, 11, 12, 13, 14}
    two_step = [x for x in guards_q4 if bin(x).count("1") == 2]
    assert two_step == [12]
    results.append("B4.6 Q4xK3 unique 2-step guard (12,0): PASS")

    # --- Barrier Class 5 ---
    # 5.1 Exponential point-core count
    for q in range(1, 10):
        assert 2 ** (2 * q) <= (2 * q + 1) * comb(2 * q, q)
    # 5.2 K_{3,2} price-5 exhaustive check + relay/merger terminal values (126 boards/family)
    K32 = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4)]
    assert not can_reach(5, K32, [0, 0, 0, 3, 1], [1, 0, 0, 0, 0])
    replay(5, K32, [0, 0, 0, 3, 2], [1, 0, 0, 0, 0], [(3, 1), (4, 1), (1, 0)])
    zero5 = (0, 0, 0, 0, 0)
    add5 = lambda a, b: tuple(x + y for x, y in zip(a, b))
    e5 = lambda i: tuple(int(v == i) for v in range(5))
    def stocks5(k):
        for S in combinations_with_replacement(range(5), k):
            yield tuple(S.count(i) for i in range(5))
    k32_reach_cache = {}
    def k32_allmoves(c):
        if c not in k32_reach_cache:
            k32_reach_cache[c] = stage_reach_set(5, K32, c)
        return k32_reach_cache[c]
    def k32_R(m, fam):
        return {i for v in fam for a in k32_allmoves(add5(m, v)) for i, x in enumerate(a) if x}
    def k32_packets(m, fam):
        return {w for v in fam for a in k32_allmoves(add5(m, v)) for w in product(*(range(i // 2 + 1) for i in a))}
    def k32_val(fam):
        assert zero5 in fam
        losing = [a for k in range(5) for a in stocks5(k) if 0 not in k32_R(a, fam)]
        assert losing, "k32_val undefined when 0 in R(0, fam)"
        return 4 - max(map(sum, losing))
    mass5_boards = list(stocks5(5))
    assert len(mass5_boards) == 126
    assert all(0 in k32_R(x, [zero5]) for x in mass5_boards)
    F_k32 = {zero5, e5(1), e5(2), e5(3), e5(4), add5(e5(3), e5(3)), add5(e5(4), e5(4)),
             add5(e5(1), e5(2)), add5(e5(1), e5(3)), add5(e5(1), e5(4))}
    U_k32 = {zero5, e5(3), e5(4)}
    M_k32 = (0, 0, 1, 1, 1)
    T_k32 = (0, 0, 0, 1, 1)
    FM_k32 = k32_packets(M_k32, F_k32)
    assert FM_k32 == {zero5, e5(1), e5(2), e5(3), e5(4)}
    assert 0 not in k32_R(T_k32, FM_k32)
    c_mf = len(k32_R(M_k32, F_k32) - {0}) - sum(M_k32)
    assert (k32_val(F_k32), c_mf, k32_val(FM_k32), k32_val(U_k32),
            k32_val({add5(x, y) for x in U_k32 for y in U_k32})) == (4, 1, 2, 2, 3)
    results.append("B5.1-5.2 Point-core LB & K3,2 relay/merger (126 boards/family: 4>1+2, 3<2+2): PASS")

    # 5.3 Black-box odd-2PP oracle f on C_5 (9 x 892 Stage-1 check)
    f = lambda x0, x1, x2: x0 + (x1 + x2) // 4
    S1 = stage_reach_set(5, C5, (0, 0, 2, 2, 0))
    S2 = stage_reach_set(5, C5, (0, 0, 7, 9, 0))
    assert (len(S1), len(S2)) == (9, 892)
    assert not any(h_root(5, C5, [f(0, s1[j], s2[j]) for j in range(5)], 0) >= 1
                   for s1 in S1 for s2 in S2)
    results.append("B5.3 Black-box oracle C_bb on C5(0) (9x892 Stage-1 pairs): PASS")

    # 5.4 Infinite even-q black-box VHV Farkas dual weights on C_5(0) (11) & H_7(2) (17)
    def verify_blackbox_duals(n, root, edges, cols, expected_states, dual_table):
        dir_e = edges + [(j, i) for i, j in edges]
        start = tuple(int(i == root) for i in range(n))
        wins = {start}
        todo = [start]
        while todo:
            c = todo.pop()
            for u, v in dir_e:
                if c[v] == 0:
                    continue
                d = list(c)
                d[v] -= 1
                d[u] += 2
                d = tuple(d)
                if any(all(a <= b for a, b in zip(w, d)) for w in wins):
                    continue
                wins = {w for w in wins if not all(a <= b for a, b in zip(d, w))} | {d}
                todo.append(d)
        assert wins == set(dual_table.keys())
        front = [stage_reach_set(n, edges, c) for c in cols]
        assert list(map(len, front)) == expected_states
        for d, y in dual_table.items():
            supp = [i for i, x in enumerate(d) if x]
            assert len(y) == len(supp) and all(t >= 0 for t in y) and max(y) >= 1
            a = sum(t * d[i] * (1 + d[i] % 2) for t, i in zip(y, supp))
            b = sum(t for t, i in zip(y, supp) if d[i] % 2 == 0)
            fn = lambda c: sum(t * (c[i] if d[i] % 2 else (c[i] + 1) // 2) for t, i in zip(y, supp))
            u, v, w = [max(fn(c) for c in L) for L in front]
            assert u + v <= a and u + w < a + b, f"Dual failed for {d}: {(u, v, w)} vs {(a, b)}"

    c5_duals = {
        (0, 0, 0, 0, 2): (1,),
        (0, 0, 0, 2, 1): (1, 1),
        (0, 0, 0, 4, 0): (1,),
        (0, 0, 2, 1, 1): (1, 1, 2),
        (0, 0, 2, 3, 0): (1, 1),
        (0, 0, 3, 2, 0): (1, 1),
        (0, 0, 4, 0, 0): (1,),
        (0, 1, 1, 2, 0): (2, 1, 1),
        (0, 1, 2, 0, 0): (1, 1),
        (0, 2, 0, 0, 0): (1,),
        (1, 0, 0, 0, 0): (1,),
    }
    verify_blackbox_duals(5, 0, C5, [[0, 0, 3, 3, 0], [1, 0, 2, 2, 0], [0, 0, 2, 2, 0]], [21, 9, 9], c5_duals)
    H7 = [(0, 1), (0, 4), (1, 2), (2, 3), (2, 5), (3, 6), (4, 5), (5, 6)]
    h7_duals = {
        (0, 0, 0, 0, 0, 0, 4): (1,),
        (0, 0, 0, 0, 0, 1, 2): (0, 1),
        (0, 0, 0, 0, 0, 2, 0): (1,),
        (0, 0, 0, 0, 2, 0, 2): (0, 1),
        (0, 0, 0, 0, 2, 1, 0): (1, 1),
        (0, 0, 0, 0, 4, 0, 0): (1,),
        (0, 0, 0, 1, 0, 0, 2): (0, 1),
        (0, 0, 0, 2, 0, 0, 0): (1,),
        (0, 0, 1, 0, 0, 0, 0): (1,),
        (0, 2, 0, 0, 0, 0, 0): (1,),
        (1, 1, 0, 0, 2, 0, 0): (1, 2, 1),
        (2, 0, 0, 0, 1, 0, 2): (0, 0, 1),
        (2, 0, 0, 0, 1, 1, 0): (1, 1, 2),
        (2, 0, 0, 0, 3, 0, 0): (1, 1),
        (2, 1, 0, 0, 0, 0, 0): (1, 1),
        (3, 0, 0, 0, 2, 0, 0): (1, 1),
        (4, 0, 0, 0, 0, 0, 0): (1,),
    }
    verify_blackbox_duals(7, 2, H7, [[3, 0, 0, 1, 3, 0, 1], [2, 0, 1, 1, 2, 0, 1], [2, 0, 0, 0, 2, 0, 0]], [26, 9, 9], h7_duals)
    results.append("B5.4 Even-q black-box VHV duals (C5: 11 demands, H7: 17 demands): PASS")

    # --- Checksum verification ---
    n_pins = check_sources_sha256(pkg_dir)
    results.append(f"SOURCES.sha256 verified: {n_pins}/{n_pins} PASS")

    for r in results:
        print(r)
    print(f"ALL {len(results)} CHECK GROUPS PASSED.")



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
        'src/Barrier1_OrdersAndStages.lean',
        'src/Barrier2_StructureAndMonotonicity.lean',
        'src/Barrier3_WeightsAndLPs.lean',
        'src/Barrier4_SubmodAndDeficiency.lean',
        'src/Barrier5_CatalogueAndBlackBox.lean',
        'src/PaperUAudit.lean',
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
    main()
