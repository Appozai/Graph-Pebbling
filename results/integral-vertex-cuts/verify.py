r"""Independent read-only Python verifier for Paper Q (zero disk writes).

Verifies:
1. lean/ module inventory (80 Core Lean 4.34.1 files).
2. Exact C_7 integrality gap:
   - Exact real-move relaxation price rho(C_7, 0) = 9 via charged-set enumeration over
     all non-root vertices v and all subsets C subset V \ {0, v}.
   - Exact real-move flow witness on 5 e_3 + 5 e_4 (scaled by 2) satisfying both
     two-constraint inequalities with arrival a_0 = 1.
   - Exact integral unreachability of 5 e_3 + 5 e_4 on C_7 by full BFS reachability.
3. Exact P_3 zero-loss cascade sharpness:
   - kappa(P_3) = 1, C = 3 e_2 has mass 3 = |V(P_3)|, loses at root 0,
     has 2*pairSum = 2 (meets kappa + 1 = 2, violates kappa + 2 = 3).
4. Exact 1D formula rho(P, b) check on all 43 connected labeled graphs of order 2..4,
   comparing charged-set formula (Paper A / marked-set form) vs. Paper Q form.
5. Zero-surplus cut-freeness connectivity checks on small graphs (C_4, C_5, K_{2,3}).
"""
from __future__ import annotations

if not __debug__:
    raise SystemExit("ERROR: verify.py uses assert statements; run without python -O.")

import itertools
from collections import deque
from pathlib import Path

PKG = Path(__file__).resolve().parent


def check_lean_inventory() -> int:
    files = sorted((PKG / "lean").glob("*.lean"))
    assert len(files) == 80, f"Expected 80 .lean files, got {len(files)}"
    return len(files)


def bfs_dist(n: int, adj: list[list[int]], src: int) -> list[int]:
    dist = [-1] * n
    dist[src] = 0
    q = deque([src])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if dist[w] == -1:
                dist[w] = dist[u] + 1
                q.append(w)
    return dist


def rho_charged_set(n: int, adj: list[list[int]], root: int) -> int:
    r"""Exact charged-set formula: max_{v != root, C subset V \ {v, root}} (2^K(v,C) + n - 2 - |C|)."""
    best = n
    others = [u for u in range(n) if u != root]
    for v in others:
        pool = [u for u in others if u != v]
        for r in range(len(pool) + 1):
            for comb in itertools.combinations(pool, r):
                cset = set(comb)
                # 0-1 BFS from root to v charging 1 to enter vertices in cset
                dist = [10**9] * n
                dist[root] = 0
                dq = deque([root])
                while dq:
                    u = dq.popleft()
                    for w in adj[u]:
                        cost = 1 if w in cset else 0
                        nd = dist[u] + cost
                        if nd < dist[w]:
                            dist[w] = nd
                            if cost == 0:
                                dq.appendleft(w)
                            else:
                                dq.append(w)
                K = 1 + dist[v]
                val = (1 << K) + n - 2 - r
                if val > best:
                    best = val
    return best


def rho_marked_set(n: int, adj: list[list[int]], root: int) -> int:
    """Paper A Appendix B marked-set formula: max_{s, 0<=k<=dist(s,root)} (2^k + n - tau(s,root,k))."""
    d = bfs_dist(n, adj, root)
    best = n
    others = [u for u in range(n) if u != root]
    for s in others:
        pool = [u for u in others if u != s]
        for k in range(1, d[s] + 1):
            # Minimum T containing {s, root} meeting every simple s--root path in >= k+1 vertices
            # i.e. internal set C subset pool meeting every s--root path in >= k-1 vertices.
            tau = n
            for r in range(k - 1, len(pool) + 1):
                if r + 2 >= tau:
                    break
                for comb in itertools.combinations(pool, r):
                    cset = set(comb)
                    dist = [10**9] * n
                    dist[root] = 0
                    dq = deque([root])
                    while dq:
                        u = dq.popleft()
                        for w in adj[u]:
                            cost = 1 if w in cset else 0
                            nd = dist[u] + cost
                            if nd < dist[w]:
                                dist[w] = nd
                                if cost == 0:
                                    dq.appendleft(w)
                                else:
                                    dq.append(w)
                    if dist[s] >= k - 1:
                        tau = r + 2
                        break
            val = (1 << k) + n - tau
            if val > best:
                best = val
    return best


def can_solve(n: int, adj: list[list[int]], start: tuple[int, ...], root: int) -> bool:
    if start[root] >= 1:
        return True
    seen = {start}
    q = deque([start])
    while q:
        cfg = q.popleft()
        for u in range(n):
            if cfg[u] >= 2:
                for v in adj[u]:
                    nxt = list(cfg)
                    nxt[u] -= 2
                    nxt[v] += 1
                    if v == root:
                        return True
                    t = tuple(nxt)
                    if t not in seen:
                        seen.add(t)
                        q.append(t)
    return False


def check_c7_gap() -> tuple[int, int, int]:
    n = 7
    adj = [[(i - 1) % 7, (i + 1) % 7] for i in range(7)]
    rho_c = rho_charged_set(n, adj, 0)
    rho_m = rho_marked_set(n, adj, 0)
    assert rho_c == 9, f"Expected rho_charged(C7,0)=9, got {rho_c}"
    assert rho_m == 9, f"Expected rho_marked(C7,0)=9, got {rho_m}"

    # Verify scaled-by-2 real-move flow for 5 e_3 + 5 e_4
    board = (0, 0, 0, 5, 5, 0, 0)
    flow2 = {(3, 2): 4, (2, 1): 2, (1, 0): 1, (4, 5): 4, (5, 6): 2, (6, 0): 1}
    for (u, v), val in flow2.items():
        assert v in adj[u], f"Non-edge ({u},{v}) in flow"
        assert u != 0, "Departure from root"
        assert val >= 0
    m = [sum(flow2.get((i, j), 0) for j in range(n)) for i in range(n)]
    a = [sum(flow2.get((j, i), 0) for j in range(n)) for i in range(n)]
    assert a[0] == 2, f"Expected 2*a_0 = 2, got {a[0]}"
    for i in range(1, n):
        assert m[i] - a[i] <= 2 * (board[i] // 2), f"Constraint 1 failed at {i}"
        assert 2 * m[i] - a[i] <= 2 * board[i], f"Constraint 2 failed at {i}"

    # Exact integral BFS check on 5 e_3 + 5 e_4
    wins = can_solve(n, adj, board, 0)
    assert not wins, "5 e_3 + 5 e_4 unexpectedly solved C_7!"
    return rho_c, rho_m, sum(board) + 1


def check_p3_cascade() -> None:
    adj = [[1], [0, 2], [1]]
    cfg = (0, 0, 3)
    assert sum(cfg) == 3
    assert not can_solve(3, adj, cfg, 0)
    pair_sum = sum(x // 2 for x in cfg)
    assert 2 * pair_sum == 2
    assert 1 + 1 <= 2 * pair_sum
    assert not (1 + 2 <= 2 * pair_sum)


def check_formula_equivalence() -> int:
    checked = 0
    for n in (2, 3, 4):
        edges = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            adj = [[] for _ in range(n)]
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[u].append(v)
                    adj[v].append(u)
            if any(x == -1 for x in bfs_dist(n, adj, 0)):
                continue
            r1 = rho_charged_set(n, adj, 0)
            r2 = rho_marked_set(n, adj, 0)
            assert r1 == r2, f"Mismatch on n={n}, mask={mask}: {r1} != {r2}"
            checked += 1
    return checked


def check_zero_surplus_cut_free() -> int:
    # C_4, C_5, K_{2,3} all have pi(G, 0) = |V(G)| and stay connected upon deleting any non-root vertex.
    graphs = [
        ("C4", 4, [[1, 3], [0, 2], [1, 3], [0, 2]]),
        ("C5", 5, [[1, 4], [0, 2], [1, 3], [2, 4], [3, 0]]),
        ("K23", 5, [[2, 3, 4], [2, 3, 4], [0, 1], [0, 1], [0, 1]]),
    ]
    for name, n, adj in graphs:
        for del_v in range(1, n):
            sub_adj = [[w for w in adj[u] if w != del_v] if u != del_v else [] for u in range(n)]
            d = bfs_dist(n, sub_adj, 0)
            for x in range(n):
                if x != del_v:
                    assert d[x] != -1, f"{name} disconnected after deleting {del_v}"
    return len(graphs)


def main() -> None:
    n_files = check_lean_inventory()
    rho_c, rho_m, pi_lb = check_c7_gap()
    check_p3_cascade()
    n_eq = check_formula_equivalence()
    n_cf = check_zero_surplus_cut_free()
    print(f"lean/ inventory: {n_files}/{n_files} OK")
    print(f"C_7 gap: rho_charged={rho_c}, rho_marked={rho_m}, 5e3+5e4 FAILS integrally => pi(C_7,0) >= {pi_lb}")
    print("P_3 cascade sharpness: kappa=1, mass=3, 2*pairSum=2 (sharp at kappa+1, refutes kappa+2) OK")
    print(f"Charged-set vs marked-set rho(P,0) equivalence: {n_eq}/{n_eq} connected labeled graphs (n=2..4) OK")
    print(f"Zero-surplus cut-freeness check: {n_cf}/{n_cf} graphs (C_4, C_5, K_2,3) OK")
    print("ALL INDEPENDENT PAPER Q CHECKS PASSED.")


if __name__ == "__main__":
    main()
