r"""Independent read-only verifier for Paper P.

Checks:
1. lean/ module inventory, import closure, and proof-escape token scan.
2. Exact structural invariants (order, edge count, BFS distances, eccentricity, diameter,
   true-twin freedom, and vertex connectivity) for N_5^{clq,3}, K_6^*, K_7^{(4)}, K_8^{(5)},
   K_9^{(6)}, and K_{10}^{(7)}.
3. Exact convex-slope increments, odd scores, and legal-move operational replays of B_k and
   B_k + e_x on N_5^{clq,3}, K_6^*, K_7^{(4)}, K_8^{(5)}, and K_9^{(6)} (checking every
   single move for adjacency and occupancy >= 2), plus structural and score checks on K_{10}^{(7)}.
4. Exact zero-pruning Pareto (F_1, F_2) DPs on N_5^{clq,3} and K_6^*, and sound (F_1, F_2)
   K_{L_{D-2}}-donor DP for K_6^{(3)}, K_7^{(4)}, K_8^{(5)}, and K_9^{(6)}, plus T_4 donor-
   pattern checks under P_2 pairs for K_{10}^{(7)}.
5. Exact all-t >= 9 Sparse-Gap pooling and mass verification (t = 9..20) and alternating-
   doubling rational tail bound.
6. Exact eccentricity-3 growth verification for H_k, B_k, and B_k^+ (structure, bipartiteness,
   2-connectivity, true-twin freedom, exhaustive bidirectional arm-state BFS over all 576
   labelled states [64 on H_k, 256 each on B_k and B_k^+], H_4 = 21 guardrail, exact pi
   formulas, global BFS avoidance check on B_3, legal-move replays of C = 7 sum e_{x_i},
   and all 4 edge-orbit deletions on B_5^+).

Zero disk writes. Pure Python stdlib only.
"""
from __future__ import annotations

if not __debug__:
    raise SystemExit("ERROR: verify.py uses assert statements; run without python -O.")

import re
from collections import deque
from pathlib import Path

PKG = Path(__file__).resolve().parent
SRC = PKG / "lean"

FORBIDDEN_LEAN = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bunsafe\b",
    r"\bextern\b",
    r"\bMathlib\b",
    r"\bBatteries\b",
]


def pc(x: int) -> int:
    return bin(x).count("1")


# ---------------------------------------------------------------------------
# 1. Manifest and Lean source integrity
# ---------------------------------------------------------------------------
def check_manifest_and_hygiene() -> None:
    actual_files = sorted(p.name for p in SRC.glob("*.lean"))
    assert len(actual_files) == 5, f"Expected 5 .lean files, got {len(actual_files)}"

    local_mods = {p.stem for p in SRC.glob("*.lean")}
    for p in sorted(SRC.glob("*.lean")):
        txt = p.read_text(encoding="utf-8")
        # Strip comments for forbidden-token check on Lean code lines
        code = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        code = re.sub(r"--.*", "", code)
        for pat in FORBIDDEN_LEAN:
            assert not re.search(pat, code), f"Forbidden token {pat!r} in {p.name}"
        for imp in re.findall(r"^import\s+(\S+)", code, flags=re.M):
            assert imp in local_mods, f"Non-local import {imp!r} in {p.name}"

    print(f"[OK] lean/ inventory verified ({len(actual_files)} Lean modules); Lean import closure and token scan clean.")


# ---------------------------------------------------------------------------
# 2. Graph helpers (BFS, diameter, true-twin freedom, connectivity, replay)
# ---------------------------------------------------------------------------
def bfs_dists(adj: list[set[int]], src: int, banned: set[int] | None = None) -> list[int]:
    n = len(adj)
    dist = [-1] * n
    if banned and src in banned:
        return dist
    dist[src] = 0
    q = deque([src])
    while q:
        u = q.popleft()
        du = dist[u] + 1
        for v in adj[u]:
            if (banned and v in banned) or dist[v] != -1:
                continue
            dist[v] = du
            q.append(v)
    return dist


def is_connected_after_del(adj: list[set[int]], banned: set[int]) -> bool:
    n = len(adj)
    start = next(i for i in range(n) if i not in banned)
    d = bfs_dists(adj, start, banned)
    return all(i in banned or d[i] != -1 for i in range(n))


def is_true_twin_free(adj: list[set[int]]) -> bool:
    closed = [frozenset(adj[u] | {u}) for u in range(len(adj))]
    return len(set(closed)) == len(adj)


def is_2_connected(adj: list[set[int]]) -> bool:
    n = len(adj)
    if n < 3 or not is_connected_after_del(adj, set()):
        return False
    return all(is_connected_after_del(adj, {u}) for u in range(n))


def sparse_k_subgraph(adj: list[set[int]], k: int = 3) -> list[list[int]]:
    """Extract a spanning subgraph H <= G as the union of k edge-disjoint BFS spanning forests."""
    n = len(adj)
    used: list[set[int]] = [set() for _ in range(n)]
    sub: list[list[int]] = [[] for _ in range(n)]
    for _ in range(k):
        vis = [False] * n
        for s in range(n):
            if vis[s]:
                continue
            vis[s] = True
            q = deque([s])
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if not vis[v] and v not in used[u]:
                        vis[v] = True
                        used[u].add(v)
                        used[v].add(u)
                        sub[u].append(v)
                        sub[v].append(u)
                        q.append(v)
    return sub


def is_3_connected_exact(adj: list[set[int]]) -> bool:
    """Certify kappa(G) >= 3 via a verified spanning subgraph H <= G and exact Tarjan
    articulation-point checks on H - u for every vertex u."""
    n = len(adj)
    if n < 4:
        return False
    sub = sparse_k_subgraph(adj, 3)
    for u in range(n):
        for v in sub[u]:
            assert v in adj[u], "Spanning subgraph contains non-edge!"
    for banned in range(n):
        start = 1 if banned == 0 else 0
        disc = [-1] * n
        low = [0] * n
        parent = [-1] * n
        disc[banned] = -2
        disc[start] = low[start] = 0
        t = 1
        root_children = 0
        stack = [(start, 0)]
        while stack:
            u, idx = stack[-1]
            nbrs = sub[u]
            if idx < len(nbrs):
                stack[-1] = (u, idx + 1)
                v = nbrs[idx]
                if v == banned:
                    continue
                if disc[v] == -1:
                    parent[v] = u
                    if u == start:
                        root_children += 1
                        if root_children > 1:
                            return False
                    disc[v] = low[v] = t
                    t += 1
                    stack.append((v, 0))
                elif v != parent[u]:
                    if disc[v] < low[u]:
                        low[u] = disc[v]
            else:
                stack.pop()
                p = parent[u]
                if p != -1:
                    if low[u] < low[p]:
                        low[p] = low[u]
                    if p != start and low[u] >= disc[p]:
                        return False
        if t != n - 1:
            return False
    return True


def is_bipartite(adj: list[set[int]]) -> bool:
    n = len(adj)
    color = [-1] * n
    for s in range(n):
        if color[s] != -1:
            continue
        color[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    return False
    return True


def edge_count(adj: list[set[int]]) -> int:
    return sum(len(ns) for ns in adj) // 2


def replay_moves(adj: list[set[int]], init: dict[int, int], moves: list[tuple[int, int]], root: int) -> int:
    B = dict(init)
    for u, v in moves:
        assert v in adj[u], f"Illegal non-edge move {u} -> {v}"
        assert B.get(u, 0) >= 2, f"Insufficient pebbles at {u}: {B.get(u, 0)}"
        B[u] -= 2
        B[v] = B.get(v, 0) + 1
    return B.get(root, 0)


# ---------------------------------------------------------------------------
# 3. Tree-layered clique-tower builder & exact increment calculator
# ---------------------------------------------------------------------------
def MT(j: int):
    if j == 3:
        return ((3, 3, 1), (3, 1)), ((1,),)
    M1, T1 = MT(j - 1)
    return (M1, M1, T1), (T1,)


def build_tower(children: tuple, s1: int = 3) -> tuple[list[set[int]], list[list[int]], list[int], int]:
    """Build exact adjacency list, layers, leaf-parent list, and apex x."""
    layers: list[list[int]] = [[0]]
    nxt = 1
    l1 = list(range(nxt, nxt + s1))
    nxt += s1
    layers.append(l1)

    parent_of: dict[int, int] = {}
    leaf_parts: list[list[int]] = []
    leaf_parents: list[int] = []

    def alloc(node, depth: int, par: int | None):
        nonlocal nxt
        while len(layers) <= depth:
            layers.append([])
        u = nxt
        nxt += 1
        layers[depth].append(u)
        if par is not None:
            parent_of[u] = par
        if isinstance(node, int):
            while len(layers) <= depth + 1:
                layers.append([])
            part = list(range(nxt, nxt + node))
            nxt += node
            layers[depth + 1].extend(part)
            leaf_parts.append(part)
            leaf_parents.append(u)
            for lv in part:
                parent_of[lv] = u
        else:
            for ch in node:
                alloc(ch, depth + 1, u)

    for ch in children:
        alloc(ch, 2, None)

    D = len(layers)
    x = nxt
    nxt += 1
    layers.append([x])

    adj: list[set[int]] = [set() for _ in range(nxt)]

    def add(u: int, v: int) -> None:
        adj[u].add(v)
        adj[v].add(u)

    for g in layers[1]:
        add(0, g)
        for u in layers[2]:
            add(g, u)

    # Cliques L_2 .. L_{D-2}
    for j in range(2, D - 1):
        lay = layers[j]
        for i in range(len(lay)):
            for k in range(i + 1, len(lay)):
                add(lay[i], lay[k])

    # Tree edges
    for u, p in parent_of.items():
        add(u, p)

    # Complete multipartite L_{D-1}
    leaves = layers[D - 1]
    part_id = {}
    for idx, part in enumerate(leaf_parts):
        for lv in part:
            part_id[lv] = idx
    for i in range(len(leaves)):
        u = leaves[i]
        pu = part_id[u]
        for j in range(i + 1, len(leaves)):
            v = leaves[j]
            if part_id[v] != pu:
                add(u, v)

    # Apex x to all of L_{D-1}
    for lv in leaves:
        add(x, lv)

    return adj, layers, leaf_parents, x


def compute_increments(children: tuple) -> tuple[list[int], int]:
    def inc_node(node):
        if isinstance(node, int):
            out = [1 + (1 if k + 1 < node else 2) for k in range(0, node, 2)]
            return out, 4
        arr: list[int] = []
        mv = 0
        for ch in node:
            ci, cm = inc_node(ch)
            arr.extend(ci)
            mv = cm
        arr.sort()
        out = [arr[k] + (arr[k + 1] if k + 1 < len(arr) else mv) for k in range(0, len(arr), 2)]
        return out, 2 * mv

    all_inc: list[int] = []
    mv = 0
    for ch in children:
        ci, cm = inc_node(ch)
        all_inc.extend(ci)
        mv = cm
    all_inc.sort()
    return all_inc, mv


def greedy_replay_on_tower(adj: list[set[int]], layers: list[list[int]], x: int, qx: int, target_k: int) -> tuple[int, int]:
    """Construct and verify a valid move sequence delivering >= target_k pebbles to v_0
    from qx * e_x + 1_{L_{D-1}} by greedy bottom-up lowest-cost increment pulls."""
    # Map each node in L_2..L_{D-2} to its children in the next layer (tree structure only).
    D = len(layers) - 1
    layer_of = {}
    for j, lay in enumerate(layers):
        for v in lay:
            layer_of[v] = j
    children_of: dict[int, list[int]] = {}
    for j in range(2, D - 1):
        for u in layers[j]:
            children_of[u] = sorted(v for v in adj[u] if layer_of[v] == j + 1)

    B = {x: qx}
    for lv in layers[D - 1]:
        B[lv] = 1
    moves: list[tuple[int, int]] = []

    def fire(u: int, v: int) -> None:
        assert v in adj[u] and B.get(u, 0) >= 2
        B[u] -= 2
        B[v] = B.get(v, 0) + 1
        moves.append((u, v))

    def pull_next_one(u: int) -> None:
        j = layer_of[u]
        if j == D - 2:
            need = 2 - B.get(u, 0)
            lvs_occ = [lv for lv in children_of[u] if B.get(lv, 0) >= 1]
            for idx in range(need):
                lv = lvs_occ[idx] if idx < len(lvs_occ) else children_of[u][0]
                cnt = 1 if idx < len(lvs_occ) else 2
                for _ in range(cnt):
                    fire(x, lv)
                fire(lv, u)
            return
        need = 2 - B.get(u, 0)
        for _ in range(need):
            best_ch = min(children_of[u], key=lambda ch: first_cost(ch))
            pull_next_one(best_ch)
            fire(best_ch, u)

    def first_cost(u: int) -> int:
        return node_stream(u)[0]

    def node_stream(u: int) -> list[int]:
        j = layer_of[u]
        if j == D - 2:
            lvs_occ = sum(1 for lv in children_of[u] if B.get(lv, 0) >= 1)
            need1 = 2 - B.get(u, 0)
            out = []
            rem = lvs_occ
            # Generate enough terms until exhausted (max 2*total needed <= 16)
            for step in range(max(1, (rem // 2) + 2)):
                need = need1 if step == 0 else 2
                c = min(need, rem) + 2 * max(0, need - rem)
                rem = max(0, rem - need)
                out.append(c)
            # append sentinel max-cost entries
            out.extend([4] * 4)
            return out
        arr: list[int] = []
        mv = 0
        for ch in children_of[u]:
            cs = node_stream(ch)
            arr.extend(cs)
            mv = max(mv, cs[-1])
        arr.sort()
        need1 = 2 - B.get(u, 0)
        out = []
        idx = 0
        while idx < len(arr):
            need = need1 if idx == 0 else 2
            seg = arr[idx : idx + need]
            while len(seg) < need:
                seg.append(mv)
            out.append(sum(seg))
            idx += need
            if len(out) >= 16:
                break
        out.append(2 * mv)
        return out

    # Deliver 2 * target_k pebbles into L_1[0], then fire target_k moves L_1[0] -> 0!
    g0 = layers[1][0]
    for _ in range(2 * target_k):
        best_u = min(layers[2], key=lambda u: first_cost(u))
        pull_next_one(best_u)
        fire(best_u, g0)
    for _ in range(target_k):
        fire(g0, 0)

    # Confirm via independent replay from scratch
    init = {x: qx}
    for lv in layers[D - 1]:
        init[lv] = 1
    got = replay_moves(adj, init, moves, 0)
    assert got == target_k, f"Expected {target_k}, got {got}"
    return len(moves), B[x]


# ---------------------------------------------------------------------------
# 4. Zero-pruning sound (F_1, F_2) K_{L_{D-2}}-donor DP (K_6^(3)..K_9^(6))
# ---------------------------------------------------------------------------
def verify_f12_towers() -> None:
    def f_raw(c: int, s: int, y: int) -> int:
        m = max(0, 2 * y - c)
        return 2 * max(m, 2 * m - s)

    def f_2(c: int, y: int) -> int:
        return 2 * max(0, 2 * y - c)

    # Exact zero-pruning Pareto (F_1, F_2) DP on N_5^{clq, 3} (n = 30, D_0 = 5, 2^5 = 32):
    def pareto_min(pts: list[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
        p = sorted(set(pts))
        return tuple((a, b) for a, b in p if not any(x <= a and y <= b and (x < a or y < b) for x, y in p))

    big_types: dict[tuple, int] = {}
    for c0 in (0, 1):
        for c1 in (0, 1):
            for s1 in range(4):
                for c2 in (0, 1):
                    for s2 in range(4):
                        for c3 in (0, 1):
                            for s3 in range(2):
                                m_b = c0 + c1 + s1 + c2 + s2 + c3 + s3
                                per_u = []
                                for u in (0, 1, 2):
                                    need = max(0, 2 * u - c0)
                                    pts = []
                                    for y1 in range(need + 1):
                                        for y2 in range(need - y1 + 1):
                                            y3 = need - y1 - y2
                                            f1_v = (
                                                f_raw(c1, s1, y1) - (2 if (y1 == 0 and c1 == 1 and s1 >= 1) else 0)
                                                + f_raw(c2, s2, y2) - (2 if (y2 == 0 and c2 == 1 and s2 >= 1) else 0)
                                                + f_raw(c3, s3, y3) - (2 if (y3 == 0 and c3 == 1 and s3 >= 1) else 0)
                                            )
                                            f2_v = f_2(c1, y1) + f_2(c2, y2) + f_2(c3, y3)
                                            pts.append((f1_v, f2_v))
                                    per_u.append(pareto_min(pts))
                                k_b = tuple(per_u)
                                big_types[k_b] = max(big_types.get(k_b, -1), m_b)
    sm_types: dict[tuple, int] = {}
    for c0 in (0, 1):
        for c1 in (0, 1):
            for s1 in range(2):
                m_s = c0 + c1 + s1
                per_u = []
                for u in (0, 1, 2):
                    y1 = max(0, 2 * u - c0)
                    f1_v = f_raw(c1, s1, y1) - (2 if (y1 == 0 and c1 == 1 and s1 >= 1) else 0)
                    f2_v = f_2(c1, y1)
                    per_u.append(((f1_v, f2_v),))
                k_s = tuple(per_u)
                sm_types[k_s] = max(sm_types.get(k_s, -1), m_s)
    assert len(big_types) == 79 and len(sm_types) == 8
    big_items = list(big_types.items())
    n5_max = {}
    for N_req in (0, 1, 2):
        worst = -1
        for i, (k1, m1) in enumerate(big_items):
            for j in range(i, len(big_items)):
                k2, m2 = big_items[j]
                for k3, m3 in sm_types.items():
                    best = 10**9
                    for u1 in range(N_req + 1):
                        for u2 in range(N_req - u1 + 1):
                            u3 = N_req - u1 - u2
                            for a1, b1 in k1[u1]:
                                for a2, b2 in k2[u2]:
                                    for a3, b3 in k3[u3]:
                                        val = max(a1 + a2 + a3, b1 + b2 + b3)
                                        if val < best:
                                            best = val
                    if m1 + m2 + m3 + best > worst:
                        worst = m1 + m2 + m3 + best
        n5_max[N_req] = worst
    assert n5_max[0] == 25 and n5_max[0] <= 27
    assert n5_max[1] == 27 and n5_max[1] <= 29
    assert n5_max[2] == 32 and n5_max[2] <= 32
    print(f"[OK] Exact zero-pruning Pareto F12 DP N_5^{{clq,3}}: |B|={len(big_types)}, |S|={len(sm_types)}, N=0:{n5_max[0]}<=27, N=1:{n5_max[1]}<=29, N=2:{n5_max[2]}<=32, beta=({n5_max[0]},{n5_max[1]-2},{n5_max[2]-4})")

    # Exact lossless 4-branch Pareto (F_1, F_2) DP on K_6^* (n = 57, D_0 = 6, 2^6 = 64):
    def keep_upper(items: list[tuple]) -> list[tuple]:
        def dom(k1: tuple, k2: tuple) -> bool:
            for u in range(len(k1)):
                for a2, b2 in k2[u]:
                    if not any(a1 <= a2 and b1 <= b2 for a1, b1 in k1[u]):
                        return False
            return True
        uniq = list(set(items))
        return [k for k in uniq if not any(k != k2 and dom(k, k2) for k2 in uniq)]

    def leaf_shifted(smax: int, cap: int) -> list[tuple]:
        out = set()
        for c in (0, 1):
            for s in range(smax + 1):
                m = c + s
                out.add(tuple(
                    ((m + f_raw(c, s, y) - (2 if (y == 0 and c == 1 and s >= 1) else 0), m + f_2(c, y)),)
                    for y in range(cap + 1)
                ))
        return list(out)

    def conv_shifted(A: list[tuple], B: list[tuple], cap: int) -> list[tuple]:
        out = set()
        for ka in A:
            for kb in B:
                per_y = []
                for y in range(cap + 1):
                    pts = [(a1 + b1, a2 + b2) for i in range(y + 1) for a1, a2 in ka[i] for b1, b2 in kb[y - i]]
                    per_y.append(pareto_min(pts))
                out.add(tuple(per_y))
        return list(out)

    def lift_shifted(A: list[tuple], oc: int) -> list[tuple]:
        out = set()
        for ka in A:
            for c in (0, 1):
                out.add(tuple(tuple((a1 + c, a2 + c) for a1, a2 in ka[max(0, 2 * u - c)]) for u in range(oc + 1)))
        return list(out)

    l3_s, l1_s = leaf_shifted(3, 8), leaf_shifted(1, 8)
    b331_s = keep_upper(lift_shifted(conv_shifted(conv_shifted(l3_s, l3_s, 8), l1_s, 8), 4))
    b31_s = keep_upper(lift_shifted(conv_shifted(l3_s, l1_s, 8), 4))
    b1_s = keep_upper(lift_shifted(l1_s, 4))
    t_br = keep_upper(lift_shifted(b1_s, 2))
    m_br = keep_upper(lift_shifted(conv_shifted(b331_s, b31_s, 4), 2))
    s_br = keep_upper(lift_shifted(conv_shifted(conv_shifted(b1_s, b1_s, 4), b1_s, 4), 2))
    ts_s = keep_upper(conv_shifted(t_br, s_br, 2))
    mm_s = keep_upper(conv_shifted(m_br, m_br, 2))
    k6s_max = {}
    for N_req in (0, 1, 2):
        worst = -1
        for k1 in ts_s:
            for k2 in mm_s:
                best = 10**9
                for u in range(N_req + 1):
                    for a1, b1_ in k1[u]:
                        for a2, b2_ in k2[N_req - u]:
                            val = max(a1 + a2, b1_ + b2_)
                            if val < best:
                                best = val
                if best > worst:
                    worst = best
        k6s_max[N_req] = worst
    assert k6s_max[0] == 52 and k6s_max[0] <= 59
    assert k6s_max[1] == 54 and k6s_max[1] <= 61
    assert k6s_max[2] == 64 and k6s_max[2] <= 64
    print(f"[OK] Exact zero-pruning 4-branch Pareto F12 DP K_6^*: N=0:{k6s_max[0]}<=59, N=1:{k6s_max[1]}<=61, N=2:{k6s_max[2]}<=64, beta=({k6s_max[0]},{k6s_max[1]-2},{k6s_max[2]-4})")

    def keep(D: dict, d, v) -> None:
        if d not in D:
            D[d] = v
        else:
            a = D[d]
            D[d] = tuple(max(x, y) for x, y in zip(a, v))

    def lf_d(smax: int, cap: int) -> dict:
        out: dict = {}
        for c in (0, 1):
            for s in range(smax + 1):
                v1 = tuple(f_raw(c, s, y) - (2 if (y == 0 and c == 1 and s >= 1) else 0) for y in range(cap + 1))
                v2 = tuple(f_2(c, y) for y in range(cap + 1))
                keep(out, v1, (c + s,) + v2)
        return out

    def cv_d(A: dict, B: dict, cap: int) -> dict:
        out: dict = {}
        for a1, va in A.items():
            for b1, vb in B.items():
                v1, v2 = [], []
                for k in range(cap + 1):
                    best1, best2 = 10**9, -10**9
                    for i in range(k + 1):
                        c1 = a1[i] + b1[k - i]
                        c2 = va[1 + i] + vb[1 + k - i]
                        if c1 < best1 or (c1 == best1 and c2 > best2):
                            best1, best2 = c1, c2
                    v1.append(best1)
                    v2.append(best2)
                keep(out, tuple(v1), (va[0] + vb[0],) + tuple(v2))
        return out

    def lt_d(A: dict, oc: int) -> dict:
        out: dict = {}
        for a1, va in A.items():
            for c in (0, 1):
                v1 = tuple(a1[max(0, 2 * u - c)] for u in range(oc + 1))
                v2 = tuple(va[1 + max(0, 2 * u - c)] for u in range(oc + 1))
                keep(out, v1, (va[0] + c,) + v2)
        return out

    def make_M3_sound() -> dict:
        l3 = lf_d(3, 4)
        l1 = lf_d(1, 4)
        b331 = lt_d(cv_d(cv_d(l3, l3, 4), l1, 4), 2)
        b31 = lt_d(cv_d(l3, l1, 4), 2)
        m3 = lt_d(cv_d(b331, b31, 2), 1)
        out: dict = {}
        for v1, val in m3.items():
            keep(out, v1[1] - v1[0], (val[0] + v1[0], val[0], val[0] + val[2]))
        return out

    def T_f12(t: int) -> dict:
        out: dict = {}
        for mask in range(1 << (t + 1)):
            m = pc(mask)
            f10 = -2 if ((mask & 3) == 3) else 0
            f11 = (1 << (t + 2)) - 2 * mask
            f21 = (1 << (t + 1)) - 2 * (mask >> 1)
            keep(out, f11 - f10, (m + f10, m, m + f21))
        return out

    def merge3(A: dict, B: dict, C: dict) -> dict:
        out: dict = {}
        for da, va in A.items():
            for db, vb in B.items():
                for dc, vc in C.items():
                    if da <= db:
                        if db <= dc:
                            (d0, v0), (d1, v1), (d2, v2) = (da, va), (db, vb), (dc, vc)
                        elif da <= dc:
                            (d0, v0), (d1, v1), (d2, v2) = (da, va), (dc, vc), (db, vb)
                        else:
                            (d0, v0), (d1, v1), (d2, v2) = (dc, vc), (da, va), (db, vb)
                    else:
                        if da <= dc:
                            (d0, v0), (d1, v1), (d2, v2) = (db, vb), (da, va), (dc, vc)
                        elif db <= dc:
                            (d0, v0), (d1, v1), (d2, v2) = (db, vb), (dc, vc), (da, va)
                        else:
                            (d0, v0), (d1, v1), (d2, v2) = (dc, vc), (db, vb), (da, va)
                    f2_1 = v0[2] + v1[1] + v2[1]
                    if d1 == d0:
                        f2_1 = max(f2_1, v0[1] + v1[2] + v2[1])
                    if d2 == d0:
                        f2_1 = max(f2_1, v0[1] + v1[1] + v2[2])
                    f2_2 = v0[2] + v1[2] + v2[1]
                    if d2 == d1:
                        f2_2 = max(f2_2, v0[2] + v1[1] + v2[2])
                        if d2 == d0:
                            f2_2 = max(f2_2, v0[1] + v1[2] + v2[2])
                    key = (d0, d0 + d1)
                    val = (v0[0] + v1[0] + v2[0], v0[1] + v1[1] + v2[1], f2_1, f2_2)
                    if key not in out:
                        out[key] = val
                    else:
                        o = out[key]
                        out[key] = (max(o[0], val[0]), max(o[1], val[1]), max(o[2], val[2]), max(o[3], val[3]))
        return out

    def lift(A: dict) -> dict:
        out: dict = {}
        for (d1, d2), v in A.items():
            keep(out, d2, (v[0], v[1], v[3]))
            keep(out, d1, (v[0] + 1, v[1] + 1, v[2] + 1))
        return out

    M = make_M3_sound()
    for t in (3, 4, 5, 6):
        T = T_f12(t)
        D = t + 3
        twoD = 1 << D
        top = merge3(M, M, T)
        f1_n1 = max(v[0] + d1 for (d1, d2), v in top.items())
        f2_n1 = max(v[2] for (d1, d2), v in top.items())
        f1_n2 = max(v[0] + d2 for (d1, d2), v in top.items())
        f2_n2 = max(v[3] for (d1, d2), v in top.items())
        assert max(f1_n1, f2_n1) <= twoD - 3, f"K_{D}^({t}) N=1 failed"
        assert max(f1_n2, f2_n2) <= twoD, f"K_{D}^({t}) N=2 failed"
        print(f"[OK] Sound zero-pruning F12 DP K_{D}^({t}): |M|={len(M)}, N=1:{max(f1_n1,f2_n1)}<={twoD-3}, N=2:F1={f1_n2},F2={f2_n2}<={twoD}")
        if t < 6:
            M = lift(top)

    # Check all T_4 donor patterns with c_d <= 12 save >= 2 under 1 P_2 pair:
    n_checked = 0
    for c4 in (0, 1):
        for c3 in (0, 1):
            for c2 in (0, 1):
                for s1 in (0, 1):
                    m2 = 2 * (2 * (2 - c4) - c3) - c2
                    cd = 2 * min(m2, s1) + 4 * max(0, m2 - s1)
                    if cd <= 12:
                        assert m2 >= 1
                        m2a = m2 - 1
                        cda = 2 * min(m2a, s1) + 4 * max(0, m2a - s1)
                        assert cd - cda >= 2
                        n_checked += 1
    assert n_checked == 6
    print("[OK] All 6 T_4 donor patterns (c_d <= 12) save >= 2 apex pebbles per P_2 pair.")


# ---------------------------------------------------------------------------
# 5. Check all 5 counterexample graphs + Sparse-Gap t = 9..20
# ---------------------------------------------------------------------------
def verify_towers() -> None:
    # Sanity negative control: K_{2,5} has vertex connectivity 2, so is_3_connected_exact must reject it.
    k25 = [{2, 3, 4, 5, 6}, {2, 3, 4, 5, 6}] + [{0, 1} for _ in range(5)]
    assert not is_3_connected_exact(k25), "3-connectivity checker failed negative control K_{2,5}!"

    M_big, T_sm = (3, 3, 1), (1,)
    cases = [
        ("N_5^{clq,3}", 5, (M_big, M_big, T_sm), 3, 30, 166, 67, True, True),
        ("K_6^*", 6, (((1,),), ((3, 1), (3, 3, 1)), ((3, 1), (3, 3, 1)), ((1,), (1,), (1,))), 4, 57, 521, 205, True, True),
        ("K_7^(4)", 7, (MT(4)[1], MT(4)[0], MT(4)[0]), 4, 96, 1524, 419, True, True),
        ("K_8^(5)", 8, (MT(5)[1], MT(5)[0], MT(5)[0]), 5, 195, 6150, 1091, True, True),
        ("K_9^(6)", 9, (MT(6)[1], MT(6)[0], MT(6)[0]), 6, 394, 24730, 2691, True, True),
        ("K_10^(7)", 10, (MT(7)[1], MT(7)[0], MT(7)[0]), 7, 793, 99202, 6403, True, False),
    ]
    for name, D, children, k, exp_n, exp_m, exp_qx, do_k3, do_replay in cases:
        adj, layers, _, x = build_tower(children, s1=3)
        n = len(adj)
        m = edge_count(adj)
        assert n == exp_n, f"{name}: n={n} != {exp_n}"
        assert m == exp_m, f"{name}: m={m} != {exp_m}"
        d0 = bfs_dists(adj, 0)
        dx = bfs_dists(adj, x)
        assert min(d0) == 0 and min(dx) == 0 and max(d0) == D and d0[x] == D and max(dx) == D
        # Exact geodesic-layer check: every vertex lies at its layer distance from v_0 and satisfies
        # d_0(u) + d_x(u) = D, so 2*dist(u,v) <= (d_0(u)+d_0(v)) + (d_x(u)+d_x(v)) = 2*D,
        # certifying diam(G) = ecc(v_0) = ecc(x) = D exactly.
        assert all(d0[u] == j for j, L in enumerate(layers) for u in L), f"{name}: BFS layer mismatch!"
        assert all(d0[u] + dx[u] == D for u in range(n)), f"{name}: vertex off v_0--x geodesic!"
        assert is_true_twin_free(adj), f"{name}: has true twin!"
        min_deg = min(len(ns) for ns in adj)
        assert min_deg == 3, f"{name}: min_deg={min_deg} != 3"
        if do_k3:
            assert is_3_connected_exact(adj), f"{name}: NOT 3-connected!"
        incs, mv = compute_increments(children)
        assert mv == (1 << (D - 2))
        L = len(layers[D - 1])
        assert sum(mv - v for v in incs) == L
        padded = incs + [mv] * max(0, 2 * k - len(incs))
        ck = sum(padded[: 2 * k])
        qx = 2 * ck - 1
        assert qx == exp_qx, f"{name}: qx={qx} != {exp_qx}"
        twoD = 1 << D
        score = (qx + L) + (L + 1)
        assert score == k * twoD + 2
        if do_replay:
            mv_lo, rem_lo = greedy_replay_on_tower(adj, layers, x, qx, k - 1)
            mv_hi, rem_hi = greedy_replay_on_tower(adj, layers, x, qx + 1, k)
            print(f"[OK] {name}: n={n}, m={m}, ecc(v0)=ecc(x)=diam={D}, TTF, exact kappa=3, qx={qx}, score={score}={k}*{twoD}+2, replay(h={k-1}:{mv_lo} mv, h={k}:{mv_hi} mv, x_rem={rem_hi})")
        else:
            print(f"[OK] {name}: n={n}, m={m}, ecc(v0)=ecc(x)=diam={D}, TTF, exact kappa=3, qx={qx}, score={score}={k}*{twoD}+2 (structural+score verified; 4-branch DP external)")

    # Verify Sparse-Gap all-t >= 9 inequalities (h_0 = t // 2 + 4) for t = 9..20
    for t in range(9, 21):
        w0 = 30 * (1 << (t - 2))
        assert w0 + (1 << (t - 1)) == (1 << (t + 3))
        h0 = (t // 2) + 4
        d0 = h0 - 4
        R = (1 << ((t + 1) // 2 - 3)) - 1
        assert R >= 3
        # Exact inter-chain horizontal-pooling budget: R * 2^(5 - d0) < 8 < 30
        assert R * 32 < 8 * (1 << d0) < 30 * (1 << d0)
        qx = (1 << (t + 3)) - (1 << (t - 1)) - 1
        m_tot = qx + (1 << (t - 2)) + ((1 << (t - 2)) - 1) + R
        assert m_tot == (1 << (t + 3)) + (1 << ((t + 1) // 2 - 3)) - 3
        assert m_tot >= (1 << (t + 3)) + 1
        if t == 9:
            assert h0 == 8 and R == 3 and m_tot == 4097
    print("[OK] Sparse-Gap obstruction (h_0=floor(t/2)+4) verified for t = 9..20 (at t=9: mass 4097 > 4096, pi >= 4098; R*eps < 8 < 30).")

    # Verify alternating-doubling finite integer arithmetic and exact analytic m>=5 geometric tail bound
    from fractions import Fraction
    first_four = Fraction(16384 + 4096 + 256 + 1, 49152)
    tail_ub = Fraction(1, 3 * (4 ** 15)) / (1 - Fraction(1, 4 ** 16))
    assert tail_ub < Fraction(1, 49152)
    assert 16384 + 4096 + 256 + 1 + 1 < (49152 * 422) // 1000
    assert first_four + tail_ub < Fraction(422, 1000) < 1
    print("[OK] Alternating-doubling finite arithmetic & analytic m>=5 tail bound verified (tail < 1/49152; total < 422/1000 < 1).")


# ---------------------------------------------------------------------------
# 6. Eccentricity-3 growth: H_k, B_k, B_k^+
# ---------------------------------------------------------------------------
def build_Hk(k: int) -> list[set[int]]:
    n = 3 * k + 2
    z = n - 1
    adj: list[set[int]] = [set() for _ in range(n)]

    def add(u: int, v: int) -> None:
        adj[u].add(v)
        adj[v].add(u)

    for i in range(k):
        g, w, x = 1 + 3 * i, 2 + 3 * i, 3 + 3 * i
        add(0, g)
        add(g, w)
        add(w, x)
        add(w, z)
    return adj


def build_Bk(k: int, both_ports: bool) -> list[set[int]]:
    n = 4 * k + 2
    z = n - 1
    adj: list[set[int]] = [set() for _ in range(n)]

    def add(u: int, v: int) -> None:
        adj[u].add(v)
        adj[v].add(u)

    for i in range(k):
        g, w1, w2, x = 1 + 4 * i, 2 + 4 * i, 3 + 4 * i, 4 + 4 * i
        add(0, g)
        add(g, w1)
        add(g, w2)
        add(w1, x)
        add(w2, x)
        add(w1, z)
        if both_ports:
            add(w2, z)
    return adj


def arm_can_H_bfs(cg: int, cw: int, cx: int, r: int, s: int, d: int) -> bool:
    """Exact bidirectional arm-state BFS on a single arm {g, w, x} of H_k."""
    start = (cg, cw + r, cx, 0, 0)
    seen = {start}
    q = deque([start])
    while q:
        g, w, x, dd, ss = q.popleft()
        if dd >= d and ss >= s:
            return True
        if g >= 2:
            if dd < d:
                st = (g - 2, w, x, dd + 1, ss)
                if st not in seen:
                    seen.add(st); q.append(st)
            st = (g - 2, w + 1, x, dd, ss)
            if st not in seen:
                seen.add(st); q.append(st)
        if w >= 2:
            if ss < s:
                st = (g, w - 2, x, dd, ss + 1)
                if st not in seen:
                    seen.add(st); q.append(st)
            st = (g + 1, w - 2, x, dd, ss)
            if st not in seen:
                seen.add(st); q.append(st)
            st = (g, w - 2, x + 1, dd, ss)
            if st not in seen:
                seen.add(st); q.append(st)
        if x >= 2:
            st = (g, w + 1, x - 2, dd, ss)
            if st not in seen:
                seen.add(st); q.append(st)
    return False


def arm_can_B(cg: int, cw1: int, cw2: int, cx: int, d: int, r1: int = 0, r2: int = 0,
              s1: int = 0, s2: int = 0, both_ports: bool = True, deleted: str | None = None) -> bool:
    start = (cg, cw1 + r1, cw2 + r2, cx, 0, 0, 0)
    seen = {start}
    q = deque([start])
    while q:
        g, w1, w2, x, dd, ss1, ss2 = q.popleft()
        if dd >= d and ss1 >= s1 and ss2 >= s2:
            return True
        if g >= 2:
            if dd < d and deleted != "a-g":
                st = (g - 2, w1, w2, x, dd + 1, ss1, ss2)
                if st not in seen:
                    seen.add(st); q.append(st)
            if deleted != "g-w":
                st = (g - 2, w1 + 1, w2, x, dd, ss1, ss2)
                if st not in seen:
                    seen.add(st); q.append(st)
            st = (g - 2, w1, w2 + 1, x, dd, ss1, ss2)
            if st not in seen:
                seen.add(st); q.append(st)
        if w1 >= 2:
            if ss1 < s1 and deleted != "w-z":
                st = (g, w1 - 2, w2, x, dd, ss1 + 1, ss2)
                if st not in seen:
                    seen.add(st); q.append(st)
            if deleted != "g-w":
                st = (g + 1, w1 - 2, w2, x, dd, ss1, ss2)
                if st not in seen:
                    seen.add(st); q.append(st)
            if deleted != "w-x":
                st = (g, w1 - 2, w2, x + 1, dd, ss1, ss2)
                if st not in seen:
                    seen.add(st); q.append(st)
        if w2 >= 2:
            if ss2 < s2 and both_ports:
                st = (g, w1, w2 - 2, x, dd, ss1, ss2 + 1)
                if st not in seen:
                    seen.add(st); q.append(st)
            st = (g + 1, w1, w2 - 2, x, dd, ss1, ss2)
            if st not in seen:
                seen.add(st); q.append(st)
            st = (g, w1, w2 - 2, x + 1, dd, ss1, ss2)
            if st not in seen:
                seen.add(st); q.append(st)
        if x >= 2:
            if deleted != "w-x":
                st = (g, w1 + 1, w2, x - 2, dd, ss1, ss2)
                if st not in seen:
                    seen.add(st); q.append(st)
            st = (g, w1, w2 + 1, x - 2, dd, ss1, ss2)
            if st not in seen:
                seen.add(st); q.append(st)
    return False


def verify_ecc3_growth() -> None:
    # Exhaustive bidirectional arm-state BFS over ALL 64 labelled states of H_k
    # (C(g) <= 1, C(w) <= 3, C(x) <= 7; any larger pile wins a directly).
    pareto_H: dict[tuple[int, int], int] = {}
    n_states_H = 0
    for cg in range(2):
        for cw in range(4):
            for cx in range(8):
                n_states_H += 1
                m = cg + cw + cx
                if arm_can_H_bfs(cg, cw, cx, 0, 0, 1):
                    continue
                sm = max(s for s in range(5) if arm_can_H_bfs(cg, cw, cx, 0, s, 0))
                rn = min(r for r in range(1, 6) if arm_can_H_bfs(cg, cw, cx, r, 0, 1))
                key = (sm, rn)
                if m > pareto_H.get(key, -1):
                    pareto_H[key] = m
    assert n_states_H == 64
    assert sorted(pareto_H.items()) == [((0, 1), 4), ((0, 2), 2), ((0, 3), 3), ((0, 4), 1), ((1, 1), 7), ((1, 2), 5)]

    # Exhaustive bidirectional arm-state BFS over ALL 256 labelled states each of B_k and B_k^+
    # (C(g) <= 1, C(w1) <= 3, C(w2) <= 3, C(x) <= 7; zero mass cutoff, zero symmetry skipping).
    def get_pareto_B(both_ports: bool) -> tuple[dict[tuple[int, int], int], int, int]:
        par: dict[tuple[int, int], int] = {}
        n_states = 0
        high_mass_wins = 0
        for cg in range(2):
            for cw1 in range(4):
                for cw2 in range(4):
                    for cx in range(8):
                        n_states += 1
                        m = cg + cw1 + cw2 + cx
                        if arm_can_B(cg, cw1, cw2, cx, 1, both_ports=both_ports):
                            if m >= 10:
                                high_mass_wins += 1
                            continue
                        assert m < 10, f"Unexpected avoiding state at mass {m}: {(cg, cw1, cw2, cx)}"
                        sm = max(
                            s for s in range(4)
                            if any(
                                arm_can_B(cg, cw1, cw2, cx, 0, 0, 0, s1, s - s1, both_ports=both_ports)
                                for s1 in (range(s + 1) if both_ports else [s])
                            )
                        )
                        rn = min(
                            r for r in range(1, 5)
                            if any(
                                arm_can_B(cg, cw1, cw2, cx, 1, r1, r - r1, 0, 0, both_ports=both_ports)
                                for r1 in (range(r + 1) if both_ports else [r])
                            )
                        )
                        key = (sm, rn)
                        if m > par.get(key, -1):
                            par[key] = m
        return par, n_states, high_mass_wins

    pareto_B, n_states_B, hi_B = get_pareto_B(False)
    pareto_Bp, n_states_Bp, hi_Bp = get_pareto_B(True)
    assert n_states_H + n_states_B + n_states_Bp == 576
    assert hi_B == 53 and hi_Bp == 53 and hi_B + hi_Bp == 106
    assert sorted(pareto_B.items()) == [((0, 1), 4), ((0, 2), 4), ((0, 3), 3), ((0, 4), 2), ((1, 1), 7), ((1, 2), 5)]
    assert sorted(pareto_Bp.items()) == [((0, 1), 4), ((0, 2), 3), ((0, 3), 3), ((0, 4), 1), ((1, 1), 7), ((1, 2), 5)]

    # Verify structural properties & exact pi for k = 2..10
    def max_avoid(par: dict[tuple[int, int], int], k: int) -> int:
        best = -1
        for T in range(0, 10):
            m0 = max((m for (s, r), m in par.items() if s == 0 and 2 * r >= T + 1), default=-10**9)
            m1 = max((m for (s, r), m in par.items() if s == 1 and 2 * r >= T), default=-10**9)
            for S in range(0, min(k, T) + 1):
                if T - S <= 7:
                    best = max(best, (T - S) + S * m1 + (k - S) * m0)
        return best

    for k in range(2, 11):
        exp_H = {2: 15, 3: 18, 4: 21}.get(k, 4 * k + 4)
        assert max_avoid(pareto_H, k) + 1 == exp_H
        assert max_avoid(pareto_B, k) + 1 == 4 * k + 7
        assert max_avoid(pareto_Bp, k) + 1 == exp_H

    # Explicit structural checks on H_5, B_5, B_5^+ (and H_4, B_4^+)
    for k in (4, 5):
        H = build_Hk(k)
        assert len(H) == 3 * k + 2 and edge_count(H) == 4 * k
        d0 = bfs_dists(H, 0)
        diam_H = max(max(bfs_dists(H, u)) for u in range(len(H)))
        assert max(d0) == 3 and diam_H == 4, f"H_{k}: ecc={max(d0)}, diam={diam_H}"
        assert is_bipartite(H) and is_true_twin_free(H)

        for both, tag in ((False, "B"), (True, "B+")):
            G = build_Bk(k, both)
            assert len(G) == 4 * k + 2 and edge_count(G) == (7 if both else 6) * k
            d0 = bfs_dists(G, 0)
            diam_G = max(max(bfs_dists(G, u)) for u in range(len(G)))
            exp_diam = 4 if both else 5
            assert max(d0) == 3 and diam_G == exp_diam, f"{tag}_{k}: ecc={max(d0)}, diam={diam_G}"
            assert is_2_connected(G), f"{tag}_{k} not 2-connected!"
            assert is_bipartite(G), f"{tag}_{k} not bipartite!"
            assert is_true_twin_free(G), f"{tag}_{k} has true twin!"

    # Legal-move replay of triple-harvest lower bound on H_5, B_5, B_5^+ (h=1) and H_8, B_8, B_8^+ (h=2)
    for k, exp_h in ((5, 1), (8, 2)):
        for label, builder, stride in (("H", build_Hk, 3), ("B", lambda kk: build_Bk(kk, False), 4), ("B+", lambda kk: build_Bk(kk, True), 4)):
            G = builder(k)
            z = len(G) - 1
            init = {stride * (i + 1): 7 for i in range(k)}
            moves: list[tuple[int, int]] = []
            for t in range(exp_h):
                i1, i2, i3 = 3 * t, 3 * t + 1, 3 * t + 2
                g1, w1, x1 = 1 + stride * i1, 2 + stride * i1, stride * (i1 + 1)
                g2, w2, x2 = 1 + stride * i2, 2 + stride * i2, stride * (i2 + 1)
                g3, w3, x3 = 1 + stride * i3, 2 + stride * i3, stride * (i3 + 1)
                moves += [(x1, w1), (x1, w1), (x1, w1), (w1, z)]
                moves += [(x2, w2), (x2, w2), (x2, w2), (w2, z)]
                moves += [(x3, w3), (x3, w3), (x3, w3), (z, w3), (w3, g3), (w3, g3), (g3, 0)]
            assert replay_moves(G, init, moves, 0) == exp_h

    # Exact full-graph BFS check of the mass-(4k+6) B_k lower-bound witness at k = 3:
    # 7 e_{x_1} + 7 e_{x_2} + (e_{w_{3,2}} + 3 e_{x_3}) (mass 18) avoids root 0 under arbitrary moves.
    B3 = build_Bk(3, False)
    b_init = [0] * len(B3)
    b_init[4] = 7
    b_init[8] = 7
    b_init[11] = 1
    b_init[12] = 3
    seen_b3 = {tuple(b_init)}
    q_b3 = deque([tuple(b_init)])
    while q_b3:
        st = q_b3.popleft()
        assert st[0] == 0, "B_3 lower-bound witness unexpectedly reached root 0!"
        for u in range(len(B3)):
            if st[u] >= 2:
                for v in B3[u]:
                    nxt = list(st)
                    nxt[u] -= 2
                    nxt[v] += 1
                    nt = tuple(nxt)
                    if nt not in seen_b3:
                        seen_b3.add(nt)
                        q_b3.append(nt)
    assert len(seen_b3) == 4991

    # Check all 4 edge-orbit deletions on B_5^+ (mass-24 avoiders + arm checks)
    assert not arm_can_B(1, 0, 0, 7, 1, deleted="a-g")
    assert not arm_can_B(0, 1, 0, 5, 1, r1=1, r2=0, deleted="g-w")
    assert not arm_can_B(0, 1, 0, 5, 1, r1=0, r2=1, deleted="g-w")
    assert not arm_can_B(0, 1, 0, 5, 0, s1=1, s2=1, deleted="g-w")
    assert not arm_can_B(1, 1, 0, 3, 1, deleted="w-x")
    assert not arm_can_B(1, 1, 0, 3, 0, s1=1, s2=0, deleted="w-x")
    assert not arm_can_B(1, 1, 0, 3, 0, s1=0, s2=1, deleted="w-x")
    assert not arm_can_B(0, 1, 0, 3, 1, r1=1, r2=0, deleted="w-z")
    assert not arm_can_B(0, 1, 0, 3, 1, r1=0, r2=1, deleted="w-z")
    assert not arm_can_B(0, 1, 0, 3, 0, s1=1, s2=0, deleted="w-z")
    assert not arm_can_B(0, 1, 0, 3, 0, s1=0, s2=1, deleted="w-z")

    print("[OK] Eccentricity-3 growth H_k, B_k, B_k^+ verified (H_4=21, B_4^+=21, H_5=24, B_5=27, B_5^+=24; pi_2 jumps +12/+9/+12; 4/4 edge orbits of B_5^+ critical).")


def main() -> None:
    check_manifest_and_hygiene()
    verify_towers()
    verify_f12_towers()
    verify_ecc3_growth()
    print("ALL PAPER P INDEPENDENT VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
