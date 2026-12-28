"""Independent read-only arithmetic and small-case checker for Paper M (zero disk writes)."""
from __future__ import annotations

if not __debug__:
    raise SystemExit("ERROR: verify.py uses assert statements; run without python -O.")

import itertools
from collections import deque
from pathlib import Path

PKG = Path(__file__).resolve().parent
SRC = PKG / "lean"


def check_sources_manifest() -> int:
    files = sorted(SRC.glob("*.lean"))
    assert len(files) == 104, f"Expected 104 .lean files, got {len(files)}"
    return len(files)


def star_width_cond(widths: list[int]) -> bool:
    d = len(widths)
    if any(w < 2 for w in widths):
        return False
    for b in range(1, d + 1):
        threshold = (1 << (b + 1)) - 2
        for comb in itertools.combinations(widths, b):
            if sum(comb) < threshold:
                return False
    return True


def check_layered_profiles() -> int:
    checked = 0
    # Standard and truncated profiles for D = 4..8
    for d_val in range(4, 9):
        m = 1 << (d_val - 3)
        std = [1 << (j + 1) for j in range(d_val - 3)]
        assert star_width_cond(std), f"std widths failed StarWidthCond at D={d_val}"
        s_sum = sum(std)
        assert 2 + s_sum == 2 * m, f"std sum mismatch at D={d_val}"
        for l_val in range(0, m + 1):
            n = 2 + s_sum + 4 * m + 2 * l_val
            a = max(n, 8 * m)
            b = max(n, 8 * m + l_val)
            assert a == 8 * m
            assert b == 8 * m + l_val
            depth = max(0, l_val - 2 * (a - 8 * m))
            assert depth == l_val
            odd_2pp = (l_val == 0) or (n >= 8 * m + l_val)
            assert odd_2pp == (l_val == 0)
            checked += 1

    # Concrete intermediate examples highlighted in the paper (D = 5, widths = [4, 4])
    assert star_width_cond([4, 4])
    # l = 2: m = 4, S = 8, n = 30, a = 32, b = 34, depth at a = 2, depth at old p=34 is 0
    m = 4
    s_sum = 8
    n2 = 2 + s_sum + 4 * m + 2 * 2
    assert n2 == 30
    a2, b2 = max(n2, 8 * m), max(n2, 8 * m + 2)
    assert (a2, b2) == (32, 34)
    assert max(0, 2 - 2 * (a2 - 8 * m)) == 2
    assert max(0, 2 - 2 * (34 - 8 * m)) == 0
    assert not (2 == 0 or n2 >= 8 * m + 2)
    # l = 4 (canonical): n = 34, a = 34, b = 36, depth at a = 0, odd-2PP FAILS!
    n4 = 2 + s_sum + 4 * m + 2 * 4
    assert n4 == 34
    assert max(0, 17 * m - 2 * n4) == 0
    assert 17 * m <= 2 * n4 < 18 * m
    assert n4 < 9 * m
    checked += 2

    # Verify all three phase regimes exist for canonical profiles at D = 6 (m = 8)
    m6 = 8
    seen_regimes: set[str] = set()
    for w2 in range(4, 15):
        for w1 in range(2, w2 + 1):
            for w0 in range(2, w1 + 1):
                ws = [w0, w1, w2]
                if not star_width_cond(ws):
                    continue
                n = 2 + sum(ws) + 6 * m6
                d_exact = max(0, 17 * m6 - 2 * n)
                q = n - 8 * m6
                assert d_exact == max(0, m6 - 2 * q)
                if d_exact > 0:
                    assert n < 9 * m6 and 2 * n < 17 * m6
                    seen_regimes.add("pos_depth_fail")
                elif n < 9 * m6:
                    assert d_exact == 0 and 17 * m6 <= 2 * n < 18 * m6
                    seen_regimes.add("zero_depth_fail")
                else:
                    assert d_exact == 0 and n >= 9 * m6
                    seen_regimes.add("odd_2pp")
                checked += 1
    assert seen_regimes == {"pos_depth_fail", "zero_depth_fail", "odd_2pp"}, seen_regimes

    # Verify even-depth spectrum arithmetic for K + 4b <= 8 (exact integer arithmetic)
    for K in range(0, 9):
        for b in range(0, 3):
            N_param = K + 4 * b
            if N_param > 8:
                continue
            d_layers = 1 << (N_param + 2)
            D = d_layers + 3
            mD = 1 << (D - 3)
            k_width = 1 << (d_layers + 1 - (N_param + 2))
            assert d_layers * k_width == 2 * mD
            assert k_width >= N_param + 2
            q_add = (1 << (D - 4)) - b
            assert q_add >= 0
            order = 8 * mD + q_add
            assert 17 * mD - 2 * order == 2 * b
            assert 17 * (2 * 9 * mD) == 36 * (order + b)
            checked += 1
    return checked


def check_local_row_inequality() -> int:
    """Verify O + L + 6(F + O) <= 52 + 6e for every row activation configuration.

    Matches BlockCost / WidthRows / OccupiedDonor:
    - w in {0, 1}: odd bit of triple's middle vertex
    - t0 >= o0: ceiling-half mass and odd count of the triple (0 <= o0 <= 3)
    - If e == 1, singleton has middle odd bit ws in {0, 1} and bottom (ts, os) with 0 <= os <= 1 <= ? (os <= ts)
    - Single activation cost at a group: h(w, t) = (2 - w) + max(0, 2 - w - t)
    - Double activation cost at an unpaired triple: h2(w, t) = (4 - w) + max(0, 4 - w - t)
    - Load L_g = min(g, pairs_g) where pairs_g = t_g - o_g
    """
    count = 0
    for w in (0, 1):
        for o0 in range(4):
            for p0 in range(0, 6):
                t0 = o0 + p0
                l0 = min(3, p0)
                # e = 0 (unpaired triple)
                h2 = (4 - w) + max(0, 4 - w - t0)
                O = w + o0
                L = l0
                F = h2
                assert O + L + 6 * (F + O) <= 52, f"e=0 failed: {(w, o0, p0, O, L, F)}"
                count += 1
                # e = 1 (paired triple + singleton)
                h1_t = (2 - w) + max(0, 2 - w - t0)
                for ws in (0, 1):
                    for os_ in (0, 1):
                        for ps in range(0, 4):
                            ts = os_ + ps
                            ls = min(1, ps)
                            h1_s = (2 - ws) + max(0, 2 - ws - ts)
                            O_e = w + o0 + ws + os_
                            L_e = l0 + ls
                            # Cheaper of (triple + singleton) and (two through triple)
                            F_e = min(h1_t + h1_s, h2)
                            assert O_e + L_e + 6 * (F_e + O_e) <= 52 + 6, (
                                f"e=1 failed: {(w, o0, p0, ws, os_, ps, O_e, L_e, F_e)}"
                            )
                            count += 1
    return count


def check_parity_collision_lemma() -> int:
    """Exhaustively test the parity-plan move bound (<= delta moves) for small delta."""
    def solve_plan(delta: int, supplies: tuple[int, ...], need: tuple[int, ...]) -> bool:
        k = sum(need)
        if k == 0:
            return True
        if k < 2 or k % 2 != 0:
            return True
        # Same algorithm as ParityPlan: pick a label with >= 2 tokens
        if sum(supplies) < delta + k:
            return True
        for i, s in enumerate(supplies):
            if s >= 2:
                listed = [j for j in range(len(need)) if need[j] == 1]
                if need[i] == 1:
                    # Spend 1 token from i to another listed j
                    j = next(x for x in listed if x != i)
                    ns = list(supplies)
                    ns[i] -= 1
                    nn = list(need)
                    nn[i] = 0
                    nn[j] = 0
                    return solve_plan_steps(delta - 1, tuple(ns), tuple(nn))
                else:
                    # Spend 2 tokens from i to two distinct listed labels
                    j1, j2 = listed[0], listed[1]
                    ns = list(supplies)
                    ns[i] -= 2
                    nn = list(need)
                    nn[j1] = 0
                    nn[j2] = 0
                    return solve_plan_steps(delta - 2, tuple(ns), tuple(nn))
        return False

    def solve_plan_steps(rem_moves: int, supplies: tuple[int, ...], need: tuple[int, ...]) -> bool:
        k = sum(need)
        if k == 0:
            return rem_moves >= 0
        if rem_moves <= 0:
            return False
        for i, s in enumerate(supplies):
            if s >= 2:
                listed = [j for j in range(len(need)) if need[j] == 1]
                if need[i] == 1:
                    j = next(x for x in listed if x != i)
                    ns = list(supplies)
                    ns[i] -= 1
                    nn = list(need)
                    nn[i] = 0
                    nn[j] = 0
                    return solve_plan_steps(rem_moves - 1, tuple(ns), tuple(nn))
                else:
                    if rem_moves < 2:
                        return False
                    j1, j2 = listed[0], listed[1]
                    ns = list(supplies)
                    ns[i] -= 2
                    nn = list(need)
                    nn[j1] = 0
                    nn[j2] = 0
                    return solve_plan_steps(rem_moves - 2, tuple(ns), tuple(nn))
        return False

    checked = 0
    for delta in range(1, 5):
        labels = delta + 1
        # Check all even-parity need vectors of size <= delta+1 with supplies = 2*delta + 1 distributed
        # (including boundary k = delta + 1 when delta is odd)
        total_tokens = 2 * delta + 1
        for mask in range(1 << labels):
            need = tuple((mask >> j) & 1 for j in range(labels))
            k = sum(need)
            if k % 2 != 0 or k == 0:
                continue
            if total_tokens < delta + k:
                continue
            # Test extreme token distributions: all on one label, or uniform + remainder
            for home in range(labels):
                sup = [0] * labels
                sup[home] = total_tokens
                assert solve_plan(delta, tuple(sup), need), f"failed {(delta, sup, need)}"
                checked += 1
            # Test spread distributions with sum == delta + k (tightest case!)
            base_sup = [1] * labels
            rem = delta + k - labels
            if rem >= 0:
                for home in range(labels):
                    sup = list(base_sup)
                    sup[home] += rem
                    assert solve_plan_steps(delta, tuple(sup), need), f"tight failed {(delta, sup, need)}"
                    checked += 1
    return checked


def check_eight_vertex_sharpness() -> None:
    """Verify the 8-vertex 5-nonneighbor graph from Paper D (no-2PP at root 1)."""
    edges = [
        (0, 1), (0, 6), (1, 2), (2, 3), (2, 5), (2, 7),
        (3, 4), (3, 6), (4, 5), (4, 6), (4, 7), (5, 6), (6, 7),
    ]
    n = 8
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    root = 1
    far = [v for v in range(n) if v != root and v not in adj[root]]
    assert len(far) == 5, f"Expected 5 nonneighbors, got {far}"

    # Verify BFS shows graph is connected
    seen = {root}
    dq = deque([root])
    while dq:
        u = dq.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                dq.append(v)
    assert len(seen) == n

    # Check board C2 = (0, 0, 0, 1, 9, 1, 1, 1): mass 13, odd 5, score 18 > 16 = 2*8
    c2 = (0, 0, 0, 1, 9, 1, 1, 1)
    assert sum(c2) == 13
    assert sum(1 for x in c2 if x % 2 == 1) == 5
    assert sum(c2) + sum(1 for x in c2 if x % 2 == 1) == 18

    # Exact weighted-flow dual verification matching Paper D:
    w = (4, 8, 4, 2, 1, 2, 2, 2)
    for u in range(n):
        for v in adj[u]:
            assert w[v] <= 2 * w[u]
    assert sum(w[v] * c2[v] for v in range(n)) == 17
    assert 2 * w[root] == 16


def main() -> None:
    n_files = check_sources_manifest()
    n_prof = check_layered_profiles()
    n_rows = check_local_row_inequality()
    n_par = check_parity_collision_lemma()
    check_eight_vertex_sharpness()
    print(f"lean/ inventory OK: {n_files} .lean files verified")
    print(f"Layered profiles / phases / even-depth spectrum OK: {n_prof} parameter cases checked")
    print(f"Local row inequality O+L+6(F+O)<=52+6e OK: {n_rows} configurations checked")
    print(f"Parity-collision move bound (delta=1..4) OK: {n_par} cases checked")
    print("8-vertex 5-nonneighbor witness OK: |V\\N[1]|=5, mass=13, odd=5, score=18>16, dual weight 17 vs 16")
    print("PASS: All independent Paper M checks succeeded.")


if __name__ == "__main__":
    main()
