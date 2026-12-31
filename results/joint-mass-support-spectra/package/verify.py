#!/usr/bin/env python3
"""Standalone read-only verifier for Joint Mass-Support Spectra and Exact Coverage Certificates.

Compares:
  1. Cofactor-recurrence spectrum algorithm against direct brute-force enumeration
     on independent finite coordinate boxes and small graphs (P_3, K_3, C_4, C_5, K_{2,3}).
  2. Exact absent/present (M, s) semantics: absent pairs imply portfolio coverage,
     while a deliberately incomplete portfolio produces a present pair that is still
     reachable in G.
  3. Safe degree truncation with explicit UNKNOWN status outside (mass_cap, support_cap).
  4. Disjoint-block convolution factorization vs direct enumeration, plus the
     zero-demand annihilation and shared-coordinate counterexample guardrails.
  5. Backward demand pullback (Theorem 1) and ancestry extraction (Theorem 2)
     replay checks on P_3, K_3, C_4, C_5, K_{2,3}.
  6. Budget-clipped clique continuation automaton (including q = 0 with F_s = 1).
     (Knapsack score retirement is Lean-only and not re-checked here.)
  7. Nine-excess baseline-preserving activation exhaustively over all 38 labeled
     connected 4-vertex graphs, plus the 8-excess sharpness witness on P_4: (6, 0, 0, 2).
  8. Exact rational cofactor refutation tree checker using Python `fractions.Fraction`.
  9. Package SOURCES.sha256 manifest pin check (required).

Requires Python 3 with assertions enabled (rejects `python3 -O`).
"""

if not __debug__:
    raise SystemExit("ERROR: verify.py must not be run with optimization (-O); assertions are required.")

import hashlib
import itertools
import sys
from collections import deque
from fractions import Fraction
from pathlib import Path


# ---------------------------------------------------------------------------
# Graph definitions (strictly small independent benchmark graphs)
# ---------------------------------------------------------------------------

def make_graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].add(v)
        adj[v].add(u)
    return n, adj


GRAPHS = {
    "P3": make_graph(3, [(0, 1), (1, 2)]),
    "K3": make_graph(3, [(0, 1), (1, 2), (0, 2)]),
    "C4": make_graph(4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
    "C5": make_graph(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
    "K23": make_graph(5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]),
}


def bfs_distances(graph, root):
    n, adj = graph
    dist = [-1] * n
    dist[root] = 0
    q = deque([root])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


# ---------------------------------------------------------------------------
# Operational pebbling, backward pullback (Theorem 1), ancestry extraction (Theorem 2)
# ---------------------------------------------------------------------------

def exec_moves(graph, start, moves):
    n, adj = graph
    cur = list(start)
    for u, v in moves:
        if v not in adj[u] or cur[u] < 2:
            return None
        cur[u] -= 2
        cur[v] += 1
    return tuple(cur)


def backward_prog(n, moves, target):
    d = list(target)
    for u, v in reversed(moves):
        d[u] += 2
        d[v] = max(d[v] - 1, 0)
    return tuple(d)


def extract_ancestry(n, moves, target):
    d = list(target)
    kept = []
    for u, v in reversed(moves):
        if d[v] > 0:
            d[v] -= 1
            d[u] += 2
            kept.append((u, v))
    kept.reverse()
    return kept, tuple(d)


def find_winning_trace(graph, start, root=0, max_states=15000):
    """Exact BFS reachability returning a witness move list or None if unreachable."""
    n, adj = graph
    if start[root] >= 1:
        return []
    seen = {start: None}
    q = deque([start])
    while q:
        cur = q.popleft()
        if len(seen) > max_states:
            raise RuntimeError("BFS state cap hit (UNKNOWN)")
        for u in range(n):
            if cur[u] >= 2:
                for v in adj[u]:
                    nxt = list(cur)
                    nxt[u] -= 2
                    nxt[v] += 1
                    nt = tuple(nxt)
                    if nt not in seen:
                        seen[nt] = (cur, (u, v))
                        if nt[root] >= 1:
                            moves = []
                            node = nt
                            while seen[node] is not None:
                                prev, mv = seen[node]
                                moves.append(mv)
                                node = prev
                            moves.reverse()
                            return moves
                        q.append(nt)
    return None


# ---------------------------------------------------------------------------
# Demand dominance, antichain minimization, brute-force & cofactor spectra
# ---------------------------------------------------------------------------

def dominates(c, d):
    return all(cv >= dv for cv, dv in zip(c, d))


def antichain(demands):
    uniq = sorted(set(demands), key=lambda d: (sum(d), d))
    out = []
    for d in uniq:
        if not any(dominates(d, a) for a in out):
            out.append(d)
    return tuple(out)


def avoids(family, c):
    return not any(dominates(c, d) for d in family)


def box_enum_spectrum(L, U, family):
    """Direct brute-force enumeration of Sigma([L, U], family)."""
    spec = set()
    ranges = [range(lo, hi + 1) for lo, hi in zip(L, U)]
    for c in itertools.product(*ranges):
        if avoids(family, c):
            m = sum(c)
            s = sum(1 for x in c if x > 0)
            spec.add((m, s))
    return spec


def cofactor_family(family, idx, val):
    """Erase coordinate `idx` after fixing it to `val`."""
    res = []
    for d in family:
        if d[idx] <= val:
            nd = list(d)
            nd[idx] = 0
            res.append(tuple(nd))
    return antichain(res)


def cofactor_spectrum(L, U, family, active_vars=None, mass_cap=None, supp_cap=None, memo=None):
    """Exact joint mass-support spectrum via cofactor recurrence + antichain pruning."""
    if memo is None:
        memo = {}
    if active_vars is None:
        active_vars = tuple(range(len(L)))
    # Clip infeasible demands and trim coordinates guaranteed by L
    trimmed = []
    for d in family:
        if all(d[i] <= U[i] for i in active_vars):
            nd = tuple(0 if (i in active_vars and d[i] <= L[i]) else d[i] for i in range(len(L)))
            trimmed.append(nd)
    fam = antichain(trimmed)

    # Zero demand eliminates all avoiders
    zero = (0,) * len(L)
    if zero in fam:
        return set()

    if not active_vars:
        return {(0, 0)}

    # Skipped variable detection: any active variable with d[v] == 0 for all d in fam
    var_to_skip = None
    for v in active_vars:
        if all(d[v] == 0 for d in fam):
            var_to_skip = v
            break

    key = (active_vars, fam, mass_cap, supp_cap)
    if key in memo:
        return memo[key]

    if var_to_skip is not None:
        rest = tuple(v for v in active_vars if v != var_to_skip)
        sub = cofactor_spectrum(L, U, fam, rest, mass_cap, supp_cap, memo)
        out = set()
        for c in range(L[var_to_skip], U[var_to_skip] + 1):
            dc = 1 if c > 0 else 0
            if mass_cap is not None and c > mass_cap:
                continue
            if supp_cap is not None and dc > supp_cap:
                continue
            for m, s in sub:
                nm, ns = m + c, s + dc
                if (mass_cap is None or nm <= mass_cap) and (supp_cap is None or ns <= supp_cap):
                    out.add((nm, ns))
        memo[key] = out
        return out

    # Branch on first active variable
    v = active_vars[0]
    rest = active_vars[1:]
    out = set()
    for c in range(L[v], U[v] + 1):
        dc = 1 if c > 0 else 0
        if mass_cap is not None and c > mass_cap:
            continue
        if supp_cap is not None and dc > supp_cap:
            continue
        cf = cofactor_family(fam, v, c)
        sub = cofactor_spectrum(L, U, cf, rest, mass_cap, supp_cap, memo)
        for m, s in sub:
            nm, ns = m + c, s + dc
            if (mass_cap is None or nm <= mass_cap) and (supp_cap is None or ns <= supp_cap):
                out.add((nm, ns))
    memo[key] = out
    return out


def spectrum_conv(A, B):
    return {(m1 + m2, s1 + s2) for (m1, s1) in A for (m2, s2) in B}


def factorized_spectrum(L, U, family):
    """Exact connected-component factorization over coordinate support hypergraph."""
    n = len(L)
    zero = (0,) * n
    if zero in family:
        return set()
    # Union-find over coordinates sharing a demand
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry

    for d in family:
        supp = [i for i, val in enumerate(d) if val > 0]
        for a, b in zip(supp, supp[1:]):
            union(a, b)

    comps = {}
    for i in range(n):
        comps.setdefault(find(i), []).append(i)

    acc = {(0, 0)}
    for comp in comps.values():
        cset = set(comp)
        sub_fam = [d for d in family if all(d[i] == 0 for i in range(n) if i not in cset)]
        sub_spec = cofactor_spectrum(L, U, sub_fam, tuple(comp))
        acc = spectrum_conv(acc, sub_spec)
    return acc


def query_truncated(spec_trunc, mass_cap, supp_cap, M, s):
    if M <= mass_cap and s <= supp_cap:
        return "PRESENT_GAP" if (M, s) in spec_trunc else "CERTIFIED_ABSENT"
    return "UNKNOWN_OUT_OF_CAPS"


# ---------------------------------------------------------------------------
# Minimal winning demand discovery on small benchmark graphs (root = 0)
# ---------------------------------------------------------------------------

def minimal_winning_demands(graph, root=0, max_mass=8):
    """Exact enumeration of all minimal winning demands up to max_mass (no caps)."""
    n, _ = graph
    winners = []
    # Generate compositions in nondecreasing mass order for antichain pruning
    for m in range(1, max_mass + 1):
        # Compositions of m into n nonnegative parts
        def gen(idx, rem, cur):
            if idx == n - 1:
                c = tuple(cur + [rem])
                if any(dominates(c, w) for w in winners):
                    return
                tr = find_winning_trace(graph, c, root=root)
                if tr is not None:
                    # Verify trace & ancestry extraction
                    end = exec_moves(graph, c, tr)
                    assert end is not None and end[root] >= 1
                    goal = tuple(1 if i == root else 0 for i in range(n))
                    kept, core = extract_ancestry(n, tr, goal)
                    assert dominates(c, core)
                    full_req = backward_prog(n, tr, goal)
                    assert dominates(full_req, core)
                    end2 = exec_moves(graph, core, kept)
                    assert end2 is not None and end2[root] >= 1
                    if not any(dominates(core, w) for w in winners):
                        winners.append(core)
                return
            for x in range(rem + 1):
                cur.append(x)
                gen(idx + 1, rem - x, cur)
                cur.pop()
        gen(0, m, [])
    return antichain(winners)


# ---------------------------------------------------------------------------
# Exact rational cofactor tree verifier (uses fractions.Fraction)
# ---------------------------------------------------------------------------

def _is_exact_fraction_row(row, n):
    return (
        isinstance(row, (tuple, list))
        and len(row) == 2
        and isinstance(row[0], (tuple, list))
        and len(row[0]) == n
        and all(isinstance(c, Fraction) for c in row[0])
        and isinstance(row[1], Fraction)
    )


def check_rational_tree(tree, base_rows, target, weight, fixed=()):
    """Verify a rational cofactor refutation tree over {0,1}^n.
    Every scalar, coefficient, rhs, and multiplier must be an exact Fraction;
    authorized rows are canonically taken from base_rows / fixed_rows.
    """
    assert isinstance(target, Fraction), "target must be a Fraction"
    assert isinstance(weight, (tuple, list)) and all(isinstance(w, Fraction) for w in weight)
    n = len(weight)
    allowed = {}
    for row in base_rows:
        assert _is_exact_fraction_row(row, n), f"Non-exact base row: {row!r}"
        canon = (tuple(row[0]), row[1])
        allowed[canon] = canon
    for var, bit in fixed:
        coeffs = tuple(Fraction(-1 if bit else 1) if i == var else Fraction(0) for i in range(n))
        rhs = Fraction(-1 if bit else 0)
        canon = (coeffs, rhs)
        allowed[canon] = canon

    kind = tree[0]
    if kind in ("farkas", "mass"):
        combo = tree[1]
        comb_c = [Fraction(0)] * n
        comb_r = Fraction(0)
        for mult, row in combo:
            assert isinstance(mult, Fraction) and mult >= 0
            assert _is_exact_fraction_row(row, n), f"Non-exact certificate row: {row!r}"
            key = (tuple(row[0]), row[1])
            canon = allowed.get(key)
            assert canon is not None, f"Unauthorized row: {key}"
            for i in range(n):
                comb_c[i] += mult * canon[0][i]
            comb_r += mult * canon[1]
        if kind == "farkas":
            assert all(c >= 0 for c in comb_c) and comb_r < 0
        else:
            assert all(comb_c[i] >= weight[i] for i in range(n)) and comb_r < target
        return True
    elif kind == "branch":
        _, var, z_tree, o_tree = tree
        assert 0 <= var < n
        assert all(v != var for v, _ in fixed)
        return (
            check_rational_tree(z_tree, base_rows, target, weight, fixed + ((var, False),))
            and check_rational_tree(o_tree, base_rows, target, weight, fixed + ((var, True),))
        )
    raise AssertionError(f"Unknown tree node: {kind}")


# ---------------------------------------------------------------------------
# Nine-excess baseline-preserving activation over all 38 connected 4-vertex graphs
# ---------------------------------------------------------------------------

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


def baseline_preserving_reaches_goal(adj, start_excess):
    """BFS allowing only moves that keep every vertex >= 1 pebble (i.e. excess >= 2 to fire)."""
    n = len(adj)
    seen = {start_excess}
    q = deque([start_excess])
    while q:
        cur = q.popleft()
        if max(cur) >= 7 or sum(1 for x in cur if x > 0) >= 4:
            return True, len(seen)
        for u in range(n):
            if cur[u] >= 2:
                for v in adj[u]:
                    nxt = list(cur)
                    nxt[u] -= 2
                    nxt[v] += 1
                    nt = tuple(nxt)
                    if nt not in seen:
                        seen.add(nt)
                        q.append(nt)
    return False, len(seen)


def verify_nine_excess_all_4vertex():
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    conn_count = 0
    checked_states = 0
    # All compositions of 9 into 4 parts
    comps9 = []
    for a in range(10):
        for b in range(10 - a):
            for c in range(10 - a - b):
                comps9.append((a, b, c, 9 - a - b - c))
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(4)]
        for bit, (u, v) in enumerate(pairs):
            if (mask >> bit) & 1:
                adj[u].add(v)
                adj[v].add(u)
        if not is_connected(adj):
            continue
        conn_count += 1
        for ex in comps9:
            ok, vis = baseline_preserving_reaches_goal(adj, ex)
            assert ok, f"Nine-excess failed on adj={adj}, ex={ex}"
            checked_states += vis
    assert conn_count == 38, f"Expected 38 connected labeled 4-vertex graphs, got {conn_count}"

    # Verify 8-excess sharpness witness on P_4: (6, 0, 0, 2)
    p4 = [set() for _ in range(4)]
    for u, v in [(0, 1), (1, 2), (2, 3)]:
        p4[u].add(v)
        p4[v].add(u)
    ok8, states8 = baseline_preserving_reaches_goal(p4, (6, 0, 0, 2))
    assert not ok8 and states8 == 22, f"Expected P4 (6,0,0,2) fail with 22 states, got ok={ok8}, states={states8}"
    return conn_count, len(comps9), states8


# ---------------------------------------------------------------------------
# Budget-clipped clique continuation automaton check
# ---------------------------------------------------------------------------

def clique_win(Bs, Fs, q, R, B, F):
    return (R <= Bs + B) or (R <= Bs + B + q and 2 * R <= 2 * (Bs + B) + Fs + F)


def verify_budget_clip():
    count = 0
    for Bs in range(4):
        for Fs in (0, 1):
            for q in range(4):
                L = max(0, 2 * q - Fs)
                if q == 0:
                    assert L == 0, "At q=0, cap must be 0 even when Fs=1"
                for R in range(6):
                    for B in range(4):
                        for F in range(8):
                            for dB in range(3):
                                for dF in range(5):
                                    lhs = clique_win(Bs, Fs, q, R, B + dB, min(L, F + dF))
                                    rhs = clique_win(Bs, Fs, q, R, B + dB, F + dF)
                                    assert lhs == rhs
                                    count += 1
    return count


# ---------------------------------------------------------------------------
# Main verification suite
# ---------------------------------------------------------------------------

def main():
    print("Paper C2 standalone verifier (Python assertions enabled)")

    # 1. Exact minimal winning demands & spectra on P3, K3, C4, C5, K23
    report_graphs = {}
    for name in ("P3", "K3", "C4", "C5", "K23"):
        G = GRAPHS[name]
        n = G[0]
        dist = bfs_distances(G, 0)
        W = minimal_winning_demands(G, root=0, max_mass=5)
        # Use direct nonwinner top box [0, 2^d - 1]
        L = (0,) * n
        U = tuple(2 ** dist[v] - 1 for v in range(n))
        s_brute = box_enum_spectrum(L, U, W)
        s_cof = cofactor_spectrum(L, U, W)
        s_fac = factorized_spectrum(L, U, W)
        assert s_brute == s_cof == s_fac, f"Mismatch on {name}: {s_brute} vs {s_cof} vs {s_fac}"

        # Check empty-family and zero-demand base cases
        s_empty_b = box_enum_spectrum(L, U, ())
        s_empty_c = cofactor_spectrum(L, U, ())
        assert s_empty_b == s_empty_c
        s_zero_c = cofactor_spectrum(L, U, ((0,) * n,))
        assert s_zero_c == set()

        # Check safe degree truncation and UNKNOWN status
        mc = max(m for m, _ in s_brute) // 2 if s_brute else 1
        sc = max(s for _, s in s_brute) - 1 if s_brute else 1
        sc = max(sc, 0)
        s_trunc_c = cofactor_spectrum(L, U, W, mass_cap=mc, supp_cap=sc)
        s_trunc_b = {(m, s) for (m, s) in s_brute if m <= mc and s <= sc}
        assert s_trunc_c == s_trunc_b
        assert query_truncated(s_trunc_c, mc, sc, mc + 1, 0) == "UNKNOWN_OUT_OF_CAPS"

        # Check semantic soundness of EVERY pair on small box [L, U]
        ranges = [range(lo, hi + 1) for lo, hi in zip(L, U)]
        if name in ("P3", "K3", "C4"):
            for m in range(sum(U) + 1):
                for s in range(n + 1):
                    if (m, s) not in s_cof:
                        for c in itertools.product(*ranges):
                            if sum(c) == m and sum(1 for x in c if x > 0) == s:
                                assert not avoids(W, c)

        # Compute full-box max avoider mass for capacity verification
        max_av_mass = max(m for m, _ in s_brute)
        # Check exact nonwinner count on P3, K3, C4
        report_graphs[name] = (n, len(W), U, len(s_brute), max_av_mass, W)
        print(f"  [{name}] n={n}, U={U}, |W|={len(W)}, |Sigma|={len(s_brute)}, max_avoider_mass={max_av_mass}")

    # 2. Verify P3 incomplete-family present-pair semantics:
    #    Remove (0, 2, 0) from W(P3) -> (2, 1) becomes PRESENT in Sigma, yet IS winning in P3!
    p3_W = report_graphs["P3"][5]
    p3_incomplete = tuple(d for d in p3_W if d != (0, 2, 0))
    p3_U = (0, 2, 3)  # includes (0, 2, 0)
    s_inc_b = box_enum_spectrum((0, 0, 0), (0, 2, 3), p3_incomplete)
    s_inc_c = cofactor_spectrum((0, 0, 0), (0, 2, 3), p3_incomplete)
    assert s_inc_b == s_inc_c and (2, 1) in s_inc_c
    tr = find_winning_trace(GRAPHS["P3"], (0, 2, 0), root=0)
    assert tr == [(1, 0)] and exec_moves(GRAPHS["P3"], (0, 2, 0), tr)[0] == 1
    print("  [semantics] Verified P3 present gap (2,1) under incomplete portfolio still wins via (1,0)")

    # 3. Verify P3 disjoint-coordinate-block factorization & shared-coordinate guardrail
    #    On U=(1,2,4) with the three pure P3 demands {(1,0,0),(0,2,0),(0,0,4)} (omits mixed (0,1,2))
    p3_full_L, p3_full_U = (0, 0, 0), (1, 2, 4)
    p3_full_W = ((1, 0, 0), (0, 2, 0), (0, 0, 4))
    assert box_enum_spectrum(p3_full_L, p3_full_U, p3_full_W) == factorized_spectrum(p3_full_L, p3_full_U, p3_full_W)
    #    Shared coordinate counterexample on [0,1]^2 with {(1,1)}
    shared_b = box_enum_spectrum((0, 0), (1, 1), ((1, 1),))
    naive_prod = spectrum_conv(
        box_enum_spectrum((0, 0), (1, 0), ()),
        box_enum_spectrum((0, 0), (0, 1), ()),
    )
    assert (2, 2) in naive_prod and (2, 2) not in shared_b
    print("  [factorization] Verified P3 3-block convolution & shared-coord counterexample")

    # 4. Verify positive-cover capacity upper bound on P3, K3, C4, C5, K23
    for name, expected_cap in (("P3", 3), ("K3", 2), ("C4", 3), ("C5", 4), ("K23", 4)):
        n, _, U, _, _, W = report_graphs[name]
        M0 = expected_cap + 1
        U_full = (M0,) * n
        s_full = cofactor_spectrum((0,) * n, U_full, W, mass_cap=M0)
        assert not any(m == M0 for m, _ in s_full), f"Expected mass {M0} covered on {name}"
        # Confirm tightness witness at mass expected_cap
        s_prev = cofactor_spectrum((0,) * n, (expected_cap,) * n, W, mass_cap=expected_cap)
        assert any(m == expected_cap for m, _ in s_prev), f"Expected avoider at mass {expected_cap} on {name}"
        print(f"  [capacity] {name}: exact coverage at M0={M0} (tight witness exists at M0-1={expected_cap})")

    # 5. Verify exact spectrum of C5 top box (U=(0,1,3,3,1)) against brute force,
    #    including the incomplete-family mass-5 gap (0,0,2,3,0) -> (5,2).
    c5_L, c5_U = (0, 0, 0, 0, 0), (0, 1, 3, 3, 1)
    c5_W = report_graphs["C5"][5]
    assert len(c5_W) == 11
    for d in c5_W:
        tr = find_winning_trace(GRAPHS["C5"], d, root=0)
        assert tr is not None and exec_moves(GRAPHS["C5"], d, tr)[0] >= 1
    c5_b = box_enum_spectrum(c5_L, c5_U, c5_W)
    c5_c = cofactor_spectrum(c5_L, c5_U, c5_W)
    assert c5_b == c5_c
    # At mass 4, support 3 is absent while supports 2 and 4 are present
    assert (4, 3) not in c5_c and (4, 2) in c5_c and (4, 4) in c5_c
    # Under the mass<=4 subfamily, (5,2) is PRESENT yet (0,0,2,3,0) wins via 2->3->4->0
    c5_W4 = tuple(d for d in c5_W if sum(d) <= 4)
    c5_inc = cofactor_spectrum(c5_L, c5_U, c5_W4)
    assert (5, 2) in c5_inc and (5, 2) not in c5_c
    tr_c5 = find_winning_trace(GRAPHS["C5"], (0, 0, 2, 3, 0), root=0)
    assert tr_c5 is not None and exec_moves(GRAPHS["C5"], (0, 0, 2, 3, 0), tr_c5)[0] >= 1
    print(f"  [C5] |W|={len(c5_W)}, |Sigma|={len(c5_c)}, max_mass={max(m for m,_ in c5_c)}; (4,3) absent; W4 has winning gap (5,2)")

    # 5b. Verify K23 top box: (3,2) absent while (3,1) and (3,3) present; (4,4) present
    k23_L, k23_U = (0, 0, 0, 0, 0), (0, 3, 1, 1, 1)
    k23_W = report_graphs["K23"][5]
    assert len(k23_W) == 8
    k23_c = cofactor_spectrum(k23_L, k23_U, k23_W)
    assert k23_c == box_enum_spectrum(k23_L, k23_U, k23_W)
    assert (3, 2) not in k23_c and (3, 1) in k23_c and (3, 3) in k23_c and (4, 4) in k23_c
    print(f"  [K23] |W|={len(k23_W)}, |Sigma|={len(k23_c)}; (3,2) absent, (3,1)/(3,3)/(4,4) present")

    # 6. Verify C4 full exact winning demand family including (0,0,2,1) and (0,1,2,0)
    c4_W = report_graphs["C4"][5]
    # Check (0, 1, 2, 0) and (0, 0, 2, 1) are present
    assert (0, 1, 2, 0) in c4_W and (0, 0, 2, 1) in c4_W
    # Verify C4 source-band box with source a=2, threshold t=2:
    # dist(2, v): v=0:2, v=1:1, v=2:0, v=3:1; upper_t(v) = 2^dist(v,0)-1 - floor(2/2^dist(2,v))
    # v=1: 1 - 1 = 0; v=3: 1 - 1 = 0; v=2: [2, 3]
    c4_sb_L = (0, 0, 2, 0)
    c4_sb_U = (0, 0, 3, 0)
    assert cofactor_spectrum(c4_sb_L, c4_sb_U, c4_W) == {(2, 1), (3, 1)}
    print("  [source-band] Verified C4 source-band box (a=2, t=2)")

    # 7. Verify rational cofactor tree (small 2-variable example with base rows x0+x1 <= 1)
    r_sum = ((Fraction(1), Fraction(1)), Fraction(1))
    r_x0 = ((Fraction(1), Fraction(0)), Fraction(1))
    r_x1 = ((Fraction(0), Fraction(1)), Fraction(1))
    # Refute x0 + x1 = 2 on {0,1}^2 subject to x0 + x1 <= 1 (mass bound leaf)
    tree_mass = ("mass", [(Fraction(1), r_sum)])
    assert check_rational_tree(tree_mass, [r_sum, r_x0, r_x1], Fraction(2), (Fraction(1), Fraction(1)))
    # Refute x0 + x1 <= 1 with branched Farkas leaf when both x0=1, x1=1 are fixed
    tree_branch = (
        "branch", 0,
        ("mass", [(Fraction(1), ((Fraction(1), Fraction(0)), Fraction(0))), (Fraction(1), r_x1)]),
        ("branch", 1,
            ("mass", [(Fraction(1), r_x0), (Fraction(1), ((Fraction(0), Fraction(1)), Fraction(0)))]),
            ("farkas", [(Fraction(1), r_sum),
                        (Fraction(1), ((Fraction(-1), Fraction(0)), Fraction(-1))),
                        (Fraction(1), ((Fraction(0), Fraction(-1)), Fraction(-1)))]),
        ),
    )
    assert check_rational_tree(tree_branch, [r_sum, r_x0, r_x1], Fraction(2), (Fraction(1), Fraction(1)))
    # Reject float-tainted and marginally infeasible certificates
    r_one = ((Fraction(1),), Fraction(1))
    small = Fraction(2**55 - 1, 2**55)
    big = Fraction(2**54 + 1, 2**54)
    for bad_cert, bad_tgt in (
        (("mass", [(small, ((Fraction(1),), Fraction(1)))]), Fraction(1)),
        (("mass", [(small, ((1.0,), Fraction(1)))]), Fraction(1)),
        (("mass", [(big, ((Fraction(1),), Fraction(1)))]), big),
        (("mass", [(big, ((Fraction(1),), 1.0))]), big),
    ):
        rejected = False
        try:
            check_rational_tree(bad_cert, [r_one], bad_tgt, (bad_tgt,))
        except (AssertionError, TypeError, ValueError):
            rejected = True
        assert rejected, f"Invalid rational certificate was accepted: {bad_cert!r}"
    assert check_rational_tree(("mass", [(Fraction(1), r_one)]), [r_one], Fraction(2), (Fraction(1),))
    print("  [rational-tree] Verified mass-bound, branched Farkas, and float-rejection controls")

    # 8. Verify budget-clipped clique continuation automaton (including q=0, Fs=1)
    clip_checks = verify_budget_clip()
    print(f"  [budget-clip] Passed {clip_checks} continuation checks (incl. q=0, Fs=1 -> L=0)")

    # 9. Verify nine-excess baseline activation on all 38 connected 4-vertex graphs
    conn4, ncomp9, st8 = verify_nine_excess_all_4vertex()
    print(f"  [nine-excess] Passed all {conn4} connected 4-vertex graphs x {ncomp9} excess vectors; P4 (6,0,0,2) fails in {st8} states")

    # 10. Check SOURCES.sha256 (required)
    pkg_dir = Path(__file__).resolve().parent
    manifest = pkg_dir / "SOURCES.sha256"
    assert manifest.is_file(), f"Missing SOURCES.sha256 in {pkg_dir}"
    lines = [ln.strip() for ln in manifest.read_text().splitlines() if ln.strip()]
    assert lines, "SOURCES.sha256 is empty"
    for ln in lines:
        expected_hash, rel_path = ln.split(None, 1)
        target = pkg_dir / rel_path
        assert target.exists(), f"Missing manifest file: {rel_path}"
        actual_hash = hashlib.sha256(target.read_bytes()).hexdigest()
        assert actual_hash == expected_hash, f"Hash mismatch for {rel_path}"
    print(f"  [manifest] Verified {len(lines)} SHA-256 pins in SOURCES.sha256")

    print("ALL VERIFIER CHECKS PASSED.")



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
        'src/PaperC2/Basic.lean',
        'src/PaperC2/Certificates.lean',
        'src/PaperC2/Examples.lean',
        'src/PaperC2/Factorization.lean',
        'src/PaperC2/Orthants.lean',
        'src/PaperC2/RectangleMass.lean',
        'src/PaperC2/Spectrum.lean',
        'src/PaperC2Audit.lean',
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
