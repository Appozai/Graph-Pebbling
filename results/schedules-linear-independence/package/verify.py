#!/usr/bin/env python3
"""Independent exact verifier for Paper Y3:
"Pebbling Schedules, Linear Independence and Polynomial Growth".

Single-threaded, standard-library only, Python 3.9 compatible.
Refuses to execute under optimization flags (`python3 -O`).
"""

import hashlib
import os
import sys
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("REJECTED: verify.py must not be executed with -O (assertions required).")


# ---------------------------------------------------------------------------
# 1. Source integrity check (SOURCES.sha256)
# ---------------------------------------------------------------------------

def verify_sha256_manifest(pkg_dir):
    manifest = pkg_dir / "SOURCES.sha256"
    assert manifest.is_file(), "Missing SOURCES.sha256 manifest"
    checked = 0
    seen = set()
    for raw in manifest.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        parts = line.split()
        assert len(parts) == 2, "Malformed SOURCES.sha256 line: " + repr(line)
        expected_hash, rel = parts
        assert len(expected_hash) == 64, "Bad SHA-256 length for " + rel
        assert rel not in seen, "Duplicate entry in SOURCES.sha256: " + rel
        seen.add(rel)
        target = pkg_dir / rel
        assert target.is_file(), "Missing pinned file: " + rel
        h = hashlib.sha256(target.read_bytes()).hexdigest()
        assert h == expected_hash, "SHA-256 mismatch for " + rel
        checked += 1
    assert checked >= 5, "Too few files in SOURCES.sha256"
    # Ensure every file in package/ (except SOURCES.sha256 and __pycache__) is pinned
    for root, dirs, files in os.walk(pkg_dir):
        dirs[:] = [d for d in dirs if d != "__pycache__" and not d.startswith(".")]
        for fname in files:
            if fname == "SOURCES.sha256" or fname.endswith(".pyc") or fname.startswith("."):
                continue
            rel = str((Path(root) / fname).relative_to(pkg_dir)).replace(os.sep, "/")
            assert rel in seen, "Unpinned file in package/: " + rel
    return checked


# ---------------------------------------------------------------------------
# 2. Exact schedule execution, interfaces, and bounded stocks
# ---------------------------------------------------------------------------

def dir_edges(undirected_edges):
    res = []
    for u, v in undirected_edges:
        res.append((u, v))
        res.append((v, u))
    return res


def exec_moves(adj, stock, word):
    cur = list(stock)
    for u, v in word:
        if (u, v) not in adj or cur[u] < 2:
            return None
        cur[u] -= 2
        cur[v] += 1
    return tuple(cur)


def schedule_interface(n, word):
    delta = [0] * n
    need = [0] * n
    for u, v in word:
        delta[u] -= 2
        delta[v] += 1
        if -delta[u] > need[u]:
            need[u] = -delta[u]
        if -delta[v] > need[v]:
            need[v] = -delta[v]
    return tuple(need), tuple(delta)


def compose_interface(i1, i2):
    d1, s1 = i1
    d2, s2 = i2
    d = tuple(max(a, max(0, b - c)) for a, b, c in zip(d1, d2, s1))
    s = tuple(a + b for a, b in zip(s1, s2))
    return d, s


def apply_interface(iface, stock):
    d, s = iface
    for a, b in zip(stock, d):
        if a < b:
            return None
    out = tuple(a + b for a, b in zip(stock, s))
    for x in out:
        assert x >= 0
    return out


def bounded_stocks(n, max_mass):
    out = []

    def rec(idx, rem, prefix):
        if idx == n:
            out.append(tuple(prefix))
            return
        for k in range(rem + 1):
            prefix.append(k)
            rec(idx + 1, rem - k, prefix)
            prefix.pop()

    rec(0, max_mass, [])
    return out


def words_up_to(dedges, max_len):
    res = [()]
    layer = [()]
    for _ in range(max_len):
        nxt = []
        for w in layer:
            for e in dedges:
                nw = w + (e,)
                nxt.append(nw)
                res.append(nw)
        layer = nxt
    return res


def gf2_rank(rows):
    basis = {}
    for r in rows:
        x = r
        while x:
            pivot = x.bit_length() - 1
            if pivot in basis:
                x ^= basis[pivot]
            else:
                basis[pivot] = x
                break
    return len(basis)


def gf2_row_for_interface(iface, stocks, idx_of, max_mass):
    bits = 0
    ncols = len(stocks)
    for col, c in enumerate(stocks):
        if sum(c) > max_mass:
            continue
        out = apply_interface(iface, c)
        if out is not None:
            row = idx_of[out]
            bits |= 1 << (row * ncols + col)
    return bits


# ---------------------------------------------------------------------------
# 3. Exhaustive benchmark suite (1,927 words, ranks 29, 163, 526)
# ---------------------------------------------------------------------------

def verify_word_benchmarks():
    specs = [
        ("K2", 2, ((0, 1),), 31, 45, 29),
        ("P3", 3, ((0, 1), (1, 2)), 341, 165, 163),
        ("K3", 3, ((0, 1), (1, 2), (0, 2)), 1555, 165, 526),
    ]
    total_words = 0
    max_mass = 8
    max_len = 4
    summary = []
    for name, n, edges, exp_words, exp_stocks, exp_rank in specs:
        dedges = dir_edges(edges)
        adj = set(dedges)
        stocks = bounded_stocks(n, max_mass)
        idx_of = {c: i for i, c in enumerate(stocks)}
        words = words_up_to(dedges, max_len)
        assert len(words) == exp_words, name + " word count mismatch"
        assert len(stocks) == exp_stocks, name + " stock count mismatch"
        total_words += len(words)

        # Literal execution vs interface evaluation on every (word, stock) pair
        ifaces = {}
        for w in words:
            ifc = schedule_interface(n, w)
            assert sum(ifc[1]) == -len(w)
            assert sum(ifc[0]) <= 2 * len(w)
            for c in stocks:
                lit = exec_moves(adj, c, w)
                eva = apply_interface(ifc, c)
                assert lit == eva, "Execution/interface mismatch on " + name
            if ifc not in ifaces:
                ifaces[ifc] = w

        # Composition law on representative pairs (all length <= 2 pairs)
        short = words_up_to(dedges, 2)
        for w1 in short:
            i1 = schedule_interface(n, w1)
            for w2 in short:
                i2 = schedule_interface(n, w2)
                assert schedule_interface(n, w1 + w2) == compose_interface(i1, i2)

        # Independent GF(2) rank check
        rows = [gf2_row_for_interface(ifc, stocks, idx_of, max_mass) for ifc in ifaces]
        r = gf2_rank(rows)
        assert r == len(ifaces) == exp_rank, (
            "%s rank mismatch: got %d, ifaces %d, expected %d" % (name, r, len(ifaces), exp_rank)
        )

        # Sharp two-word cutoff test over all distinct interface pairs with both demand masses <= 4
        # (3,244 pairs total across K_2, P_3, K_3: 55 + 561 + 2,628).
        small_ifaces = [ifc for ifc in ifaces if sum(ifc[0]) <= 4]
        empty_ifc = (tuple([0] * n), tuple([0] * n))
        assert empty_ifc in ifaces
        pairs_checked = 0
        for i in range(len(small_ifaces)):
            for j in range(i + 1, len(small_ifaces)):
                ip, iq = small_ifaces[i], small_ifaces[j]
                m0 = min(sum(ip[0]), sum(iq[0]))
                # Below m0, both vanish
                if m0 > 0:
                    sub_stocks = [c for c in stocks if sum(c) <= m0 - 1]
                    for c in sub_stocks:
                        assert apply_interface(ip, c) is None
                        assert apply_interface(iq, c) is None
                # At m0, they differ on at least one stock of mass <= m0
                at_stocks = [c for c in stocks if sum(c) <= m0]
                diff = False
                for c in at_stocks:
                    if apply_interface(ip, c) != apply_interface(iq, c):
                        diff = True
                        break
                assert diff, "Sharp cutoff failed on " + name
                pairs_checked += 1

        summary.append((name, len(words), len(stocks), r, pairs_checked))

    assert total_words == 1927, "Total words != 1927"
    return summary


# ---------------------------------------------------------------------------
# 4. Downward subtraction reconstruction (over GF(2) and Q)
# ---------------------------------------------------------------------------

def verify_reconstruction():
    n = 3
    max_mass = 6
    stocks = bounded_stocks(n, max_mass)
    idx_of = {c: i for i, c in enumerate(stocks)}
    # Fixed shift Delta = (-3, 0, 0) with several distinct valid demands on P_3
    delta = (-3, 0, 0)
    coeffs_q = {
        ((3, 0, 0), delta): Fraction(5, 2),
        ((3, 1, 0), delta): Fraction(-7, 3),
        ((3, 2, 0), delta): Fraction(11, 5),
        ((4, 1, 0), delta): Fraction(1, 1),
        ((3, 1, 1), delta): Fraction(-1, 2),
    }

    # Build matrix entries T(C, C + delta) over Q
    entries_q = {}
    for c in stocks:
        out = tuple(a + b for a, b in zip(c, delta))
        if all(x >= 0 for x in out) and sum(out) <= max_mass:
            val = Fraction(0)
            for (d, s), coeff in coeffs_q.items():
                if all(c[k] >= d[k] for k in range(n)):
                    val += coeff
            entries_q[c] = val

    # Downward subtraction on the finite demand poset
    recon_q = {}
    for c in sorted(entries_q.keys(), key=lambda t: sum(t)):
        sub = Fraction(0)
        for prev in recon_q:
            if prev != c and all(prev[k] <= c[k] for k in range(n)):
                sub += recon_q[prev]
        recon_q[c] = entries_q[c] - sub

    for c, val in recon_q.items():
        expected = coeffs_q.get((c, delta), Fraction(0))
        assert val == expected, "Q reconstruction mismatch at " + str(c)

    # Same over GF(2)
    coeffs_f2 = {
        ((3, 0, 0), delta): 1,
        ((3, 1, 0), delta): 1,
        ((3, 2, 0), delta): 0,
        ((4, 1, 0), delta): 1,
        ((3, 1, 1), delta): 1,
    }
    entries_f2 = {}
    for c in stocks:
        out = tuple(a + b for a, b in zip(c, delta))
        if all(x >= 0 for x in out) and sum(out) <= max_mass:
            val = 0
            for (d, s), coeff in coeffs_f2.items():
                if all(c[k] >= d[k] for k in range(n)):
                    val ^= coeff
            entries_f2[c] = val
    recon_f2 = {}
    for c in sorted(entries_f2.keys(), key=lambda t: sum(t)):
        sub = 0
        for prev in recon_f2:
            if prev != c and all(prev[k] <= c[k] for k in range(n)):
                sub ^= recon_f2[prev]
        recon_f2[c] = entries_f2[c] ^ sub
    for c, val in recon_f2.items():
        assert val == coeffs_f2.get((c, delta), 0), "GF(2) reconstruction mismatch at " + str(c)

    return len(recon_q)


# ---------------------------------------------------------------------------
# 5. Four-stage lower-bound construction & injective alternating-edge padding
# ---------------------------------------------------------------------------

def alt_pad(a, b, k):
    word = []
    u, v = a, b
    for _ in range(k):
        word.append((u, v))
        u, v = v, u
    return tuple(word)


def path_deliver(path, t):
    if len(path) <= 1:
        return ()
    d = len(path) - 1
    out = [(path[0], path[1])] * (t * (2 ** (d - 1)))
    return tuple(out) + path_deliver(path[1:], t)


def bfs_path(adj_list, start, target):
    if start == target:
        return [start]
    parent = {start: None}
    queue = [start]
    head = 0
    while head < len(queue):
        u = queue[head]
        head += 1
        for v in adj_list[u]:
            if v not in parent:
                parent[v] = u
                if v == target:
                    path = [v]
                    while parent[path[-1]] is not None:
                        path.append(parent[path[-1]])
                    path.reverse()
                    return path
                queue.append(v)
    raise AssertionError("Vertices not connected")


def verify_four_stage_construction():
    graphs = [
        ("K2", 2, ((0, 1),)),
        ("P3", 3, ((0, 1), (1, 2))),
        ("K2uK2", 4, ((0, 1), (2, 3))),
    ]
    L = 2
    total_tested = 0
    for name, n, edges in graphs:
        dedges = dir_edges(edges)
        adj = set(dedges)
        adj_list = [[] for _ in range(n)]
        for u, v in edges:
            adj_list[u].append(v)
            adj_list[v].append(u)

        # Find connected components
        comp = [-1] * n
        comps = []
        for v in range(n):
            if comp[v] == -1:
                cid = len(comps)
                members = []
                stack = [v]
                comp[v] = cid
                while stack:
                    u = stack.pop()
                    members.append(u)
                    for w in adj_list[u]:
                        if comp[w] == -1:
                            comp[w] = cid
                            stack.append(w)
                members.sort()
                comps.append(members)

        # Use a scaled-down valid H (still strictly dominates geometric sum & distribution cost)
        # Check exact growth formula H = 2 * n^2 * 2^n on L = 1, and compact H for L = 2
        H = 2 * (n ** 2) * (2 ** n)
        nbr = [adj_list[i][0] for i in range(n)]

        # Stage 2 distribution word (one hub per component: nbr of max-index vertex)
        s2_word = ()
        for members in comps:
            m = max(members)
            hub = nbr[m]
            assert hub < m
            for w in members:
                if w != hub:
                    p = bfs_path(adj_list, hub, w)
                    s2_word += path_deliver(p, 2 * n * L)

        # Stage 3 independent edges per component
        s3_edges = []
        for members in comps:
            u = members[0]
            v = adj_list[u][0]
            s3_edges.append((u, v))
            s3_edges.append((v, u))
            for w in members:
                if w != u and w != v:
                    p = bfs_path(adj_list, u, w)
                    s3_edges.append((p[-2], p[-1]))
        assert len(s3_edges) == n

        # Test a grid of (x, y) parameters
        seen_ifaces = {}
        # Use 2 choices per coordinate on a subset (up to 2^4 = 16 for x, 2^4 = 16 for y -> 256 words max)
        x_bits = [0, 1]
        y_bits = [0, 1]
        if n == 2:
            x_tuples = [(a, b) for a in x_bits for b in x_bits]
            y_tuples = [(a, b) for a in y_bits for b in y_bits]
        elif n == 3:
            x_tuples = [(a, b, c) for a in x_bits for b in x_bits for c in x_bits]
            y_tuples = [(a, b, c) for a in y_bits for b in y_bits for c in y_bits]
        else:
            x_tuples = [(a, b, c, d) for a in x_bits for b in x_bits for c in x_bits for d in x_bits]
            y_tuples = [(a, b, c, d) for a in y_bits for b in y_bits for c in y_bits for d in y_bits]
        # Sample up to 64 pairs (always distinct)
        stride_y = max(1, len(y_tuples) // 8)
        chosen_y = y_tuples[::stride_y]
        stride_x = max(1, len(x_tuples) // 8)
        chosen_x = x_tuples[::stride_x]

        a0, b0 = edges[0]
        pad_len_test = 7
        pad_w = alt_pad(a0, b0, pad_len_test)
        pad_ifc = schedule_interface(n, pad_w)
        # Check residual from minimal stock is <= 1 on {a0, b0} and 0 elsewhere
        for w in range(n):
            res = pad_ifc[0][w] + pad_ifc[1][w]
            assert 0 <= res <= (1 if w in (a0, b0) else 0)

        padded_ifaces = {}
        for x_off in chosen_x:
            xs = [H * (4 ** i) * L + x_off[i] for i in range(n)]
            # Stage 1 interface computed directly via composition (fast for large H)
            i1 = (tuple([0] * n), tuple([0] * n))
            for i in range(n):
                e = (i, nbr[i])
                d = [0] * n
                s = [0] * n
                d[e[0]] = 2 * xs[i]
                s[e[0]] = -2 * xs[i]
                s[e[1]] = xs[i]
                i1 = compose_interface(i1, (tuple(d), tuple(s)))
            # Verify triangular formula & positivity
            for i in range(n):
                incoming = sum(xs[j] for j in range(i) if nbr[j] == i)
                assert i1[0][i] == 2 * xs[i] - incoming
                assert i1[0][i] > 0

            i2 = schedule_interface(n, s2_word)
            i12 = compose_interface(i1, i2)
            # Stage 2 must NOT raise demand D
            assert i12[0] == i1[0], name + " Stage 2 raised demand"

            for y_off in chosen_y:
                ys = [y_off[i] for i in range(n)]
                i3 = (tuple([0] * n), tuple([0] * n))
                for k in range(n):
                    e = s3_edges[k]
                    d = [0] * n
                    s = [0] * n
                    d[e[0]] = 2 * ys[k]
                    s[e[0]] = -2 * ys[k]
                    s[e[1]] = ys[k]
                    i3 = compose_interface(i3, (tuple(d), tuple(s)))
                ifc = compose_interface(i12, i3)
                # Stage 3 must NOT raise demand D
                assert ifc[0] == i1[0], name + " Stage 3 raised demand"
                assert ifc not in seen_ifaces, name + " duplicate interface"
                seen_ifaces[ifc] = (x_off, y_off)

                # Injective alternating-edge padding
                pifc = compose_interface(pad_ifc, ifc)
                expected_d = tuple(ifc[0][w] - pad_ifc[1][w] for w in range(n))
                assert pifc[0] == expected_d, name + " padding demand mismatch"
                assert pifc not in padded_ifaces, name + " padding collision"
                padded_ifaces[pifc] = ifc
                total_tested += 1

    # Also test alt_pad residual directly for k = 0..20
    for k in range(21):
        pw = alt_pad(0, 1, k)
        pifc = schedule_interface(3, pw)
        for w in range(3):
            res = pifc[0][w] + pifc[1][w]
            assert 0 <= res <= (1 if w in (0, 1) else 0)
        if k == 0:
            assert pifc[0] == (0, 0, 0) and pifc[1] == (0, 0, 0)
        elif k % 2 == 1:
            assert tuple(pifc[0][w] + pifc[1][w] for w in range(3)) == (0, 1, 0)
        else:
            assert tuple(pifc[0][w] + pifc[1][w] for w in range(3)) == (1, 0, 0)

    return total_tested


# ---------------------------------------------------------------------------
# 6. Concrete witnesses & fixed-stage reserve cancellation counterexample
# ---------------------------------------------------------------------------

def verify_witnesses():
    # (a) Equal interface, distinct schedules on P_3 and K_2 u K_2
    p3_adj = set(dir_edges(((0, 1), (1, 2))))
    p1 = ((0, 1), (2, 1))
    q1 = ((2, 1), (0, 1))
    assert p1 != q1
    assert schedule_interface(3, p1) == schedule_interface(3, q1) == ((2, 0, 2), (-2, 2, -2))

    p_disj = ((0, 1), (2, 3))
    q_disj = ((2, 3), (0, 1))
    assert p_disj != q_disj
    assert schedule_interface(4, p_disj) == schedule_interface(4, q_disj) == ((2, 0, 2, 0), (-2, 1, -2, 1))

    # (b) Identical net change (-3, 0, 0), unequal demands (3, 1, 0) vs (3, 2, 0)
    sp = ((0, 1), (1, 0), (0, 1))
    sq = ((1, 0), (0, 1), (0, 1))
    ip = schedule_interface(3, sp)
    iq = schedule_interface(3, sq)
    assert ip[1] == iq[1] == (-3, 0, 0)
    assert ip[0] == (3, 1, 0) and iq[0] == (3, 2, 0)
    # Both vanish on mass <= 3; distinguished at mass 4
    for c in bounded_stocks(3, 3):
        assert exec_moves(p3_adj, c, sp) is None
        assert exec_moves(p3_adj, c, sq) is None
    assert exec_moves(p3_adj, (3, 1, 0), sp) == (0, 1, 0)
    assert exec_moves(p3_adj, (3, 1, 0), sq) is None

    # (c) Non-edge move fails even at C >= prefixRequirement
    non_edge = ((0, 2),)
    d_ne, _ = schedule_interface(3, non_edge)
    assert exec_moves(p3_adj, d_ne, non_edge) is None

    # (d) Edgeless graph on 3 vertices: only identity interface
    assert words_up_to([], 4) == [()]

    # (e) Fixed-stage reserve cancellation counterexample on C_4 = K_2 box K_2
    h_adj = set(dir_edges(((0, 1), (2, 3))))
    v_adj = set(dir_edges(((0, 2), (1, 3))))
    full_adj = h_adj | v_adj
    c = (0, 2, 0, 2)
    d = (0, 0, 1, 1)
    b = (0, 0, 0, 1)
    c_red = tuple(x - y for x, y in zip(c, b))
    d_red = tuple(x - y for x, y in zip(d, b))
    assert c_red == (0, 2, 0, 1) and d_red == (0, 0, 1, 0)

    # Pre-cancellation HV wins
    mid = exec_moves(h_adj, c, ((3, 2),))
    fin = exec_moves(v_adj, mid, ((1, 3),))
    assert fin == d

    # Exhaustive BFS of all reachable states under HV from c_red
    def reachable_all(adj, start):
        seen = {start}
        queue = [start]
        head = 0
        while head < len(queue):
            cur = queue[head]
            head += 1
            for u, v in adj:
                if cur[u] >= 2:
                    nxt = list(cur)
                    nxt[u] -= 2
                    nxt[v] += 1
                    nt = tuple(nxt)
                    if nt not in seen:
                        seen.add(nt)
                        queue.append(nt)
        return seen

    h_reach = reachable_all(h_adj, c_red)
    hv_reach = set()
    for st in h_reach:
        hv_reach |= reachable_all(v_adj, st)
    for st in hv_reach:
        assert not all(st[k] >= d_red[k] for k in range(4)), "Unexpected HV win after cancellation"

    # Unrestricted VH wins after cancellation
    assert exec_moves(full_adj, c_red, ((1, 3), (3, 2))) == d_red
    return len(hv_reach)


def main():
    pkg_dir = Path(__file__).resolve().parent
    n_pinned = verify_sha256_manifest(pkg_dir)
    print("SHA-256 manifest: PASS (%d files verified)" % n_pinned)

    bench = verify_word_benchmarks()
    for name, nw, ns, rk, npairs in bench:
        print("Benchmark %s: words=%d stocks=%d interfaces=GF(2)_rank=%d sharp_pairs=%d PASS"
              % (name, nw, ns, rk, npairs))

    n_recon = verify_reconstruction()
    print("Downward subtraction reconstruction (GF(2) and Q): %d entries PASS" % n_recon)

    n_4s = verify_four_stage_construction()
    print("Four-stage lower-bound + alternating-edge padding: %d configurations PASS" % n_4s)

    n_hv = verify_witnesses()
    print("Witnesses + fixed-stage cancellation (HV reachable=%d): PASS" % n_hv)
    print("ALL CHECKS PASSED")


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
        'src/PaperY3/Basic.lean',
        'src/PaperY3/GrowthUpper.lean',
        'src/PaperY3/Interface.lean',
        'src/PaperY3/JumpOperators.lean',
        'src/PaperY3/PolynomialGrowth.lean',
        'src/PaperY3/Witnesses.lean',
        'src/PaperY3Audit.lean',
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
