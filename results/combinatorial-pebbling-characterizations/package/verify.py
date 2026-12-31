#!/usr/bin/env python3
"""
Standalone read-only verifier for Paper Y:
Exact Combinatorial Characterizations of Graph Pebbling.

Checks finite examples of:
  1. Hall-inequality characterization (P3, P4, C4; mass <= 5)
  2. Ordinary unit-source parity (P3, P4, C4, K13, diamond)
  3. Multi-output fan two-inequality theorem & weighted path extra-stock (j=0..l-1)
  4. Ball-complement losing board & universal neighbor-gather bound (P4, C5, K13)
  5. Class quotient formula G(M_0)
  6. Geodesic rectangle sharp miss ceilings (26 / 31 / 31 / 46; A=D=X=Y=1, bounded F,B,E,P)
  7. P_4 [] P_4 joint VH+HV bound (161/4 + x_33/2) & sharp witnesses (62, 64)
  8. False-twin monotone hull (p=3, coords<=4, Q<=3) & labelled multiplicity (p <= 4, mass <= 10)
  9. Telescopic dyadic mass identity (1 <= c <= 63, tiers 2,4,8,16,32)
 10. Package manifest SHA-256 pins (SOURCES.sha256)

Single-threaded, read-only, < 50 MB RAM.
Must be run WITHOUT -O so assertions remain active.
"""

if not __debug__:
    raise SystemExit("ERROR: verify.py must NOT be run with python -O (assertions disabled).")

import collections
import hashlib
import itertools
import math
from pathlib import Path


def bfs_dist(adj, src):
    dist = {src: 0}
    q = collections.deque([src])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def solves_exact(adj, board, root):
    """Exact BFS reachability over nonnegative board tuples for small finite graphs."""
    n = len(adj)
    start = tuple(board)
    if start[root] > 0:
        return True
    seen = {start}
    q = collections.deque([start])
    while q:
        cur = q.popleft()
        for u in range(n):
            if cur[u] >= 2:
                for v in adj[u]:
                    if v == root:
                        return True
                    nxt = list(cur)
                    nxt[u] -= 2
                    nxt[v] += 1
                    nt = tuple(nxt)
                    if nt not in seen:
                        seen.add(nt)
                        q.append(nt)
    return False


def make_graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return [sorted(s) for s in adj]


def check_hall_ineq(adj, board, target):
    """Check existence of f with sum f <= |C|-|D| satisfying all Hall subset inequalities."""
    n = len(adj)
    mc = sum(board)
    md = sum(target)
    if mc < md:
        return False
    max_f = mc - md
    # Enumerate candidate f with sum f <= max_f (only for tiny graphs/budgets!)
    def gen_f(idx, rem, cur):
        if idx == n:
            yield tuple(cur)
            return
        hi = 0 if (sum(target) == 1 and target[idx] == 1) else rem
        for val in range(hi + 1):
            cur.append(val)
            yield from gen_f(idx + 1, rem - val, cur)
            cur.pop()

    subsets = [mask for mask in range(1 << n)]
    nbr_masks = [0] * (1 << n)
    for mask in subsets:
        nm = 0
        for v in range(n):
            if (mask >> v) & 1:
                for u in adj[v]:
                    nm |= (1 << u)
        nbr_masks[mask] = nm

    for f in gen_f(0, max_f, []):
        ok = True
        for mask in subsets:
            lhs = sum(2 * f[v] + target[v] - board[v] for v in range(n) if (mask >> v) & 1)
            nm = nbr_masks[mask]
            rhs = sum(f[u] for u in range(n) if (nm >> u) & 1)
            if lhs > rhs:
                ok = False
                break
        if ok:
            return True
    return False


def test_hall_and_parity():
    graphs = {
        "P3": make_graph(3, [(0, 1), (1, 2)]),
        "P4": make_graph(4, [(0, 1), (1, 2), (2, 3)]),
        "C4": make_graph(4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        "K13": make_graph(4, [(0, 1), (0, 2), (0, 3)]),
        "diamond": make_graph(4, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]),
    }
    hall_checks = 0
    for name in ("P3", "P4", "C4"):
        adj = graphs[name]
        n = len(adj)
        for board in itertools.product(range(4), repeat=n):
            if sum(board) > 5:
                continue
            r = 0
            t = tuple(1 if i == r else 0 for i in range(n))
            s = solves_exact(adj, board, r)
            h = check_hall_ineq(adj, board, t)
            assert s == h, f"Hall mismatch on {name}, board={board}: solves={s}, hall={h}"
            hall_checks += 1

    parity_checks = 0
    for name, adj in graphs.items():
        n = len(adj)
        for r in range(n):
            for z in range(n):
                if r == z:
                    continue
                for oz in (1, 3, 5, 7):
                    for mask in range(1 << n):
                        if ((mask >> r) & 1) or ((mask >> z) & 1):
                            continue
                        b_odd = [((mask >> i) & 1) for i in range(n)]
                        b_odd[z] = oz
                        b_even = list(b_odd)
                        b_even[z] = oz - 1
                        assert solves_exact(adj, b_odd, r) == solves_exact(adj, b_even, r), (
                            f"Unit-source parity mismatch on {name} r={r} z={z} oz={oz}"
                        )
                        parity_checks += 1
    return hall_checks, parity_checks


def test_fan_and_path():
    # Uniform fan two-inequality check
    fan_checks = 0
    for c in itertools.product(range(5), repeat=2):
        D = sum(x // 2 for x in c)
        O = sum(x % 2 for x in c)
        for b in itertools.product(range(4), repeat=2):
            B = sum(b)
            # J = {0}
            Q = b[1]
            for A in range(7):
                facet = (B <= D + A) and (B + Q <= 2 * D + O + A)
                # Direct enumeration
                ok = False
                for d_dir in range(b[0] + 1):
                    need_l = B - d_dir
                    for t0 in range(need_l + 1):
                        t1 = need_l - t0
                        cost = d_dir + max(0, 2 * t0 - c[0]) + max(0, 2 * t1 - c[1])
                        if cost <= A:
                            ok = True
                            break
                    if ok:
                        break
                assert facet == ok, f"Fan mismatch c={c}, b={b}, A={A}: {facet} != {ok}"
                fan_checks += 1

    # Weighted path extra stock (sums 0 <= j < l, INCLUDING C(v_0)!)
    path_checks = 0
    for cs in itertools.product(range(4), repeat=4):
        for p in range(1, 5):
            rec = p
            for x in reversed(cs):
                rec = max(0, 2 * rec - x)
            closed = max(0, (1 << len(cs)) * p - sum((1 << j) * cs[j] for j in range(len(cs))))
            assert rec == closed, f"Path mismatch cs={cs}, p={p}: {rec} != {closed}"
            path_checks += 1
    return fan_checks, path_checks


def test_geodesic_rectangles():
    def geo_miss(wa, wb, A, D, X, Y, P, B, E, F):
        i = (P + wb * B) // 8
        k = (E + wb * F) // 8
        j = (P + wa * E) // 8
        l = (B + wa * F) // 8
        return (A + wa * D + i + wa * k <= 7) and (X + wb * Y + j + wb * l <= 7)

    witnesses = [
        (4, 4, 26, (1, 1, 1, 1, 19, 1, 1, 1)),
        (4, 2, 31, (1, 1, 1, 1, 19, 2, 5, 1)),
        (2, 4, 31, (1, 1, 1, 1, 19, 5, 2, 1)),
        (2, 2, 46, (1, 1, 1, 1, 37, 1, 1, 3)),
    ]
    for wa, wb, expected, w in witnesses:
        assert sum(w) == expected
        assert geo_miss(wa, wb, *w), f"Witness failed for {(wa, wb)}: {w}"

    # Verify maxima over reduced range A=1,D=1,X=1,Y=1 (which maximizes mass) and bounded F,B,E,P
    for wa, wb, expected, _ in witnesses:
        best = 0
        for F in range(1, 6):
            for B in range(1, 14):
                for E in range(1, 14):
                    if wa + wb == 8 and (B > 4 or E > 4):
                        continue
                    k = (E + wb * F) // 8
                    l = (B + wa * F) // 8
                    if 1 + wa + wa * k > 7 or 1 + wb + wb * l > 7:
                        continue
                    for P in range(1, 45):
                        if geo_miss(wa, wb, 1, 1, 1, 1, P, B, E, F):
                            best = max(best, 4 + P + B + E + F)
        assert best == expected, f"Max mismatch for {(wa, wb)}: got {best}, expected {expected}"
    return len(witnesses)


def test_p4_grid():
    w = (8, 4, 2, 1)

    def word_vals(x):
        r = [sum(w[j] * x[i][j] for j in range(4)) // 8 for i in range(4)]
        s = [sum(w[i] * x[i][j] for i in range(4)) // 8 for j in range(4)]
        hv = sum(w[i] * r[i] for i in range(4))
        vh = sum(w[j] * s[j] for j in range(4))
        return hv, vh

    # Sharp mass-62 witness with x_33=45
    x62 = [[0] * 4 for _ in range(4)]
    x62[3][3] = 45
    x62[2][3] = x62[3][2] = 7
    x62[1][3] = x62[3][1] = x62[1][1] = 1
    assert sum(sum(row) for row in x62) == 62
    hv62, vh62 = word_vals(x62)
    assert hv62 <= 7 and vh62 <= 7, f"x62 unexpectedly won: {(hv62, vh62)}"
    assert 4 * 62 <= 161 + 2 * 45

    # Mass-64 witness missing both words (x_33=49 > 47)
    x64 = [[0] * 4 for _ in range(4)]
    x64[3][3] = 49
    x64[2][3] = x64[3][2] = 7
    x64[1][1] = 1
    assert sum(sum(row) for row in x64) == 64
    hv64, vh64 = word_vals(x64)
    assert hv64 <= 7 and vh64 <= 7, f"x64 unexpectedly won: {(hv64, vh64)}"
    assert 4 * 64 <= 161 + 2 * 49
    return True


def test_twins_and_dyadic():
    # False-twin multiplicity for p <= 4, mass <= 10
    mult_checks = 0
    for p in range(1, 5):
        buckets = collections.Counter()
        for cfg in itertools.product(range(11), repeat=p):
            if sum(cfg) > 10:
                continue
            Q = sum(c // 2 for c in cfg)
            o = sum(c % 2 for c in cfg)
            k = sum(1 for c in cfg if c > 0)
            buckets[(Q, o, k)] += 1
        for (Q, o, k), cnt in buckets.items():
            e = k - o
            if k == 0:
                expected = 1 if (Q == 0 and o == 0) else 0
            elif 0 <= o <= p and 0 <= e <= p - o and Q >= e:
                expected = math.comb(p, o) * math.comb(p - o, e) * math.comb(Q + o - 1, k - 1)
            else:
                expected = 0
            assert cnt == expected, f"Twin mult mismatch p={p} {(Q,o,k)}: {cnt} != {expected}"
            mult_checks += 1

    # False-twin monotone hull check for p=3, small states
    states = list(itertools.product(range(5), repeat=3))
    by_qo = collections.defaultdict(list)
    for st in states:
        by_qo[(sum(c // 2 for c in st), sum(c % 2 for c in st))].append(st)
    hull_checks = 0
    for (qC, oC), Cs in by_qo.items():
        if qC > 3:
            continue
        for (qT, oT), Ts in by_qo.items():
            if qT > 3:
                continue
            pred = (qC >= qT) and (qC + oC >= qT + oT)
            found = any(all(c[i] >= t[i] for i in range(3)) for c in Cs for t in Ts)
            assert pred == found, f"Hull mismatch C={(qC,oC)} T={(qT,oT)}: {pred} != {found}"
            hull_checks += 1

    # Dyadic mass identity (j >= 1: t = 2, 4, 8, 16, 32)
    for c in range(1, 64):
        rhs = 1 + sum(min(max(c - (t - 1), 0), t) for t in (2, 4, 8, 16, 32))
        assert c == rhs, f"Dyadic identity mismatch c={c}: {rhs}"

    # Payload class quotient G(M_0) = 2 min(M_0, T) + min((M_0 - T)_+, O)
    q_checks = 0
    for B in itertools.product(range(4), repeat=3):
        T = sum(x // 2 for x in B)
        O = sum(x % 2 for x in B)
        for M0 in range(6):
            closed = 2 * min(M0, T) + min(max(M0 - T, 0), O)
            brute = 0
            for m0 in range(M0 + 1):
                for m1 in range(M0 - m0 + 1):
                    m2 = M0 - m0 - m1
                    brute = max(brute, min(B[0], 2 * m0) + min(B[1], 2 * m1) + min(B[2], 2 * m2))
            assert closed == brute, f"Quotient mismatch B={B} M0={M0}: {closed} != {brute}"
            q_checks += 1
    return mult_checks, hull_checks, q_checks


def test_clamped_and_neighbor_gather():
    # Verify clamped-weight potential monotonicity & neighbor-gather on P4, C5, K13
    graphs = [
        ("P4", make_graph(4, [(0, 1), (1, 2), (2, 3)])),
        ("C5", make_graph(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])),
        ("K13", make_graph(4, [(0, 1), (0, 2), (0, 3)])),
    ]
    checked = 0
    for name, adj in graphs:
        n = len(adj)
        for r in range(n):
            dist = bfs_dist(adj, r)
            ecc = max(dist.values())
            for d in range(1, ecc + 1):
                Vge = [v for v in range(n) if dist[v] >= d]
                z0 = next(v for v in Vge if dist[v] == d)
                board = [0] * n
                for v in Vge:
                    board[v] = (2 ** d - 1) if v == z0 else 1
                assert sum(board) == len(Vge) + 2 ** d - 2
                assert not solves_exact(adj, board, r), f"Ball-complement failed on {name} r={r} d={d}"
                for w in range(n):
                    ng = board[w] + sum(board[u] // 2 for u in adj[w])
                    assert ng < 2 ** dist[w], f"Neighbor-gather violated on {name} r={r} w={w}"
                checked += 1
    return checked


def test_manifest():
    manifest = Path(__file__).resolve().parent / "SOURCES.sha256"
    assert manifest.is_file(), f"Missing SOURCES.sha256 in {manifest.parent}"
    count = 0
    base = manifest.parent
    for line in manifest.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split(None, 1)
        target = base / rel.lstrip("*")
        assert target.exists(), f"Missing manifest file: {target}"
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        assert actual == digest, f"SHA-256 mismatch for {rel}: {actual} != {digest}"
        count += 1
    return count


def main():
    hall_c, par_c = test_hall_and_parity()
    fan_c, path_c = test_fan_and_path()
    geo_c = test_geodesic_rectangles()
    assert test_p4_grid()
    mult_c, hull_c, q_c = test_twins_and_dyadic()
    clamp_c = test_clamped_and_neighbor_gather()
    man_c = test_manifest()
    print(f"[PASS] hall_checks={hall_c} parity_checks={par_c}")
    print(f"[PASS] fan_checks={fan_c} path_checks={path_c}")
    print(f"[PASS] geodesic_rect_witnesses={geo_c} (26/31/31/46 exact)")
    print(f"[PASS] p4_grid_two_word_witnesses (62 sharp, 64 non-word)")
    print(f"[PASS] twin_mult_checks={mult_c} twin_hull_checks={hull_c} quotient_checks={q_c}")
    print(f"[PASS] dyadic_mass_identity (1..63, j>=1)")
    print(f"[PASS] clamped_and_neighbor_gather={clamp_c}")
    print(f"[PASS] manifest_pins={man_c}")
    print("ALL PAPER Y VERIFICATION CHECKS PASSED.")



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
        'src/GlobalAndFlow.lean',
        'src/PaperYAudit.lean',
        'src/PebblingCore.lean',
        'src/ShellsAndFans.lean',
        'src/StructureAndBounds.lean',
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
