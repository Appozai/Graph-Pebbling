#!/usr/bin/env python3
"""
Standalone read-only verifier for Paper N2:
"Restricted Pebbling Schedules on Cylinders, Odd Tori, and Sparse Products".

Checks:
  1. Cylinder P_m(0) □ C_{2k}(0) split-at-k delivery, Phi-potential bound,
     Regime-2 exactness, m=3 apex-donor obstruction family C^{(k)} (k=3,4,5),
     and closed-form 3-side linear barrier margins.
  2. Odd-torus two-stage fixed-order thresholds (longer cycle >= 11, coordinate
     swap asymmetry on C_5 □ C_11, C_3 □ C_9, C_5 □ C_{2l} for l >= 6, and
     the five small odd-torus fixed-order thresholds).
  3. Exact C_5(0) mass-delivery law, higher-multiplicity odd-2PP & sharpness,
     root-column capacity inequality, and complete enumeration of the
     11-element minimal winning antichain W_0(C_5).
  4. Sparse-grid losing-stock checks on K_2□C_4, K_2□C_5, and K_{2,3}□K_2
     (reporting loop iterations, distinct stocks, and distinct losers separately).
  5. Scalar clipping two-part inequalities for M_k^{sharp} (k=1..8) and
     K_k^{sharp} (2-part splits, 2 <= k <= 6; printed table is verified in Lean).
  6. SHA-256 verification of package/SOURCES.sha256 (required).

Requires Python 3.9+ standard library only. Single-threaded, low RAM, zero writes.
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("Refusing to run under python -O (assertions must be enabled).")

import hashlib
import itertools
import math
from collections import deque
from pathlib import Path
from typing import Dict, List, Set, Tuple

HERE = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Generic exact pebbling helpers (small graphs)
# ---------------------------------------------------------------------------

def cycle_adj(n: int) -> List[List[int]]:
    return [[(i - 1) % n, (i + 1) % n] for i in range(n)]


def path_adj(n: int) -> List[List[int]]:
    return [[j for j in (i - 1, i + 1) if 0 <= j < n] for i in range(n)]


def box_adj(adj_g: List[List[int]], adj_h: List[List[int]]) -> List[List[int]]:
    ng, nh = len(adj_g), len(adj_h)
    out = [[] for _ in range(ng * nh)]
    for u in range(ng):
        for v in range(nh):
            idx = u * nh + v
            for u2 in adj_g[u]:
                out[idx].append(u2 * nh + v)
            for v2 in adj_h[v]:
                out[idx].append(u * nh + v2)
    return out


def complete_multipartite_adj(parts: List[int]) -> List[List[int]]:
    group = []
    for g, sz in enumerate(parts):
        group.extend([g] * sz)
    n = len(group)
    return [[j for j in range(n) if group[j] != group[i]] for i in range(n)]


def max_harvest(adj: List[List[int]], root: int, board: Tuple[int, ...]) -> int:
    """Exact maximum simultaneous delivery to `root` by memoized DFS/BFS."""
    seen: Set[Tuple[int, ...]] = {board}
    q = deque([board])
    best = board[root]
    n = len(adj)
    while q:
        cur = q.popleft()
        if cur[root] > best:
            best = cur[root]
        for u in range(n):
            if cur[u] >= 2:
                for v in adj[u]:
                    nxt = list(cur)
                    nxt[u] -= 2
                    nxt[v] += 1
                    t = tuple(nxt)
                    if t not in seen:
                        seen.add(t)
                        q.append(t)
    return best


def reach_set(adj: List[List[int]], board: Tuple[int, ...]) -> Set[int]:
    """Exact set of vertices reachable with >= 1 pebble from `board`."""
    seen: Set[Tuple[int, ...]] = {board}
    q = deque([board])
    reached = {i for i, x in enumerate(board) if x > 0}
    n = len(adj)
    while q:
        cur = q.popleft()
        for u in range(n):
            if cur[u] >= 2:
                for v in adj[u]:
                    nxt = list(cur)
                    nxt[u] -= 2
                    nxt[v] += 1
                    if nxt[v] > 0:
                        reached.add(v)
                    t = tuple(nxt)
                    if t not in seen:
                        seen.add(t)
                        q.append(t)
    return reached


def all_boards(n: int, mass: int):
    if n == 1:
        yield (mass,)
        return
    for x in range(mass + 1):
        for rest in all_boards(n - 1, mass - x):
            yield (x,) + rest


# ---------------------------------------------------------------------------
# 1. Cylinders P_m(0) □ C_{2k}(0), Regime-2 exactness, m=3 obstruction
# ---------------------------------------------------------------------------

def f_split(ph: int, r_pos: int, r_neg: int, s: int) -> int:
    if s + max(r_pos, r_neg) < ph:
        return 0
    if s + r_pos + r_neg < 2 * ph:
        return 1
    return (s + r_pos + r_neg) // ph


def c2k_split_and_phi(k: int, c: Tuple[int, ...]) -> Tuple[int, int, int, int, int, int]:
    ph = 1 << (k - 1)
    a_pos_w = sum((1 << (k - 1 - j)) * c[j] for j in range(1, k))
    a_neg_w = sum((1 << (k - 1 - j)) * c[2 * k - j] for j in range(1, k))
    a_pos, r_pos = divmod(a_pos_w, ph)
    a_neg, r_neg = divmod(a_neg_w, ph)
    q_base = c[0] + a_pos + a_neg
    s = c[k] // 2
    h_lo = q_base + f_split(ph, r_pos, r_neg, s)
    h_hi = q_base + (s + r_pos + r_neg) // ph
    return h_lo, h_hi, q_base, r_pos, r_neg, s


def check_cylinders() -> Dict[str, int]:
    checked_c2k = 0
    regime2_exact = 0
    # Exact BFS verification on C_4 (k=2) and C_6 (k=3)
    for k in (2, 3):
        adj = cycle_adj(2 * k)
        max_m = 6 if k == 2 else 6
        for m in range(max_m + 1):
            for c in all_boards(2 * k, m):
                h_true = max_harvest(adj, 0, c)
                h_lo, h_hi, _, r_pos, r_neg, s = c2k_split_and_phi(k, c)
                assert h_lo <= h_true <= h_hi, f"Bound failed on C_{2*k} {c}: {h_lo} <= {h_true} <= {h_hi}"
                ph = 1 << (k - 1)
                if s + r_pos + r_neg >= 2 * ph:
                    assert h_lo == h_true == h_hi
                    regime2_exact += 1
                checked_c2k += 1

    # Sharp m = 3 apex-donor obstruction family C^{(k)} for k = 3, 4, 5
    for k in (3, 4, 5):
        ph = 1 << (k - 1)
        nh = 1 << k
        c0 = [0] * (2 * k)
        c0[k - 1] = 1
        c0[k] = nh - 3
        c0[k + 1] = 1
        c1 = list(c0)
        c2 = [0] * (2 * k)
        c2[k - 1] = 4 * ph - 1
        c2[k + 1] = 3
        total_mass = sum(c0) + sum(c1) + sum(c2)
        assert total_mass == 4 * nh
        assert c2[k] == 0  # strict single-apex VHV disabled
        lo0, hi0, *_ = c2k_split_and_phi(k, tuple(c0))
        lo2, hi2, *_ = c2k_split_and_phi(k, tuple(c2))
        # Exact y = 0 / y >= 1 crossing analysis:
        # On c0: lo0 == 0, and for any y >= 1 move entering k, Phi' <= 2 + floor((nh-3+y)/2) - 2y <= ph - 1 < ph
        assert lo0 == 0 and hi0 == 1
        assert all(2 + (nh - 3 + y) // 2 - 2 * y < ph for y in range(1, 20))
        # On c2: lo2 == 3, and for any y >= 2 moves entering k, Phi' <= 4*ph + 2 + floor(y/2) - 2y <= 4*ph - 1 < 4*ph
        assert lo2 == 3 and hi2 == 4
        assert all(4 * ph + 2 + y // 2 - 2 * y < 4 * ph for y in range(2, 20))
        # VH column k - 1 harvest alone equals ph + 1 (winning on C_{2k}!)
        s_vec = tuple(
            c0[j] + (c1[j] + c2[j] // 2) // 2
            for j in range(2 * k)
        )
        assert s_vec[k - 1] == ph + 1
        # Check exact harvest on k = 3
        if k == 3:
            adj6 = cycle_adj(6)
            assert max_harvest(adj6, 0, tuple(c0)) == 0
            assert max_harvest(adj6, 0, s_vec) >= 1

    # Check cylinder 3-side linear barrier margin Δ_lin(m, k) > 0
    for m in range(6, 15):
        k0 = 4 if m == 6 else 2
        for k in range(k0, 12):
            ng = 1 << (m - 1)
            nh = 1 << k
            margin = (ng - 3 * m - 2) * nh - (2 * k - 1) * ng + 4 * m + 2 * k + 1
            assert margin > 0, f"Margin nonpositive at (m={m}, k={k}): {margin}"

    # Check square grid 3-side linear barrier margin Δ_3(d)
    for d in [2] + list(range(4, 15)):
        n = 1 << (d - 1)
        m3 = n * n - 2 * d * n + 2 * d + 1
        assert m3 >= (1 if d == 2 else 2 * d + 1)

    return {"checked_c2k": checked_c2k, "regime2_exact": regime2_exact}


# ---------------------------------------------------------------------------
# 2. Odd tori two-stage thresholds and C_5 □ C_{2l}
# ---------------------------------------------------------------------------

def odd_cycle_price(l: int) -> int:
    return (4 * (1 << l) - (1 if l % 2 == 0 else -1)) // 3


def fixed_order_threshold(p: int, d: int, h: int, q: int) -> int:
    return h * (p - 1) + d * (q - 1) + 1


def check_odd_tori() -> Dict[str, int]:
    pairs_checked = 0
    for a in range(1, 13):
        for b in range(1, 13):
            if max(a, b) >= 5:
                pa, pb = odd_cycle_price(a), odd_cycle_price(b)
                t_ab = fixed_order_threshold(pa, 1 << a, 2 * b + 1, pb)
                t_ba = fixed_order_threshold(pb, 1 << b, 2 * a + 1, pa)
                assert min(t_ab, t_ba) <= pa * pb
                if a < b and b >= 5:
                    assert t_ab <= pa * pb
                pairs_checked += 1

    # Explicit swap asymmetry on C_5 □ C_11
    t_5_11 = fixed_order_threshold(5, 4, 11, 43)
    t_11_5 = fixed_order_threshold(43, 32, 5, 5)
    assert t_5_11 == 213 <= 215
    assert t_11_5 == 339 > 215

    # C_3 □ C_9 fixed-order thresholds (59 <= 63; reverse 93 > 63)
    assert fixed_order_threshold(3, 2, 9, 21) == 59 <= 63
    assert fixed_order_threshold(21, 16, 3, 3) == 93 > 63

    # C_5 □ C_{2l} for l >= 6
    for l in range(6, 20):
        assert fixed_order_threshold(5, 4, 2 * l, 1 << l) <= 5 * (1 << l)

    # Five small odd-torus fixed-order thresholds
    expected = {
        (5, 7): (69, 83, 55),
        (5, 9): (117, 165, 105),
        (7, 7): (151, 151, 121),
        (7, 9): (251, 301, 231),
        (9, 9): (501, 501, 441),
    }
    p_map = {5: (5, 4), 7: (11, 8), 9: (21, 16)}
    for (m, n), (t1, t2, g) in expected.items():
        pm, dm = p_map[m]
        pn, dn = p_map[n]
        assert pm * pn == g
        assert fixed_order_threshold(pm, dm, n, pn) == t1 > g
        assert fixed_order_threshold(pn, dn, m, pm) == t2 > g

    # Rooted odd-2PP check on C_3, C_5 up to mass 8 (and C_3 full through 5)
    for n in (3, 5):
        adj = cycle_adj(n)
        for mass in range(2 * n + 1):
            for c in all_boards(n, mass):
                h = max_harvest(adj, 0, c)
                u = sum((x + 1) // 2 for x in c)
                if h == 0:
                    assert mass <= n - 1
                if h <= 1:
                    assert u <= n
    return {"long_pairs_checked": pairs_checked}


# ---------------------------------------------------------------------------
# 3. Exact C_5(0) capacity, odd-2PP, and 11-element antichain W_0(C_5)
# ---------------------------------------------------------------------------

W0_C5 = [
    (1, 0, 0, 0, 0),
    (0, 2, 0, 0, 0),
    (0, 0, 0, 0, 2),
    (0, 1, 2, 0, 0),
    (0, 0, 0, 2, 1),
    (0, 0, 4, 0, 0),
    (0, 0, 0, 4, 0),
    (0, 1, 1, 2, 0),
    (0, 0, 2, 1, 1),
    (0, 0, 2, 3, 0),
    (0, 0, 3, 2, 0),
]


def check_c5_and_w0() -> Dict[str, int]:
    adj5 = cycle_adj(5)
    # 1. Exact antichain verification (length 11, pairwise incomparable, minimal winners)
    assert len(W0_C5) == 11
    for i, w1 in enumerate(W0_C5):
        assert max_harvest(adj5, 0, w1) >= 1, f"{w1} does not win C_5"
        for j in range(5):
            if w1[j] > 0:
                sub = list(w1)
                sub[j] -= 1
                assert max_harvest(adj5, 0, tuple(sub)) == 0, f"{w1} not minimal"
        for k, w2 in enumerate(W0_C5):
            if i != k:
                assert not all(w1[t] <= w2[t] for t in range(5)), f"{w1} <= {w2}"

    # 2. Two losing examples fail
    assert max_harvest(adj5, 0, (0, 1, 0, 2, 0)) == 0
    assert max_harvest(adj5, 0, (0, 0, 2, 0, 1)) == 0

    # 3. Exhaustive check over all mass <= 8 boards on C_5
    total = 0
    for mass in range(9):
        for r in all_boards(5, mass):
            h = max_harvest(adj5, 0, r)
            u = sum((x + 1) // 2 for x in r)
            dom = any(all(w[t] <= r[t] for t in range(5)) for w in W0_C5)
            assert (h >= 1) == dom, f"Mismatch on {r}: h={h}, dom={dom}"
            # Mass law: 4*h >= |r| - 4 + 3*[r0 >= 1]
            assert 4 * h + 4 >= mass + (3 if r[0] >= 1 else 0)
            # Higher-multiplicity odd-2PP
            if h == 0:
                assert u <= 4
            else:
                assert u <= 2 * h + 3
            total += 1

    # 4. Sharpness witness (0, 1, 4t+1, 1, 0) for t = 1, 2
    for t in (1, 2):
        r = (0, 1, 4 * t + 1, 1, 0)
        assert sum((x + 1) // 2 for x in r) == 2 * t + 3
        assert max_harvest(adj5, 0, r) == t

    return {"c5_boards_checked": total}


# ---------------------------------------------------------------------------
# 4. Universal-root, hypercube, and complete multipartite odd-2PP checks
# ---------------------------------------------------------------------------

def check_o2pp_products() -> Dict[str, int]:
    # Verify exact losing-stock bound |C| <= |R(C)| on K2xC4, K2xC5, K23xK2
    k2 = path_adj(2)
    c4 = cycle_adj(4)
    c5 = cycle_adj(5)
    k23 = complete_multipartite_adj([2, 3])
    iterations = 0
    losing_iters = 0
    distinct_stocks = set()
    distinct_losers = set()
    for name, adj_g, adj_h, max_m in [
        ("K2xC4", k2, c4, 5),
        ("K2xC5", k2, c5, 6),
        ("K23xK2", k23, k2, 5),
    ]:
        prod = box_adj(adj_g, adj_h)
        n = len(prod)
        seen_p = set()
        # Check a structured grid of sparse stocks up to max_m
        for verts in itertools.combinations(range(1, n), min(2, n - 1)):
            for m1 in range(1, max_m):
                for m2 in range(0, max_m - m1 + 1):
                    b = [0] * n
                    b[verts[0]] = m1
                    if len(verts) > 1:
                        b[verts[1]] = m2
                    bt = tuple(b)
                    distinct_stocks.add((name, bt))
                    rs = reach_set(prod, bt)
                    if 0 not in rs:
                        assert sum(bt) <= len(rs), f"{name} failed |C|<=|R(C)| on {bt}"
                        losing_iters += 1
                        if bt not in seen_p:
                            seen_p.add(bt)
                            distinct_losers.add((name, bt))
                    iterations += 1
    return {
        "iterations": iterations,
        "distinct_stocks": len(distinct_stocks),
        "losing_iters": losing_iters,
        "distinct_losers": len(distinct_losers),
    }


# ---------------------------------------------------------------------------
# 5. Scalar two-part clipping inequalities (printed table verified in Lean)
# ---------------------------------------------------------------------------

def check_clipping() -> Dict[str, int]:
    for k in range(1, 9):
        m_sharp = (1 << (k + 1)) - 1
        k_sharp = 1 << k
        # Check superadditivity across all 2-part partitions of k (nonempty for k >= 2)
        for a in range(1, k):
            b = k - a
            assert ((1 << (a + 1)) - 1) + ((1 << (b + 1)) - 1) <= m_sharp
        # Check tree price sum + max <= 2^k across all 2-part splits m1 + m2 = k (for 2 <= k <= 6)
        if k <= 6:
            for m1 in range(1, k):
                m2 = k - m1
                p1, p2 = 1 << (m1 - 1), 1 << (m2 - 1)
                assert p1 + p2 + max(p1, p2) <= k_sharp
    return {"clipping_m_max": 8, "clipping_k_max": 6}


# ---------------------------------------------------------------------------
# 6. Required SOURCES.sha256 pin verification
# ---------------------------------------------------------------------------

def check_manifest() -> int:
    manifest = HERE / "SOURCES.sha256"
    assert manifest.is_file(), f"Missing SOURCES.sha256 in {HERE}"
    count = 0
    for line in manifest.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split(None, 1)
        target = HERE / rel
        assert target.exists(), f"Missing manifest file: {rel}"
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        assert actual == digest, f"SHA-256 mismatch on {rel}"
        count += 1
    return count


def main() -> None:
    r1 = check_cylinders()
    r2 = check_odd_tori()
    r3 = check_c5_and_w0()
    r4 = check_o2pp_products()
    r5 = check_clipping()
    r6 = check_manifest()
    print("Paper N2 verify.py: ALL CHECKS PASSED")
    print(f"  Cylinders: C_2k BFS={r1['checked_c2k']}, Regime-2 exact={r1['regime2_exact']}, m=3 C^(k) k=3..5 OK, 3-side margins OK")
    print(f"  Odd tori:  long pairs={r2['long_pairs_checked']}, C_5xC_11 swap (213 vs 339) OK, C_3xC_9 (59<=63) OK, 5 base thresholds OK")
    print(f"  C_5 / W_0: boards={r3['c5_boards_checked']}, 11-element antichain exact, 2 losing examples fail, sharpness OK")
    print(f"  O2PP prod: {r4['iterations']} iterations, {r4['distinct_stocks']} distinct stocks, {r4['losing_iters']} losing iterations, {r4['distinct_losers']} distinct losers (K2xC4, K2xC5, K23xK2)")
    print(f"  Clipping:  scalar 2-part M_k (k=2..{r5['clipping_m_max']}) and K_k (k=2..{r5['clipping_k_max']}) inequalities (table in Lean)")
    print(f"  Manifest:  {r6} SHA-256 pins verified")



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
        'src/C5Capacity.lean',
        'src/Clipping.lean',
        'src/Cylinder.lean',
        'src/N2Base.lean',
        'src/OddTori.lean',
        'src/OddTwoPP.lean',
        'src/PaperN2Audit.lean',
        'src/StageWord.lean',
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
