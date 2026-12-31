#!/usr/bin/env python3
"""Standalone read-only verifier for Paper T2: Restricted Product Bounds for Class 0 Factors.

Run strictly without optimization flags:
  python3 verify.py
Running with `python3 -O verify.py` is rejected immediately so no assertion can be skipped.
"""

if not __debug__:
    raise SystemExit("ERROR: verify.py must be run without -O / PYTHONOPTIMIZE.")

import collections
import hashlib
import json
import pathlib
import re

PKG_DIR = pathlib.Path(__file__).resolve().parent


def cart_prod(adj_g, adj_h):
    """Cartesian product of two simple graphs given as adjacency dicts."""
    vg = sorted(adj_g.keys())
    vh = sorted(adj_h.keys())
    adj = {}
    for u in vg:
        for v in vh:
            nbrs = [(u, v2) for v2 in adj_h[v]] + [(u2, v) for u2 in adj_g[u]]
            adj[(u, v)] = nbrs
    return adj


def cycle_graph(n):
    return {i: [(i - 1) % n, (i + 1) % n] for i in range(n)}


def complete_graph(n):
    return {i: [j for j in range(n) if j != i] for i in range(n)}


def hypercube_graph(d):
    n = 1 << d
    return {u: [u ^ (1 << k) for k in range(d)] for u in range(n)}


def star_graph(m):
    adj = {0: list(range(1, m + 1))}
    for i in range(1, m + 1):
        adj[i] = [0]
    return adj


def closed_nhd(adj, d_set):
    out = set(d_set)
    for u in d_set:
        out.update(adj[u])
    return out


def bdry(adj, d_set):
    return closed_nhd(adj, d_set) - set(d_set)


def is_connected_subset(adj, subset):
    if not subset:
        return False
    start = next(iter(subset))
    seen = {start}
    q = collections.deque([start])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w in subset and w not in seen:
                seen.add(w)
                q.append(w)
    return len(seen) == len(subset)


def bfs_dist(adj, src):
    dist = {src: 0}
    q = collections.deque([src])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in dist:
                dist[w] = dist[u] + 1
                q.append(w)
    return dist


def can_leak_to_guard(adj, d_list, guards, init_counts):
    """Exact memoized recurrence: can moves originating in D deliver >= 2 to any guard?"""
    idx = {v: i for i, v in enumerate(d_list)}
    guard_set = set(guards)
    d_nbrs = [[idx[w] for w in adj[v] if w in idx] for v in d_list]
    g_nbrs = [[w for w in adj[v] if w in guard_set] for v in d_list]
    guard_list = sorted(guard_set)
    g_idx = {g: i for i, g in enumerate(guard_list)}
    g_nbr_idx = [[g_idx[w] for w in gs] for gs in g_nbrs]
    memo = {}

    def dfs(state, gstate):
        key = (state, gstate)
        if key in memo:
            return memo[key]
        # Immediate guard check: can any single guard reach >= 2 via direct moves from D?
        for gi in range(len(guard_list)):
            avail = gstate[gi]
            if avail >= 2:
                memo[key] = True
                return True
        # Fast direct-delivery check
        for i in range(len(d_list)):
            p = state[i] // 2
            if p > 0:
                for gi in g_nbr_idx[i]:
                    if gstate[gi] + p >= 2:
                        memo[key] = True
                        return True
        # Explore internal moves and single guard moves
        s_list = list(state)
        g_list = list(gstate)
        for i in range(len(d_list)):
            if state[i] >= 2:
                s_list[i] -= 2
                for j in d_nbrs[i]:
                    s_list[j] += 1
                    if dfs(tuple(s_list), gstate):
                        memo[key] = True
                        return True
                    s_list[j] -= 1
                for gi in g_nbr_idx[i]:
                    g_list[gi] += 1
                    if dfs(tuple(s_list), tuple(g_list)):
                        memo[key] = True
                        return True
                    g_list[gi] -= 1
                s_list[i] += 2
        memo[key] = False
        return False

    return dfs(tuple(init_counts), tuple([0] * len(guard_list)))


def compositions(total, k):
    if k == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for rest in compositions(total - x, k - 1):
            yield (x,) + rest


def check_positive_trapped_c3_c3():
    """Verify every eligible connected D in C_3 □ C_3 leaks at mass |N[D]| + 1 on positive boards."""
    adj = cart_prod(cycle_graph(3), cycle_graph(3))
    verts = sorted(adj.keys())
    n = len(verts)
    eligible = 0
    boards = 0
    for mask in range(1, 1 << n):
        d_set = {verts[i] for i in range(n) if (mask >> i) & 1}
        nhd = closed_nhd(adj, d_set)
        if len(nhd) == n:
            continue
        if not is_connected_subset(adj, d_set):
            continue
        eligible += 1
        d_list = sorted(d_set)
        guards = nhd - d_set
        excess = len(guards) + 1
        for add in compositions(excess, len(d_list)):
            init = tuple(1 + a for a in add)
            boards += 1
            assert can_leak_to_guard(adj, d_list, guards, init), (
                f"Unexpected trapped positive board on C3xC3: D={d_list}, init={init}"
            )
    assert eligible == 72, f"Expected 72 eligible sets in C3xC3, got {eligible}"
    assert boards == 1647, f"Expected 1647 boards in C3xC3, got {boards}"
    return eligible, boards


def check_q4_k3_sharpness():
    """Verify Example 23: Q_4 □ K_3 trapped stock refuting naive local Hall matching."""
    q4 = hypercube_graph(4)
    k3 = complete_graph(3)
    adj = cart_prod(q4, k3)
    a_set = {0, 1, 2, 3, 4, 5, 6, 8, 9, 10}
    d_set = {(u, v) for u in a_set for v in range(3)}
    nhd = closed_nhd(adj, d_set)
    guards = nhd - d_set
    assert len(d_set) == 30
    assert len(guards) == 15
    assert len(nhd) == 45
    root = (15, 0)
    assert root not in nhd
    # Depth 2: every vertex in D has distance <= 2 to some guard
    d_dists = [min(bfs_dist(adj, w)[g] for g in guards) for w in d_set]
    assert max(d_dists) == 2
    # Stock: 3 at (0,0) and 1 at each of its 6 neighbors
    s = (0, 0)
    nbrs_s = set(adj[s])
    assert len(nbrs_s) == 6 and nbrs_s.issubset(d_set)
    cfg = {w: (3 if w == s else 1 if w in nbrs_s else 0) for w in d_set}
    assert sum(cfg.values()) == 9
    # Pair-potential invariant proves trapped directly
    assert sum(c // 2 for c in cfg.values()) == 1
    assert not can_leak_to_guard(adj, sorted(d_set), guards, [cfg[w] for w in sorted(d_set)])
    # Unique guard at distance <= 2 from s is (12, 0)
    ds = bfs_dist(adj, s)
    close_guards = sorted(g for g in guards if ds[g] <= 2)
    assert close_guards == [(12, 0)], f"Expected [(12, 0)], got {close_guards}"
    return len(d_set), len(guards), len(nhd), sum(cfg.values()), close_guards


def check_c5_c5_depth3_hall_deficit():
    """Verify the depth-3 Hall-deficient stock on C_5 □ C_5 (below mass bound)."""
    adj = cart_prod(cycle_graph(5), cycle_graph(5))
    root = (0, 0)
    d_set = set(adj.keys()) - closed_nhd(adj, {root})
    guards = bdry(adj, d_set)
    assert len(d_set) == 20 and len(guards) == 4 and len(closed_nhd(adj, d_set)) == 24
    s = (2, 2)
    singles = {(1, 2), (2, 1), (2, 3)}
    cfg = {w: (3 if w == s else 1 if w in singles else 0) for w in d_set}
    assert sum(cfg.values()) == 6
    # Every occupied vertex has distance >= 2 to every guard
    for w, c in cfg.items():
        if c > 0:
            dw = bfs_dist(adj, w)
            assert min(dw[g] for g in guards) >= 2
    # Potential bound: sum(c / 2^d) <= 6/4 < 2 => trapped
    assert sum(c * (1 / (2 ** min(bfs_dist(adj, w)[g] for g in guards))) for w, c in cfg.items() if c > 0) < 2
    # Direct neighbor holes of s: only (3,2) is vacant; (1,2),(2,1),(2,3) are occupied
    s_nbrs = set(adj[s])
    empty_s_nbrs = sorted(w for w in s_nbrs if cfg[w] == 0)
    assert empty_s_nbrs == [(3, 2)], f"Expected [(3, 2)], got {empty_s_nbrs}"
    return len(d_set), len(guards), sum(cfg.values()), empty_s_nbrs


def check_single_fibre_and_clique_holes():
    """Verify one-fibre and K_3 □ H / K_4 □ H hole configurations."""
    # Single-fibre check on C_3 □ C_4: D = complement of N[(0,0)], stock in H-fibre {(1,2),(2,2)}.
    adj = cart_prod(cycle_graph(3), cycle_graph(4))
    d_set = set(adj.keys()) - closed_nhd(adj, {(0, 0)})
    guards = bdry(adj, d_set)
    # Any stock of total mass >= 13 in {(1,2),(2,2)} leaks to a guard (and both 4-piles
    # deliver two total to guard (0,1) through (1,1) and (2,1)).
    fibre = [(1, 2), (2, 2)]
    for c1 in range(13):
        for c2 in range(13 - c1, 13):
            cfg = {w: (c1 if w == fibre[0] else c2 if w == fibre[1] else 0) for w in d_set}
            assert can_leak_to_guard(adj, sorted(d_set), guards, [cfg[w] for w in sorted(d_set)])
    for c1, c2 in [(4, 4), (6, 2), (2, 6)]:
        cfg = {w: (c1 if w == fibre[0] else c2 if w == fibre[1] else 0) for w in d_set}
        assert can_leak_to_guard(adj, sorted(d_set), guards, [cfg[w] for w in sorted(d_set)])
    # K_3 □ C_4: all-holes-in-one-fibre (two holes at index 2, labels 1 and 2)
    adj_k3c4 = cart_prod(complete_graph(3), cycle_graph(4))
    d0 = set(adj_k3c4.keys()) - closed_nhd(adj_k3c4, {(0, 0)})
    g0 = bdry(adj_k3c4, d0)
    holes = {(1, 2), (2, 2)}
    occ = sorted(d0 - holes)
    assert len(d0) == 7 and len(g0) == 4 and len(occ) == 5
    # Verify exact excess bound E <= q0 + k = 4 + 2 = 6 at E = 7 (100% leak on single-pile probes)
    for w in occ:
        init = [1 + (7 if x == w else 0) for x in sorted(d0)]
        init = [0 if x in holes else v for x, v in zip(sorted(d0), init)]
        assert can_leak_to_guard(adj_k3c4, sorted(d0), g0, init), (
            f"Single pile E=7 trapped unexpectedly at {w} in K3xC4"
        )
    # K_4 □ C_4: m-1 = 3 holes all in one far index 2 (labels 1, 2, 3), surviving (0,2)
    adj_k4c4 = cart_prod(complete_graph(4), cycle_graph(4))
    d4 = set(adj_k4c4.keys()) - closed_nhd(adj_k4c4, {(0, 0)})
    g4 = bdry(adj_k4c4, d4)
    holes4 = {(1, 2), (2, 2), (3, 2)}
    occ4 = sorted(d4 - holes4)
    assert len(holes4) == 3 and len(g4) == 5 and len(occ4) == 7
    # Single-pile excess E = 6 > 4 (active branch + singleton bound) leaks.
    for w in occ4:
        init = [0 if x in holes4 else (1 + (6 if x == w else 0)) for x in sorted(d4)]
        assert can_leak_to_guard(adj_k4c4, sorted(d4), g4, init), (
            f"Single pile E=6 trapped unexpectedly at {w} in K4xC4"
        )
    return len(occ), len(occ4)


def check_r_quad_star_sharpness():
    """Verify exact max simultaneous quads on K_{1, 3r+1} with (1; 3^{3r+1}) for r = 0, 1."""
    results = []
    for r in (0, 1):
        m = 3 * r + 1
        adj = star_graph(m)
        init = (1,) + (3,) * m
        assert sum(init) == (m + 1) + (6 * r + 2)
        seen = {init}
        q = collections.deque([init])
        max_quads = 0
        while q:
            st = q.popleft()
            max_quads = max(max_quads, sum(x // 4 for x in st))
            for u in range(m + 1):
                if st[u] >= 2:
                    for v in adj[u]:
                        ns = list(st)
                        ns[u] -= 2
                        ns[v] += 1
                        t = tuple(ns)
                        if t not in seen:
                            seen.add(t)
                            q.append(t)
        assert max_quads == r, f"r={r}: expected max_quads={r}, got {max_quads}"
        results.append((r, len(seen), max_quads))
    return results


def check_arithmetic_identities():
    """Verify depth-2 connectivity maxima (Thm 19), price-4 tests (Thms 24-25), and product packing inequality."""
    # Theorem 19 constants
    vals_105 = [7 * (6 - p) + 7 * p * (7 - p) for p in range(1, 7)]
    vals_58 = [7 * (6 - p) + 3 * p * (7 - p) for p in range(1, 7)]
    assert max(vals_105) == 105 and vals_105.index(105) + 1 == 3
    assert max(vals_58) == 58 and vals_58.index(58) + 1 == 2

    # Theorem 24 price-4 bound: (alpha + 1)(beta + 1) >= 9
    for alpha in range(10):
        for beta in range(10):
            if (alpha + 1) * (beta + 1) >= 9:
                for p in range(alpha + 1, alpha + 8):
                    for q in range(beta + 1, beta + 8):
                        for x in range(p):
                            for y in range(q):
                                c1 = 3 * x >= alpha * (q - 1) + y + 1
                                c2 = 3 * y >= beta * (p - 1) + x + 1
                                assert not (c1 and c2)

    # Theorem 25 price-4 16-cheap-neighbor cap
    for e in range(1, 200):
        ceil_e3 = (e + 2) // 3
        assert (3 * e - 4) // ceil_e3 <= 8
    for m in range(2, 50):
        assert 8 * m < (m - 1) * 16 + 1

    # Theorem 10 binary product packing inequality (product_ball_index_bound)
    for bp in range(6):
        for i in range(12):
            for j in range(1 << bp):
                assert (i + 1) * (j + 1) <= i * (1 << bp) + j + 1

    # Theorem 5 r-quad min comparison
    for r in range(10):
        for ell in range(2, 15):
            lhs = min(6 * r + 2, 4 * r + 2 * ell - 2)
            rhs = 6 * r + 2 if ell >= r + 2 else 4 * r + 2 * ell - 2
            assert lhs == rhs
    return max(vals_105), max(vals_58)


def check_lean_hygiene_and_manifest():
    """Check zero sorry/axiom/native_decide/ofReduceBool and verify toolchain + SOURCES.sha256."""
    src_dir = PKG_DIR / "src"
    lean_files = sorted(src_dir.glob("*.lean"))
    assert len(lean_files) == 5, f"Expected 5 .lean files, found {len(lean_files)}"
    banned = re.compile(r"\b(sorry|admit|axiom|native_decide|ofReduceBool|implemented_by|extern)\b")
    for f in lean_files:
        text = f.read_text(encoding="utf-8")
        # Strip line comments and block comments before checking
        stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
        stripped = re.sub(r"--.*", "", stripped)
        hits = banned.findall(stripped)
        assert not hits, f"Banned keyword(s) {hits} in {f.name}"

    tc = (PKG_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.37.1", f"Unexpected lean-toolchain: {tc}"
    lf = (PKG_DIR / "lakefile.toml").read_text(encoding="utf-8")
    assert 'rev = "v4.37.1"' in lf, "lakefile.toml missing rev = v4.37.1"
    mf = json.loads((PKG_DIR / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_pkgs = [p for p in mf.get("packages", []) if p.get("name") == "mathlib"]
    assert len(mathlib_pkgs) == 1 and mathlib_pkgs[0].get("rev"), "mathlib missing from lake-manifest.json"

    sha_file = PKG_DIR / "SOURCES.sha256"
    if sha_file.exists():
        count = 0
        for line in sha_file.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            digest, rel = line.split(None, 1)
            rel = rel.lstrip("*")
            target = PKG_DIR / rel
            assert target.is_file(), f"Missing file in SOURCES.sha256: {rel}"
            actual = hashlib.sha256(target.read_bytes()).hexdigest()
            assert actual == digest, f"SHA-256 mismatch for {rel}: expected {digest}, got {actual}"
            count += 1
        return len(lean_files), mathlib_pkgs[0]["rev"][:12], count
    return len(lean_files), mathlib_pkgs[0]["rev"][:12], 0


def main():
    e33, b33 = check_positive_trapped_c3_c3()
    print(f"[PASS] C3□C3 positive trapped boards: {e33} eligible sets, {b33} boards all leak")
    d43, g43, n43, m43, cg43 = check_q4_k3_sharpness()
    print(f"[PASS] Q4□K3 Example 23 witness: |D|={d43}, |Γ|={g43}, |N[D]|={n43}, mass={m43}, close_guards={cg43}")
    dc5, gc5, mc5, ec5 = check_c5_c5_depth3_hall_deficit()
    print(f"[PASS] C5□C5 depth-3 Hall-deficit: |D|={dc5}, |Γ|={gc5}, mass={mc5}, empty_nbrs={ec5}")
    o3, o4 = check_single_fibre_and_clique_holes()
    print(f"[PASS] Single-fibre & K3□C4 / K4□C4 hole checks (occ={o3}, {o4})")
    rq = check_r_quad_star_sharpness()
    print(f"[PASS] r-quad star sharpness K_{{1,3r+1}}: {rq}")
    c105, c58 = check_arithmetic_identities()
    print(f"[PASS] Arithmetic checks: Thm19 constants ({c105}, {c58}), price-4 (Thms 24-25), Thm10 packing, Thm5 r-quad min")
    nlean, mrev, nsha = check_lean_hygiene_and_manifest()
    print(f"[PASS] Lean hygiene & pins: {nlean} modules, mathlib {mrev}, {nsha} SHA-256 entries")
    print("ALL VERIFICATION CHECKS PASSED.")



def _assert_exact_pin_set():
    from pathlib import Path as _Path
    _pkg = _Path(__file__).resolve().parent
    _manifest = _pkg / "SOURCES.sha256"
    assert _manifest.is_file(), f"Missing SOURCES.sha256 in {_pkg}"
    _pinned = set()
    for _raw in _manifest.read_text(encoding="utf-8").splitlines():
        _line = _raw.strip()
        if not _line:
            continue
        _parts = _line.split(None, 1)
        assert len(_parts) == 2, f"Malformed SOURCES.sha256 line: {_line!r}"
        _rel = _parts[1].lstrip("*").removeprefix("./")
        assert _rel not in _pinned, f"Duplicate pin in SOURCES.sha256: {_rel}"
        _pinned.add(_rel)
    _expected = {
        _p.relative_to(_pkg).as_posix()
        for _p in (_pkg / "src").rglob("*.lean")
    }
    for _fname in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py"):
        _expected.add(_fname)
    _supp = _pkg / "supplement"
    if _supp.is_dir():
        _expected.update(_p.relative_to(_pkg).as_posix() for _p in _supp.rglob("*") if _p.is_file())
    assert _pinned == _expected, (
        f"SOURCES.sha256 inventory mismatch: unpinned={sorted(_expected - _pinned)}, extra={sorted(_pinned - _expected)}"
    )

if __name__ == "__main__":
    _assert_exact_pin_set()
    main()
