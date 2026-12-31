#!/usr/bin/env python3
"""
Standalone exact verifier for Paper L3:
"Source Elimination and Neighborhood-Supported Pebbling".

Uses only the Python standard library (single-threaded, tiny memory footprint).
Checks:
  1. Toolchain / manifest pins and SOURCES.sha256 checksums (required).
  2. Exact BFS reachability vs. Condition E across ALL closed-neighborhood
     initial stocks within finite mass boxes on concrete graphs covering:
       - r ∈ N(z) pendant (P_3, z=1, r=0, deg(r)=1) and deg-2 (P_3, z=0, r=1)
       - r ∈ N(z) non-pendant (K_3, z=0, r=1; diamond, z=0, r=1 and z=1, r=2)
       - r ∉ N(z) (P_3, P_4, C_4, C_5, K_{2,3}, diamond, 5-vertex banner graph
         with genuinely mixed minimal winning demand 2 e_1 + 2 e_3)
       - Odd-surplus parity separation on the banner graph
  3. Explicit counterexamples outside N[z] showing necessity fails without
     supp(C) ⊆ N[z] while sufficiency holds globally:
       - P_4 (z=0, r=3, C=(0,0,2,0))
       - P_4 synergistic (z=0, r=3, C=(2,1,1,0))
       - P_3 adjacent target (z=0, r=1, C=(0,0,2))
"""

if not __debug__:
    raise SystemExit(
        "verify.py must not be run with optimization (-O); assertions are required."
    )

import hashlib
import json
from collections import deque
from itertools import product
from pathlib import Path

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.37.1"
EXPECTED_MATHLIB_REV = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"


def check_pins_and_checksums(pkg_dir: Path) -> None:
    tc = (pkg_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == EXPECTED_TOOLCHAIN, f"Unexpected toolchain: {tc}"

    manifest = json.loads((pkg_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_entries = [p for p in manifest.get("packages", []) if p.get("name") == "mathlib"]
    assert len(mathlib_entries) == 1, "Expected exactly one mathlib entry"
    assert mathlib_entries[0]["rev"] == EXPECTED_MATHLIB_REV, "Mathlib rev mismatch"
    assert mathlib_entries[0]["inputRev"] == "v4.37.1", "Mathlib inputRev mismatch"

    lakefile = (pkg_dir / "lakefile.toml").read_text(encoding="utf-8")
    assert 'rev = "v4.37.1"' in lakefile, "lakefile.toml missing v4.37.1 pin"

    sha_path = pkg_dir / "SOURCES.sha256"
    assert sha_path.is_file(), f"Missing SOURCES.sha256 in {pkg_dir}"
    count = 0
    for line in sha_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split(None, 1)
        target = pkg_dir / rel
        assert target.exists(), f"Missing file in SOURCES.sha256: {rel}"
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        assert actual == digest, f"SHA-256 mismatch for {rel}: {actual} != {digest}"
        count += 1
    assert count > 0, "SOURCES.sha256 is empty"
    print(f"[verify] Pins OK; {count} SOURCES.sha256 entries verified.")


def adj_list(n: int, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        if v not in adj[u]:
            adj[u].append(v)
        if u not in adj[v]:
            adj[v].append(u)
    return [sorted(nbrs) for nbrs in adj]


def source_deleted(n: int, edges, z: int):
    return [(u, v) for (u, v) in edges if u != z and v != z]


def bfs_distances(n: int, edges, r: int):
    adj = adj_list(n, edges)
    dist = [None] * n
    dist[r] = 0
    q = deque([r])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] is None:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def dominates(a, b) -> bool:
    return all(x >= y for x, y in zip(a, b))


def reachable_exact(n: int, edges, start, target: int) -> bool:
    """Exact BFS reachability of target with >=1 pebble."""
    if start[target] >= 1:
        return True
    adj = adj_list(n, edges)
    start_t = tuple(start)
    seen = {start_t}
    q = deque([start_t])
    while q:
        cur = q.popleft()
        for u in range(n):
            if cur[u] >= 2:
                for v in adj[u]:
                    nxt = list(cur)
                    nxt[u] -= 2
                    nxt[v] += 1
                    if nxt[target] >= 1:
                        return True
                    nxt_t = tuple(nxt)
                    if nxt_t not in seen:
                        seen.add(nxt_t)
                        q.append(nxt_t)
    return False


def minimal_demands_on_nbhd(n: int, edges, z: int, r: int):
    """Exact list of ALL componentwise-minimal winning demands supported on N(z) in G - E(z)."""
    del_edges = source_deleted(n, edges, z)
    nbrs = adj_list(n, edges)[z]
    dist = bfs_distances(n, del_edges, r)
    # By potential monotonicity, any minimal demand supported on N(z) has
    # b[v] <= 2^{dist_{G-E(z)}(v, r)} (and 0 if v cannot reach r in G - E(z)).
    ranges = []
    for v in nbrs:
        if dist[v] is None:
            ranges.append([0])
        else:
            ranges.append(list(range(0, (1 << dist[v]) + 1)))
    winners = []
    for vals in product(*ranges):
        b = [0] * n
        for v, val in zip(nbrs, vals):
            b[v] = val
        # Enumerate all winners inside the shortest-path box, then filter to minimal ones below.
        if reachable_exact(n, del_edges, b, r):
            winners.append(tuple(b))
    # Filter to componentwise-minimal winners
    winners.sort(key=sum)
    minimal = []
    for w in winners:
        if not any(dominates(w, m) for m in minimal):
            minimal.append(w)
    return minimal


def condition_e_holds(n: int, edges, z: int, r: int, C, min_demands) -> bool:
    nbrs = adj_list(n, edges)[z]
    for b in min_demands:
        deficit = sum(max(b[v] - C[v], 0) for v in nbrs)
        reserve = sum(max(C[v] - b[v], 0) // 2 for v in nbrs)
        if 2 * deficit <= C[z] + reserve:
            return True
    return False


def check_graph_exhaustive(name: str, n: int, edges, z: int, r: int, boxes, expected_min=None):
    assert z != r
    nbrs = adj_list(n, edges)[z]
    mins = minimal_demands_on_nbhd(n, edges, z, r)
    if expected_min is not None:
        exp_set = {tuple(d) for d in expected_min}
        assert set(mins) == exp_set, f"{name}: minimal demands mismatch: {mins} vs {expected_min}"
    checked = 0
    wins = 0
    for vals in product(*boxes):
        C = [0] * n
        C[z] = vals[0]
        for v, val in zip(nbrs, vals[1:]):
            C[v] = val
        actual = reachable_exact(n, edges, C, r)
        cond = condition_e_holds(n, edges, z, r, C, mins)
        assert actual == cond, (
            f"{name} (z={z}, r={r}): mismatch at C={C}: "
            f"reachable={actual}, condE={cond}, mins={mins}"
        )
        checked += 1
        if actual:
            wins += 1
    print(f"[verify] {name} (z={z}, r={r}): {len(mins)} min demand(s), {checked} configs ({wins} win) EXACT MATCH")
    return mins


def main() -> None:
    pkg_dir = Path(__file__).resolve().parent
    check_pins_and_checksums(pkg_dir)

    # 1a. P_3 genuine pendant adjacent target (z = 1, r = 0 in N(1), deg(r) = 1)
    P3 = [(0, 1), (1, 2)]
    check_graph_exhaustive(
        "P3-pendant", 3, P3, z=1, r=0,
        boxes=[range(5), range(4), range(5)],
        expected_min=[(1, 0, 0)],
    )

    # 1b. P_3 non-pendant adjacent target (r = 1 in N(0), deg(r) = 2)
    check_graph_exhaustive(
        "P3-adj", 3, P3, z=0, r=1,
        boxes=[range(5), range(4)],
        expected_min=[(0, 1, 0)],
    )

    # 2. P_3 non-adjacent target (r = 2 not in N(0))
    check_graph_exhaustive(
        "P3-nonadj", 3, P3, z=0, r=2,
        boxes=[range(6), range(5)],
        expected_min=[(0, 2, 0)],
    )

    # 3. K_3 non-pendant adjacent target (r = 1 in N(0)): requires BOTH e_1 and 2 e_2!
    K3 = [(0, 1), (1, 2), (0, 2)]
    check_graph_exhaustive(
        "K3-adj", 3, K3, z=0, r=1,
        boxes=[range(4), range(3), range(5)],
        expected_min=[(0, 1, 0), (0, 0, 2)],
    )

    # 4. P_4 non-adjacent target (r = 3)
    P4 = [(0, 1), (1, 2), (2, 3)]
    check_graph_exhaustive(
        "P4", 4, P4, z=0, r=3,
        boxes=[range(9), range(6)],
        expected_min=[(0, 4, 0, 0)],
    )

    # 5. C_4 multi-neighbor (z=0, r=2, N(0)={1,3})
    C4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
    check_graph_exhaustive(
        "C4", 4, C4, z=0, r=2,
        boxes=[range(5), range(4), range(4)],
        expected_min=[(0, 2, 0, 0), (0, 0, 0, 2)],
    )
    assert reachable_exact(4, C4, (2, 1, 0, 1), 2) is True
    assert reachable_exact(4, C4, (1, 1, 0, 1), 2) is False

    # 6. C_5 multi-neighbor asymmetric (z=0, r=2, N(0)={1,4})
    C5 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    check_graph_exhaustive(
        "C5", 5, C5, z=0, r=2,
        boxes=[range(6), range(4), range(5)],
        expected_min=[(0, 2, 0, 0, 0), (0, 0, 0, 0, 4)],
    )

    # 7. K_{2,3} (parts {0,1} and {2,3,4})
    K23 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    check_graph_exhaustive(
        "K23-from-0", 5, K23, z=0, r=1,
        boxes=[range(4), range(3), range(3), range(3)],
        expected_min=[(0, 0, 2, 0, 0), (0, 0, 0, 2, 0), (0, 0, 0, 0, 2)],
    )
    check_graph_exhaustive(
        "K23-from-2", 5, K23, z=2, r=3,
        boxes=[range(5), range(4), range(4)],
        expected_min=[(2, 0, 0, 0, 0), (0, 2, 0, 0, 0)],
    )

    # 8. Diamond K_4 - (0,3)
    DIAM = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]
    check_graph_exhaustive(
        "Diamond-nonadj", 4, DIAM, z=0, r=3,
        boxes=[range(5), range(4), range(4)],
        expected_min=[(0, 2, 0, 0), (0, 0, 2, 0)],
    )
    check_graph_exhaustive(
        "Diamond-adj", 4, DIAM, z=0, r=1,
        boxes=[range(4), range(3), range(4)],
        expected_min=[(0, 1, 0, 0), (0, 0, 2, 0)],
    )
    check_graph_exhaustive(
        "Diamond-hub-adj", 4, DIAM, z=1, r=2,
        boxes=[range(3), range(3), range(3), range(3)],
        expected_min=[(2, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 2)],
    )

    # 9. Banner graph: C_4 (0-1-2-3-0) + pendant leaf (2-4), z=0, r=4.
    # Exhibits genuinely cooperative multi-neighbor minimal demand 2 e_1 + 2 e_3!
    BANNER = [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4)]
    mins_banner = check_graph_exhaustive(
        "Banner", 5, BANNER, z=0, r=4,
        boxes=[range(5), range(5), range(5)],
        expected_min=[(0, 4, 0, 0, 0), (0, 0, 0, 4, 0), (0, 2, 0, 2, 0)],
    )
    # Odd-surplus parity separation on Banner
    assert reachable_exact(5, BANNER, (1, 1, 0, 3, 0), 4) is False
    assert condition_e_holds(5, BANNER, 0, 4, (1, 1, 0, 3, 0), mins_banner) is False
    assert reachable_exact(5, BANNER, (1, 1, 0, 4, 0), 4) is True
    assert condition_e_holds(5, BANNER, 0, 4, (1, 1, 0, 4, 0), mins_banner) is True
    assert reachable_exact(5, BANNER, (0, 2, 0, 2, 0), 4) is True
    assert condition_e_holds(5, BANNER, 0, 4, (0, 2, 0, 2, 0), mins_banner) is True

    # 10. Counterexamples outside N[z]: necessity fails, sufficiency still holds
    mins_p4 = minimal_demands_on_nbhd(4, P4, z=0, r=3)
    assert reachable_exact(4, P4, (0, 0, 2, 0), 3) is True
    assert condition_e_holds(4, P4, 0, 3, (0, 0, 2, 0), mins_p4) is False

    # Synergistic counterexample on P_4: neither C|_{N[0]} nor C|_{V\N[0]} wins
    assert reachable_exact(4, P4, (2, 1, 0, 0), 3) is False
    assert reachable_exact(4, P4, (0, 0, 1, 0), 3) is False
    assert reachable_exact(4, P4, (2, 1, 1, 0), 3) is True
    assert condition_e_holds(4, P4, 0, 3, (2, 1, 1, 0), mins_p4) is False

    # Adjacent-target counterexample outside N[z] on P_3
    mins_p3_adj = minimal_demands_on_nbhd(3, P3, z=0, r=1)
    assert reachable_exact(3, P3, (0, 0, 2), 1) is True
    assert condition_e_holds(3, P3, 0, 1, (0, 0, 2), mins_p3_adj) is False

    # Check sufficiency still holds outside N[z] (P_4 with C=(8,0,1,0) or (6,1,1,0))
    assert condition_e_holds(4, P4, 0, 3, (6, 1, 1, 0), mins_p4) is True
    assert reachable_exact(4, P4, (6, 1, 1, 0), 3) is True

    print("[verify] ALL exact Condition E checks, parity tests, and counterexamples PASSED.")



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
        'src/PaperL3/Acyclic.lean',
        'src/PaperL3/Basic.lean',
        'src/PaperL3/ConditionE.lean',
        'src/PaperL3/Corollaries.lean',
        'src/PaperL3/Cost.lean',
        'src/PaperL3/Outpost.lean',
        'src/PaperL3/Provenance.lean',
        'src/PaperL3Audit.lean',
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
