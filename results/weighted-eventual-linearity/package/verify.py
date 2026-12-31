#!/usr/bin/env python3
"""Standalone read-only verifier for Paper X2.

Checks:
1. Toolchain and manifest pins (Lean 4.37.1, Mathlib v4.37.1).
2. Hygiene of Lean sources (no sorry, axiom, native_decide, Lean.ofReduceBool,
   no wholesale `import Mathlib`).
3. Threshold identities, ceiling identities, and bounds on the four sample offsets (general residual formula is proved in Lean).
4. Exact weighted pebbling numbers, slopes, offsets, and shortcut properties
   for all small weighted graphs reported in the paper.
5. SHA-256 verification of SOURCES.sha256 (required).
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("verify.py must not be run with optimization (-O); assertions are required.")

import hashlib
import heapq
import json
import math
import re
from pathlib import Path

PKG_DIR = Path(__file__).resolve().parent
SRC_DIR = PKG_DIR / "src"


def ceil_div(q: int, w: int) -> int:
    assert q >= 0 and w >= 1
    return (q + w - 1) // w


def check_ceiling_identities() -> int:
    count = 0
    for q in range(1, 25):
        for w in range(1, 13):
            k = ceil_div(q, w)
            assert k >= 1
            assert w * (k - 1) < q <= w * k
            for a in range(2, 8):
                assert ceil_div(k, a) == ceil_div(q, a * w)
                count += 1
    return count


def min_costs(n: int, edges: list[tuple[int, int, int]], y: int) -> list[int]:
    adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    for u, v, w in edges:
        assert w >= 2 and u != v
        adj[u].append((v, w))
        adj[v].append((u, w))
    dist = [10**30] * n
    dist[y] = 1
    pq = [(1, y)]
    while pq:
        d, u = heapq.heappop(pq)
        if d > dist[u]:
            continue
        for v, w in adj[u]:
            nd = d * w
            if nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq, (nd, v))
    assert all(d < 10**30 for d in dist)
    return dist


def max_delivery_rooted(n: int, edges: list[tuple[int, int, int]], y: int, board: tuple[int, ...]) -> int:
    adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    for u, v, w in edges:
        adj[u].append((v, w))
        adj[v].append((u, w))
    costs = min_costs(n, edges, y)
    L = math.prod(costs)
    weights = [L // c for c in costs]
    memo: dict[tuple[int, ...], int] = {}

    def best(b: tuple[int, ...]) -> int:
        if b in memo:
            return memo[b]
        ub = sum(b[i] * weights[i] for i in range(n)) // L
        ans = b[y]
        if ans == ub:
            memo[b] = ans
            return ans
        for u in range(n):
            if u == y:
                continue
            for v, w in adj[u]:
                if b[u] >= w:
                    nb = list(b)
                    nb[u] -= w
                    nb[v] += 1
                    val = best(tuple(nb))
                    if val > ans:
                        ans = val
                        if ans == ub:
                            memo[b] = ans
                            return ans
        memo[b] = ans
        return ans

    return best(board)


def gen_boards(n: int, m: int):
    if n == 1:
        yield (m,)
        return
    for v in range(m + 1):
        for rest in gen_boards(n - 1, m - v):
            yield (v,) + rest


def exact_pi_root(n: int, edges: list[tuple[int, int, int]], y: int, t: int) -> int:
    costs = min_costs(n, edges, y)
    R = max(costs)
    L = math.prod(costs)
    weights = [L // c for c in costs]
    upper = t * R + n * (R - 1)
    for m in range(t * R, upper + 1):
        ok = True
        for b in gen_boards(n, m):
            if b[y] >= t:
                continue
            if sum(b[i] // costs[i] for i in range(n)) >= t:
                continue
            if sum(b[i] * weights[i] for i in range(n)) < t * L:
                ok = False
                break
            if max_delivery_rooted(n, edges, y, b) < t:
                ok = False
                break
        if ok:
            return m
    raise AssertionError(f"Window bound violated for n={n}, y={y}, t={t}")


def check_thresholds_and_examples() -> int:
    expected = [
        ("K1", 1, [], 0, [1], 1, 2, [1, 2, 3, 4]),
        ("K2(2)", 2, [(0, 1, 2)], 0, [1, 2], 2, 12, [2, 4, 6, 8]),
        ("K2(3)", 2, [(0, 1, 3)], 0, [1, 3], 3, 14, [3, 6, 9, 12]),
        ("K2(4)", 2, [(0, 1, 4)], 0, [1, 4], 4, 16, [4, 8, 12, 16]),
        ("P3(2,3)", 3, [(0, 1, 2), (1, 2, 3)], 1, [2, 1, 3], 3, 36, [4, 7, 10, 13]),
        ("P3(2,3)", 3, [(0, 1, 2), (1, 2, 3)], 0, [1, 2, 6], 6, 45, [6, 12, 18, 24]),
        ("P3(2,3)", 3, [(0, 1, 2), (1, 2, 3)], 2, [6, 3, 1], 6, 45, [6, 12, 18, 24]),
        ("P3(3,3)", 3, [(0, 1, 3), (1, 2, 3)], 1, [3, 1, 3], 3, 36, [5, 8, 11, 14]),
        ("P3(3,3)", 3, [(0, 1, 3), (1, 2, 3)], 0, [1, 3, 9], 9, 54, [9, 18, 27, 36]),
        ("K3(2,2,2)", 3, [(0, 1, 2), (1, 2, 2), (0, 2, 2)], 0, [1, 2, 2], 2, 33, [3, 5, 7, 9]),
        ("K3(2,2,5)", 3, [(0, 1, 2), (1, 2, 2), (0, 2, 5)], 1, [2, 1, 2], 2, 33, [3, 5, 7, 9]),
        ("K3(2,2,5)", 3, [(0, 1, 2), (1, 2, 2), (0, 2, 5)], 0, [1, 2, 4], 4, 39, [4, 8, 12, 16]),
        ("K3(2,2,5)", 3, [(0, 1, 2), (1, 2, 2), (0, 2, 5)], 2, [4, 2, 1], 4, 39, [4, 8, 12, 16]),
        ("K3(2,3,4)", 3, [(0, 1, 2), (1, 2, 3), (0, 2, 4)], 0, [1, 2, 4], 4, 39, [4, 8, 12, 16]),
        ("K3(2,3,4)", 3, [(0, 1, 2), (1, 2, 3), (0, 2, 4)], 1, [2, 1, 3], 3, 36, [4, 7, 10, 13]),
        ("K3(2,3,4)", 3, [(0, 1, 2), (1, 2, 3), (0, 2, 4)], 2, [4, 3, 1], 4, 39, [5, 9, 13, 17]),
    ]
    checked = 0
    for name, n, edges, y, exp_costs, exp_R, exp_T, exp_pis in expected:
        cs = min_costs(n, edges, y)
        assert cs == exp_costs, f"{name} y={y}: got costs {cs}, expected {exp_costs}"
        R = max(cs)
        assert R == exp_R
        M = n * n
        A = n * (M + 1)
        T = A + n * (R - 1)
        assert T == exp_T
        assert n + n * (n - 1) == M
        pis = [exact_pi_root(n, edges, y, t) for t in range(1, 5)]
        assert pis == exp_pis, f"{name} y={y}: got pi={pis}, expected {exp_pis}"
        offsets = [pis[i] - (i + 1) * R for i in range(4)]
        assert all(0 <= g <= (n - 1) * (R - 1) for g in offsets)
        checked += 1
    return checked


def check_lean_pins_and_hygiene() -> int:
    tc = (PKG_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.37.1", f"Unexpected toolchain: {tc}"

    manifest = json.loads((PKG_DIR / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_pkgs = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    assert len(mathlib_pkgs) == 1 and mathlib_pkgs[0]["inputRev"] == "v4.37.1"

    lakefile = (PKG_DIR / "lakefile.toml").read_text(encoding="utf-8")
    assert 'rev = "v4.37.1"' in lakefile

    lean_files = sorted(SRC_DIR.glob("*.lean"))
    assert len(lean_files) >= 5
    forbidden = [
        r"\bsorry\b",
        r"\baxiom\b",
        r"\badmit\b",
        r"\bnative_decide\b",
        r"Lean\.ofReduceBool",
        r"^\s*import\s+Mathlib\s*$",
    ]
    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        # Strip block/line comments before checking code keywords
        stripped = re.sub(r"/-[\s\S]*?-/", "", text)
        code_lines = [
            ln for ln in stripped.splitlines()
            if not ln.lstrip().startswith("--") and not ln.lstrip().startswith("#print axioms")
        ]
        code = "\n".join(code_lines)
        for pat in forbidden:
            assert re.search(pat, code, re.MULTILINE) is None, f"Forbidden pattern {pat!r} in {lf.name}"
    return len(lean_files)


def check_manifest_sha256() -> int:
    sha_file = PKG_DIR / "SOURCES.sha256"
    assert sha_file.is_file(), f"Missing SOURCES.sha256 in {PKG_DIR}"
    count = 0
    for line in sha_file.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        exp_hash, rel = line.split(None, 1)
        rel = rel.lstrip("*")
        target = PKG_DIR / rel
        assert target.exists(), f"Missing file in SOURCES.sha256: {rel}"
        got = hashlib.sha256(target.read_bytes()).hexdigest()
        assert got == exp_hash, f"Hash mismatch for {rel}: {got} != {exp_hash}"
        count += 1
    return count


def main() -> int:
    n_ceil = check_ceiling_identities()
    n_ex = check_thresholds_and_examples()
    n_lean = check_lean_pins_and_hygiene()
    n_sha = check_manifest_sha256()
    print(f"PASS: ceiling_identities={n_ceil}, graph_root_cases={n_ex}, lean_files={n_lean}, sha256_entries={n_sha}")
    return 0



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
    raise SystemExit(main())
