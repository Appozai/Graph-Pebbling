"""Standalone read-only verifier for Paper L2 (run with assertions enabled).

Checks:
1. SOURCES.sha256 integrity, complete import closure from PaperL2Audit, zero .bak files,
   and absence of sorry/admit/axiom/unsafe/implemented_by/extern/native_decide in Lean code.
2. Crossing graph family G(m) for m = 2..6: vertex count 4m+2, connectivity,
   and explicit move-by-move replays delivering m pebbles to each target separately.
3. Exact finite graph certificates (BFS distances, strict derivation trees, and unclipped
   oriented-edge closure of Pareto frontiers) for G15, G12, and G19, plus exact two-source
   prices, pointwise removal (24,46) vs (24,14), double-sided replay (22,15) vs (54,15)/(22,47),
   and the free-singleton global lower bound pi_t(G19) >= 32t+8.
4. Abstract menu pairs at Q=8 (17/17 vs (12,5)), Q=16 (37/37 vs 39 at (25,13)), and
   Q=32 (79/79 vs 81 at (57,23)), numerical flux-cone checks, and dyadic exchange exclusion.
"""

if not __debug__:
    raise SystemExit("ERROR: verify.py uses assert statements; run without python -O.")

import hashlib
import re
from collections import deque
from pathlib import Path

PKG = Path(__file__).resolve().parent
SRC = PKG / "src"


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--.*", "", text)
    return text


def bfs_distances(adj: list[list[int]]) -> list[list[int]]:
    n = len(adj)
    dists = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    q.append(v)
        assert all(x >= 0 for x in d), f"Graph disconnected from {s}"
        dists.append(d)
    return dists


def fits(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a[0] <= b[0] and a[1] <= b[1]


def verify_exact_frontier(
    name: str,
    adj: list[list[int]],
    x: int,
    y: int,
    menus: list[list[tuple[int, int]]],
) -> list[list[int]]:
    n = len(adj)
    assert len(menus) == n
    for u, nbrs in enumerate(adj):
        assert len(nbrs) == len(set(nbrs)), f"{name}: duplicate edge at {u}"
        assert u not in nbrs, f"{name}: self-loop at {u}"
        for v in nbrs:
            assert 0 <= v < n and u in adj[v], f"{name}: asymmetric edge {u}-{v}"
    dists = bfs_distances(adj)
    assert (1, 0) in menus[x] and (0, 1) in menus[y], f"{name}: missing source unit"
    for v, mv in enumerate(menus):
        assert all(a >= 0 and b >= 0 and a + b > 0 for a, b in mv)
        for c in mv:
            if (v == x and c == (1, 0)) or (v == y and c == (0, 1)):
                continue
            ok = False
            for w in adj[v]:
                mw = menus[w]
                for a in mw:
                    for b in mw:
                        if c == (a[0] + b[0], a[1] + b[1]) and sum(a) > 0 and sum(b) > 0:
                            ok = True
                            break
                    if ok:
                        break
                if ok:
                    break
            assert ok, f"{name}: uncertified entry {c} at vertex {v}"
    for v, nbrs in enumerate(adj):
        mv = menus[v]
        for w in nbrs:
            mw = menus[w]
            for a in mv:
                for b in mv:
                    s = (a[0] + b[0], a[1] + b[1])
                    assert any(fits(c, s) for c in mw), (
                        f"{name}: closure failed on {v}->{w} for {a}+{b}={s}"
                    )
    return dists


def min_right(menu1: list[tuple[int, int]], menu2: list[tuple[int, int]], left: int) -> int:
    best = None
    for a in menu1:
        if a[0] <= left:
            rem = left - a[0]
            for b in menu2:
                if b[0] <= rem:
                    cand = a[1] + b[1]
                    if best is None or cand < best:
                        best = cand
    assert best is not None
    return best


def pair_price(menu1: list[tuple[int, int]], menu2: list[tuple[int, int]], cap: int) -> tuple[int, tuple[int, int]]:
    best_p = 0
    witness = (0, 0)
    for a in range(cap + 1):
        mr = min_right(menu1, menu2, a)
        if mr > 0:
            p = a + mr
            if p > best_p:
                best_p = p
                witness = (a, mr - 1)
    return best_p, witness


def verify_lean_package() -> None:
    src_files = sorted(p for p in SRC.iterdir() if p.is_file())
    assert all(p.suffix == ".lean" for p in src_files), "Non-.lean file in src/"
    assert not any(p.name.endswith(".bak") for p in src_files), ".bak file in src/"

    seen: set[str] = set()
    order: list[str] = []

    def visit(mod: str) -> None:
        if mod in seen:
            return
        seen.add(mod)
        p = SRC / f"{mod}.lean"
        assert p.is_file(), f"Missing imported module: {mod}"
        txt = p.read_text(encoding="utf-8")
        for imp in re.findall(r"^import\s+([\w.]+)", txt, re.M):
            root = imp.split(".", 1)[0]
            if root in {"Mathlib", "Std", "Init", "Lean", "Batteries", "Aesop", "ProofWidgets", "Qq", "Plausible", "ImportGraph", "LeanSearchClient"}:
                continue
            target_p = SRC / (imp.replace(".", "/") + ".lean")
            assert target_p.is_file(), f"Missing local imported module {imp} (referenced by {mod})"
            visit(imp.replace(".", "/"))
        order.append(mod)

    visit("PaperL2Audit")
    assert len(order) == len(src_files), (
        f"Unreachable modules in src/: {set(p.stem for p in src_files) - set(order)}"
    )

    manifest = PKG / "SOURCES.sha256"
    assert manifest.is_file(), "Missing SOURCES.sha256"
    expected = {}
    for ln in manifest.read_text(encoding="utf-8").splitlines():
        if ln.strip():
            h, rel = ln.split(None, 1)
            expected[rel.strip()] = h
    for rel, h in expected.items():
        fpath = PKG / rel
        assert fpath.is_file(), f"Missing pinned file: {rel}"
        digest = hashlib.sha256(fpath.read_bytes()).hexdigest()
        assert digest == h, f"SHA-256 mismatch for {rel}"
    assert {rel for rel in expected if rel.startswith("src/")} == {f"src/{p.name}" for p in src_files}, (
        "Manifest src/ file set mismatch"
    )

    bad_pat = re.compile(r"\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)\b")
    for p in src_files:
        code = strip_lean_comments(p.read_text(encoding="utf-8"))
        hits = bad_pat.findall(code)
        assert not hits, f"Disallowed token {hits} in {p.name}"

    audit_txt = (SRC / "PaperL2Audit.lean").read_text(encoding="utf-8")
    decls = re.findall(r"^#print axioms (\S+)", audit_txt, re.M)
    print(f"LEAN PACKAGE: {len(src_files)} modules, complete closure, SOURCES.sha256 OK, {len(decls)} audited declarations.")


def verify_crossing() -> None:
    for m in range(2, 7):
        n = 4 * m + 2
        # 0=target0, 1=target1, 2..2+m-1=gate0, 2+m..2+2m-1=gate1, 2+2m..2+3m-1=left, 2+3m..2+4m-1=right
        adj: list[list[int]] = [[] for _ in range(n)]

        def add(u: int, v: int) -> None:
            adj[u].append(v)
            adj[v].append(u)

        for i in range(m):
            g0, g1 = 2 + i, 2 + m + i
            li = 2 + 2 * m + i
            ri0 = 2 + 3 * m + i
            ri1 = 2 + 3 * m + ((i + 1) % m)
            add(li, g0); add(ri0, g0); add(g0, 0)
            add(li, g1); add(ri1, g1); add(g1, 1)
        _ = bfs_distances(adj)
        for d in (0, 1):
            stock = [0] * n
            for i in range(m):
                stock[2 + 2 * m + i] = 2
                stock[2 + 3 * m + i] = 2
            assert sum(stock) == 4 * m
            for i in range(m):
                g = 2 + d * m + i
                li = 2 + 2 * m + i
                ri = 2 + 3 * m + ((i + d) % m)
                assert g in adj[li] and stock[li] >= 2
                stock[li] -= 2; stock[g] += 1
                assert g in adj[ri] and stock[ri] >= 2
                stock[ri] -= 2; stock[g] += 1
                assert d in adj[g] and stock[g] >= 2
                stock[g] -= 2; stock[d] += 1
            assert stock[d] == m and sum(stock) == m
    print("CROSSING: verified G(m) for m=2..6 (order 4m+2, connected, separate replays exact).")


def verify_G15() -> None:
    adj = [
        [1, 2], [0, 3], [0, 4, 5], [1, 6], [2, 7],
        [2, 8], [3, 11], [4, 10], [5, 9], [8, 14],
        [7, 12, 13], [6, 12, 14], [10, 11], [10], [9, 11],
    ]
    menus = [
        [(0, 32), (8, 30), (14, 24), (16, 16), (30, 8), (32, 0)],
        [(0, 16), (8, 14), (16, 12), (24, 10), (32, 8), (40, 6), (48, 4), (56, 2), (64, 0)],
        [(0, 16), (14, 8), (16, 0)],
        [(0, 8), (8, 6), (16, 4), (24, 2), (32, 0)],
        [(0, 32), (2, 24), (4, 16), (6, 8), (8, 0)],
        [(0, 8), (16, 7), (32, 0)],
        [(0, 4), (8, 2), (16, 0)],
        [(0, 16), (2, 8), (4, 0)],
        [(0, 4), (16, 3), (32, 2), (48, 1), (64, 0)],
        [(0, 2), (16, 1), (32, 0)],
        [(0, 8), (2, 0)],
        [(0, 2), (8, 0)],
        [(0, 4), (4, 0)],
        [(0, 16), (1, 0)],
        [(0, 1), (16, 0)],
    ]
    dists = verify_exact_frontier("G15", adj, 13, 14, menus)
    assert dists[13][0] == 5 and dists[14][0] == 5
    m0 = menus[0]
    assert any(fits((a[0] + b[0], a[1] + b[1]), (24, 46)) for a in m0 for b in m0)
    assert not any(fits(a, (24, 14)) for a in m0)
    p1, w1 = pair_price(m0, [(0, 0)], 32)
    assert p1 == 45 and w1[0] + w1[1] == 44
    p2, w2 = pair_price(m0, m0, 64)
    assert p2 == 77 and w2 == (61, 15)
    print(f"G15: exact frontier OK, d(13,0)=d(14,0)=5, (24,46) wins 2 while (24,14) fails 1, R_1={p1}, R_2={p2}.")


def verify_G12() -> None:
    edges = [
        (0, 4), (4, 5), (2, 5), (0, 6), (6, 7), (7, 8), (2, 8),
        (1, 7), (4, 9), (3, 9), (1, 10), (10, 11), (3, 11),
    ]
    adj: list[list[int]] = [[] for _ in range(12)]
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    menus = [
        [(0, 8), (1, 0)],
        [(0, 1), (8, 0)],
        [(0, 8), (4, 6), (8, 0)],
        [(0, 8), (8, 0)],
        [(0, 16), (1, 8), (2, 0)],
        [(0, 16), (3, 8), (4, 0)],
        [(0, 4), (2, 0)],
        [(0, 2), (4, 0)],
        [(0, 4), (4, 2), (8, 0)],
        [(0, 16), (3, 8), (4, 0)],
        [(0, 2), (8, 1), (16, 0)],
        [(0, 4), (8, 3), (16, 0)],
    ]
    dists = verify_exact_frontier("G12", adj, 0, 1, menus)
    assert all(dists[s][t] == 3 for s in (0, 1) for t in (2, 3))
    assert any(fits(a, (4, 6)) for a in menus[2])
    assert not any(fits(a, (4, 6)) for a in menus[3])
    print("G12: exact frontier OK, all cross distances 3, (4,6) solves 2 and fails 3.")


def verify_G19() -> None:
    adj = [
        [1, 7, 12], [0, 2], [1, 3, 5], [2, 4], [3, 17],
        [2, 6], [5, 18], [0, 8], [7, 9], [8, 10],
        [9, 11, 17], [10, 18], [0, 13], [12, 14], [13, 15],
        [14, 16, 18], [15, 17], [4, 10, 16], [6, 11, 15],
    ]
    menus = [
        [(0, 32), (4, 30), (8, 24), (16, 16), (24, 8), (30, 4), (32, 0)],
        [(0, 16), (8, 8), (16, 0)],
        [(0, 8), (8, 0)],
        [(0, 16), (3, 8), (4, 0)],
        [(0, 16), (1, 8), (2, 0)],
        [(0, 4), (8, 3), (16, 0)],
        [(0, 2), (8, 1), (16, 0)],
        [(0, 32), (2, 28), (4, 24), (6, 20), (8, 16), (10, 12), (12, 8), (14, 4), (16, 0)],
        [(0, 16), (2, 12), (4, 8), (6, 4), (8, 0)],
        [(0, 8), (2, 4), (4, 0)],
        [(0, 4), (2, 0)],
        [(0, 2), (4, 0)],
        [(0, 16), (4, 14), (8, 12), (12, 10), (16, 8), (20, 6), (24, 4), (28, 2), (32, 0)],
        [(0, 8), (4, 6), (8, 4), (12, 2), (16, 0)],
        [(0, 4), (4, 2), (8, 0)],
        [(0, 2), (4, 0)],
        [(0, 4), (2, 0)],
        [(0, 8), (1, 0)],
        [(0, 1), (8, 0)],
    ]
    dists = verify_exact_frontier("G19", adj, 17, 18, menus)
    assert max(max(r) for r in dists) == 5
    assert dists[0][17] == 5 and dists[0][18] == 5
    m0 = menus[0]
    for z in range(19):
        for f in m0:
            assert any(fits(g, f) for g in menus[z])
    p1, _ = pair_price(m0, [(0, 0)], 32)
    p2, w2 = pair_price(m0, m0, 64)
    assert p1 == 39 and p2 == 69 and w2[0] + w2[1] == 68
    assert not any(fits((a[0] + b[0], a[1] + b[1]), (61, 7)) for a in m0 for b in m0)
    assert not any(fits(a, (22, 15)) for a in m0)
    assert any(fits((a[0] + b[0], a[1] + b[1]), (54, 15)) for a in m0 for b in m0)
    assert any(fits((a[0] + b[0], a[1] + b[1]), (22, 47)) for a in m0 for b in m0)
    w = [4, 8, 16, 8, 8, 32, 16, 8, 8, 8, 8, 8, 2, 1, 2, 4, 8, 8, 8]
    free = {4, 7, 8, 9, 10, 11, 16, 17}
    assert w[13] == 1 and w[5] == 32 and 5 not in free and len(free) == 8
    for u, nbrs in enumerate(adj):
        lim = w[u] if u in free else 2 * w[u]
        for v in nbrs:
            assert w[v] <= lim
    print(f"G19: exact frontier OK, diam=5, R_1={p1}, R_2={p2}, double-sided replay OK, pi_t(G19)>=32t+8 OK.")


def verify_abstract_menus() -> None:
    U8 = [(0, 8), (1, 7), (2, 6), (5, 5), (6, 2), (8, 0)]
    V8 = [(0, 8), (1, 7), (2, 6), (5, 4), (7, 1), (8, 0)]
    assert pair_price(U8, U8, 16)[0] == 17
    assert pair_price(V8, V8, 16)[0] == 17
    assert pair_price(U8, V8, 16)[0] == 18
    assert not any(fits((a[0] + b[0], a[1] + b[1]), (12, 5)) for a in U8 for b in V8)

    A16 = [(0, 16), (4, 14), (10, 10), (12, 6), (16, 0)]
    B16 = [(0, 16), (4, 14), (10, 8), (14, 4), (16, 0)]
    assert pair_price(A16, A16, 32)[0] == 37
    assert pair_price(B16, B16, 32)[0] == 37
    assert pair_price(A16, B16, 32)[0] == 39
    assert not any(fits((a[0] + b[0], a[1] + b[1]), (25, 13)) for a in A16 for b in B16)

    A32 = [(0, 32), (6, 30), (12, 26), (18, 24), (28, 8), (32, 0)]
    B32 = [(0, 32), (6, 30), (16, 24), (26, 18), (30, 4), (32, 0)]
    for M in (A32, B32):
        assert (0, 32) in M and (32, 0) in M
        for a, b in M:
            assert a % 2 == 0 and b % 2 == 0
            assert (a, b) in ((32, 0), (0, 32)) or a + b >= 34
            assert 2 * a + b >= 64 or a + 2 * b >= 64
        assert any(fits(p, (6, 30)) for p in M)
        assert not any(fits(p, (8, 28)) for p in M)
    assert pair_price(A32, A32, 64)[0] == 79
    assert pair_price(B32, B32, 64)[0] == 79
    assert pair_price(A32, B32, 64)[0] == 81
    assert not any(fits((a[0] + b[0], a[1] + b[1]), (57, 23)) for a in A32 for b in B32)
    print("MENUS: Q=8 (17/17 vs 18), Q=16 (37/37 vs 39), Q=32 (79/79 vs 81, flux + exchange exclusion) OK.")


def main() -> None:
    verify_lean_package()
    verify_crossing()
    verify_G15()
    verify_G12()
    verify_G19()
    verify_abstract_menus()
    print("PASS")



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
    _required = {
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        "verify.py",
        "src/Adaptive.lean",
        "src/Core.lean",
        "src/Crossing.lean",
        "src/Flux.lean",
        "src/PaperL2Audit.lean",
        "src/Separations.lean",
        "src/TwoPiles.lean",
        "supplement/price-frontier.json",
        "supplement/validate.py",
        "supplement/win2.json",
        "supplement/win3.json",
    }
    for _rel in sorted(_required):
        assert (_pkg / _rel).is_file(), f"Missing required package file: {_rel}"
    _expected = set(_required) | {
        _p.relative_to(_pkg).as_posix()
        for _p in (_pkg / "src").rglob("*.lean")
    }
    _supp = _pkg / "supplement"
    if _supp.is_dir():
        _expected.update(_p.relative_to(_pkg).as_posix() for _p in _supp.rglob("*") if _p.is_file())
    assert _pinned == _expected, (
        f"SOURCES.sha256 inventory mismatch: unpinned={sorted(_expected - _pinned)}, extra={sorted(_pinned - _expected)}"
    )

if __name__ == "__main__":
    _assert_exact_pin_set()
    main()
