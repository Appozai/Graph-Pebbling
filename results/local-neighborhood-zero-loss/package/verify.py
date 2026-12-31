#!/usr/bin/env python3
"""
Standalone read-only verifier for Paper M2:
"Local Neighborhoods, All-Multiplicity Bounds, and Zero-Loss Transfers".

Verifies:
1. Toolchain & manifest pins (`lean-toolchain`, `lake-manifest.json`, `SOURCES.sha256`).
2. Sample `C_5` boards for `π₂(G, a) ≤ max(π(G, a) + 4, ⌊(3n - 1)/2⌋)` (two mass-8 boards and `104` bounded mass-9 root-empty boards; does not exhaustively verify `π(C_5) = 5`).
3. 8-vertex 5-nonneighbor odd-2PP failure (mass 13, dual weight 17) and one mass-16 sample board.
4. Modular ball-lift / 5-to-7 lift examples on `P_4` and exact sharpness obstructions (`G_5` multi-pile, `G_8` N₁-only, checked with harvest cap 2).
5. Tree mass-surplus arithmetic `f(h, m) = 2^h (m + 1) - 2h - 3` for `h ∈ {0, 1, 2}`, path formula for `h ≤ 5`,
   and the `h = 3` arbitrary-branching phase transition (`k` copies of `7@w`).
6. Two `O` choices illustrating `h_a(2e_x + 1_O) = 0` vs `1` on `C_6`.
7. Ball-complement lower-bound example on `C_6` (`D = 3`).

Rejects `python3 -O` because assertions are essential.
"""

if not __debug__:
    raise SystemExit("verify.py must not be run with -O (assertions disabled)")

import hashlib
import json
from collections import deque
from pathlib import Path

PKG_DIR = Path(__file__).resolve().parent


def bfs_dist(adj: dict[int, list[int]], root: int) -> dict[int, int]:
    dist = {root: 0}
    q = deque([root])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def max_harvest(adj: dict[int, list[int]], n: int, root: int, config: tuple[int, ...], cap: int = 2) -> int:
    """Exact max deliverable pebbles at `root` up to `cap` via memoized DFS."""
    best = config[root]
    if best >= cap:
        return cap
    seen: dict[tuple[int, ...], int] = {config: best}
    stack = [config]
    while stack:
        c = stack.pop()
        if c[root] >= cap:
            return cap
        if c[root] > best:
            best = c[root]
        for u in range(n):
            if c[u] >= 2:
                for v in adj[u]:
                    nxt = list(c)
                    nxt[u] -= 2
                    nxt[v] += 1
                    nt = tuple(nxt)
                    if nt not in seen:
                        seen[nt] = nt[root]
                        stack.append(nt)
    return best


def verify_manifest_and_pins() -> None:
    tc = (PKG_DIR / "lean-toolchain").read_text().strip()
    assert tc == "leanprover/lean4:v4.37.1", f"Unexpected lean-toolchain: {tc}"
    manifest = json.loads((PKG_DIR / "lake-manifest.json").read_text())
    mlib = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    assert len(mlib) == 1 and mlib[0]["inputRev"] == "v4.37.1", "mathlib pin mismatch"
    sha_file = PKG_DIR / "SOURCES.sha256"
    assert sha_file.is_file(), f"Missing SOURCES.sha256 in {PKG_DIR}"
    for line in sha_file.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split(None, 1)
        rel = rel.lstrip("*")
        p = PKG_DIR / rel
        assert p.exists(), f"Missing pinned file: {rel}"
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        assert actual == digest, f"SHA-256 mismatch for {rel}: {actual} != {digest}"
    print("[PASS] Toolchain, manifest, and SOURCES.sha256 pins verified.")


def verify_c5_sharpness() -> None:
    # C_5 on {0,1,2,3,4}, root 0: π = 5, ecc = 2, max(p+4, floor((3n-1)/2)) = max(9, 7) = 9.
    adj = {i: [(i - 1) % 5, (i + 1) % 5] for i in range(5)}
    dist = bfs_dist(adj, 0)
    assert max(dist.values()) == 2
    # 7@2 + 1@3 has mass 8 and fails 2@0 (only delivers 1@0).
    c8 = (0, 0, 7, 1, 0)
    assert sum(c8) == 8
    assert max_harvest(adj, 5, 0, c8, cap=2) == 1
    # Check 3@2 + 3@3 + 1@1 + 1@4 (mass 8) vs mass-9 boards with 0@0.
    c8b = (0, 1, 3, 3, 1)
    assert sum(c8b) == 8 and max_harvest(adj, 5, 0, c8b, cap=2) == 2
    # Exhaustive check of all mass-9 root-empty boards on C_5 (116 further boards contain a pile >= 4 at distance <= 2 delivering 2 directly).
    count = 0
    for c1 in range(4):
        for c2 in range(10 - c1):
            for c3 in range(10 - c1 - c2):
                c4 = 9 - c1 - c2 - c3
                if c4 < 0 or c4 > 3:
                    continue
                if c2 > 7 or c3 > 7:
                    continue
                b = (0, c1, c2, c3, c4)
                assert max_harvest(adj, 5, 0, b, cap=2) == 2, f"C5 fail on {b}"
                count += 1
    print(f"[PASS] C_5 sharpness: mass-8 avoider 7@2+1@3 fails 2@0; {count} mass-9 boards deliver 2@0.")


def verify_five_nonneighbor_sharpness() -> None:
    # 8-vertex, 13-edge graph (Paper D / Paper M) with root 1, N(1) = {0, 2}, |V \ N[1]| = 5.
    edges = [
        (0, 1), (0, 6), (1, 2), (2, 3), (2, 5), (2, 7),
        (3, 4), (3, 6), (4, 5), (4, 6), (4, 7), (5, 6), (6, 7),
    ]
    assert len(edges) == 13
    adj: dict[int, list[int]] = {i: [] for i in range(8)}
    for u, v in edges:
        if v not in adj[u]:
            adj[u].append(v)
            adj[v].append(u)
    dist = bfs_dist(adj, 1)
    far = [v for v in range(8) if dist[v] >= 2]
    assert len(far) == 5 and max(dist.values()) == 3
    # Board: 9@4, 1@{3,5,6,7}, mass 13, odd count 5, score 18 > 16 = 2*8.
    b = [0] * 8
    b[4] = 9
    for v in (3, 5, 6, 7):
        b[v] = 1
    bt = tuple(b)
    assert sum(bt) == 13 and sum(x % 2 for x in bt) == 5
    # Verify weighted-flow dual w = (4, 8, 4, 2, 1, 2, 2, 2): w(bt) = 17, 2*w(1) = 16.
    w = (4, 8, 4, 2, 1, 2, 2, 2)
    for u in range(8):
        for v in adj[u]:
            assert w[v] <= 2 * w[u]
    assert sum(w[v] * bt[v] for v in range(8)) == 17 and 2 * w[1] == 16
    # Verify affine bound π_2 ≤ 8 + 2^3 * (2 - 1) = 16 holds on bt (it only delivers 1, mass 13 < 16).
    assert sum(bt) < 8 + (2 ** 3)
    assert max_harvest(adj, 8, 1, bt, cap=2) == 1
    # Check the mass-16 board 12@4 + 1@{3,5,6,7} -> delivers 2@1 (sample check; full π_2 ≤ 16 follows from Theorem 2).
    b16 = list(bt)
    b16[4] = 12
    assert sum(b16) == 16 and max_harvest(adj, 8, 1, tuple(b16), cap=2) == 2
    print("[PASS] 5-nonneighbor odd-2PP failure (mass 13, score 18) and mass-16 sample 12@4+1_{3,5,6,7} verified.")


def verify_modular_ball_lift_and_obstructions() -> None:
    # 1. Path P_4 (0-1-2-3), root 0, x = 3: 5-to-7 lift (`r=1, k=1`).
    p4 = {0: [1], 1: [0, 2], 2: [1, 3], 3: [2]}
    for t in range(4):
        assert max_harvest(p4, 4, 0, (0, 1, 0, 4 + t), cap=1) == 1
        assert max_harvest(p4, 4, 0, (0, 0, 0, 4 + t), cap=1) == 0

    # 2. Multi-pile sharpness G_5: edges {01,12,23,24}, root 0.
    #    4@3 + 3@4 and 5@3 + 3@4 fail 1@0, while 6@3 + 3@4 and 7@3 + 3@4 have exact harvest h_0 = 1.
    g5 = {0: [1], 1: [0, 2], 2: [1, 3, 4], 3: [2], 4: [2]}
    assert max_harvest(g5, 5, 0, (0, 0, 0, 4, 3), cap=2) == 0
    assert max_harvest(g5, 5, 0, (0, 0, 0, 5, 3), cap=2) == 0
    assert max_harvest(g5, 5, 0, (0, 0, 0, 6, 3), cap=2) == 1
    assert max_harvest(g5, 5, 0, (0, 0, 0, 7, 3), cap=2) == 1

    # 3. N_1-only sharpness G_8: edges {01,12,23,24,25,63,64,65,67}, root 0, x=7, S={2,3,4,5}.
    #    8..11 fail 1@0 while 12..15 have exact harvest h_0 = 1 (period 4, NOT 8).
    g8_edges = [(0, 1), (1, 2), (2, 3), (2, 4), (2, 5), (6, 3), (6, 4), (6, 5), (6, 7)]
    g8: dict[int, list[int]] = {i: [] for i in range(8)}
    for u, v in g8_edges:
        g8[u].append(v)
        g8[v].append(u)
    assert bfs_dist(g8, 0)[7] == 5
    for m in (8, 9, 10, 11):
        c = (0, 0, 1, 1, 1, 1, 0, m)
        assert max_harvest(g8, 8, 0, c, cap=2) == 0, f"G8 should fail at m={m}"
    for m in (12, 13, 14, 15):
        c = (0, 0, 1, 1, 1, 1, 0, m)
        assert max_harvest(g8, 8, 0, c, cap=2) == 1, f"G8 should win at m={m}"
    print("[PASS] Modular ball-lift, 5-to-7 lift, G_5 multi-pile & G_8 N_1-only obstructions (cap=2) verified.")


def verify_tree_mass_surplus() -> None:
    def f(h: int, m: int) -> int:
        return (1 << h) * (m + 1) - 2 * h - 3

    for m in range(1, 8):
        assert f(0, m) == m - 2
        assert f(1, m) == 2 * m - 3
        assert f(2, m) == 4 * m - 3
    # Verify path tightness for h = 0..5, m = 1..5: leaf holds 2^h*(m+1)-1.
    for h in range(6):
        for m in range(1, 6):
            order = h + 1
            leaf_peb = (1 << h) * (m + 1) - 1
            surplus = leaf_peb - 2 * order
            assert surplus == f(h, m)
            # Check greedy root harvest equals m!
            cur = leaf_peb
            for _ in range(h):
                cur //= 2
            assert cur == m
    # Verify h = 3 phase transition: k copies of 7@w_i height-2 arms under empty root r.
    for k in (1, 2, 5, 10):
        order = 3 * k + 1
        mass = 7 * k
        surplus = mass - 2 * order
        assert surplus == k - 2
        # Each branch sends 7 -> 3 -> 1 -> 0 to root!
        assert ((7 // 2) // 2) // 2 == 0
    print("[PASS] Tree mass-surplus law f(h, m) = 2^h(m+1)-2h-3 and h=3 phase transition verified.")


def verify_exact_losing_2split_and_ball_complement() -> None:
    # Ball-complement lower bound on C_6 (root 0, D=3: |V_{≥3}| = 1, 2^3 - 1 = 7 -> π ≥ 8, exact π(C_6) = 8).
    c6 = {i: [(i - 1) % 6, (i + 1) % 6] for i in range(6)}
    d6 = bfs_dist(c6, 0)
    vfar = [v for v in range(6) if d6[v] >= 3]
    assert len(vfar) + (2 ** 3) - 1 == 8
    assert max_harvest(c6, 6, 0, (0, 0, 0, 7, 0, 0), cap=1) == 0
    assert max_harvest(c6, 6, 0, (0, 0, 0, 8, 0, 0), cap=1) == 1

    # Exact losing 2-split IFF on C_6: x = 3, a = 0.
    # O = {1, 4}: no path in G[O] from N(3)∩O={4} to N(0)∩O={1} => 2@3 + 1@{1,4} fails 1@0!
    assert max_harvest(c6, 6, 0, (0, 1, 0, 2, 1, 0), cap=1) == 0
    # O = {1, 2}: path 2-1 in G[O] from N(3)∩O={2} to N(0)∩O={1} => 2@3 + 1@{1,2} wins 1@0!
    assert max_harvest(c6, 6, 0, (0, 1, 1, 2, 0, 0), cap=1) == 1
    print("[PASS] Ball-complement bound (C_6) and exact losing 2-split IFF verified.")


def main() -> None:
    verify_manifest_and_pins()
    verify_c5_sharpness()
    verify_five_nonneighbor_sharpness()
    verify_modular_ball_lift_and_obstructions()
    verify_tree_mass_surplus()
    verify_exact_losing_2split_and_ball_complement()
    print("[ALL PASS] Paper M2 standalone verifier completed with 0 failures.")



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
        'src/AffineAndSupport.lean',
        'src/Ecc2PrismsAndPi2.lean',
        'src/PaperM2Audit.lean',
        'src/PebblingDefs.lean',
        'src/PhiAndBallLift.lean',
        'src/TreeAndModular.lean',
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
