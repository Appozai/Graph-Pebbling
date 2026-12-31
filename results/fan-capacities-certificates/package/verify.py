#!/usr/bin/env python3
"""
Standalone read-only verifier for Paper T3:
"Fan Capacities, Shared Budgets, and Failure Certificates".

Checks:
1. Toolchain, lakefile, manifest pins, and SOURCES.sha256 (required).
2. Static hygiene of packaged Lean 4.37.1 source files (no sorry/admit/axiom/native_decide).
3. Selected-fan shared-budget response calculus, attaining schedules, and exhaustive
   interleaving checks on small feeder/fan/downstream graphs (including nested target subtrees).
4. Shared-stock bounded failure-certificate row systems (FeederRows, FanResponseRows,
   one-hot big-M selector) across single and multi-architecture families, plus an explicit
   selected-vs-unrestricted separation witness.
5. Flexible collector single-source packet-cut criterion, split-network integral max-flow,
   and physical decoding into t helper-internally-disjoint, quota-respecting simple paths
   on concrete small graphs (including the t = 0 vacuous boundary check).

Single-threaded, pure Python stdlib, < 50 MB RAM.
Must be run WITHOUT -O so assertions remain active.
"""

if not __debug__:
    raise SystemExit("ERROR: verify.py must not be run with -O (assertions disabled)")

import collections
import dataclasses
import hashlib
import itertools
import json
import re
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

PKG_DIR = Path(__file__).resolve().parent
SRC_DIR = PKG_DIR / "src"

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.37.1"
EXPECTED_MATHLIB_REV = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"


# ---------------------------------------------------------------------------
# 1. Manifest, toolchain, and static Lean hygiene checks
# ---------------------------------------------------------------------------

def check_pins_and_hygiene() -> dict:
    tc = (PKG_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == EXPECTED_TOOLCHAIN, f"Unexpected toolchain: {tc!r}"

    lakefile = (PKG_DIR / "lakefile.toml").read_text(encoding="utf-8")
    assert 'rev = "v4.37.1"' in lakefile, "lakefile.toml must pin mathlib rev v4.37.1"

    manifest = json.loads((PKG_DIR / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_entries = [p for p in manifest.get("packages", []) if p.get("name") == "mathlib"]
    assert len(mathlib_entries) == 1, "Expected exactly one mathlib entry in lake-manifest.json"
    assert mathlib_entries[0]["rev"] == EXPECTED_MATHLIB_REV, "Unexpected mathlib commit rev"
    assert mathlib_entries[0]["inputRev"] == "v4.37.1", "Unexpected mathlib inputRev"

    lean_files = sorted(SRC_DIR.glob("*.lean"))
    assert len(lean_files) == 7, f"Expected 7 Lean files, got {len(lean_files)}"
    forbidden_patterns = [
        r"\bsorry\b",
        r"\badmit\b",
        r"\bnative_decide\b",
        r"\bLean\.ofReduceBool\b",
        r"(?m)^\s*(?:private\s+)?axiom\b",
        r"(?m)^\s*import\s+Mathlib\s*$",
    ]
    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        # Strip block and line comments so prose in comments does not false-positive
        code = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        for pat in forbidden_patterns:
            m = re.search(pat, code)
            assert m is None, f"Forbidden pattern {pat!r} matched in {lf.name}: {m.group(0)!r}"

    sha_file = PKG_DIR / "SOURCES.sha256"
    sha_checked = 0
    assert sha_file.is_file(), f"Missing SOURCES.sha256 in {PKG_DIR}"
    for line in sha_file.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split(None, 1)
        rel = rel.lstrip("*")
        target = PKG_DIR / rel
        assert target.exists(), f"Missing file listed in SOURCES.sha256: {rel}"
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        assert actual == digest, f"SHA-256 mismatch for {rel}: {actual} != {digest}"
        sha_checked += 1

    return {"toolchain": tc, "lean_files": len(lean_files), "sha256_checked": sha_checked}


# ---------------------------------------------------------------------------
# 2. Selected-fan shared-budget response & exhaustive interleaving checks
# ---------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True)
class RootedTree:
    vertex: int
    children: Tuple["RootedTree", ...] = ()

    def vertices(self) -> List[int]:
        out = [self.vertex]
        for c in self.children:
            out.extend(c.vertices())
        return out

    def arcs(self) -> List[Tuple[int, int]]:
        out: List[Tuple[int, int]] = []
        for c in self.children:
            out.append((c.vertex, self.vertex))
            out.extend(c.arcs())
        return out


def greedy_tree_stock(config: Sequence[int], tree: RootedTree) -> int:
    return config[tree.vertex] + sum(greedy_tree_stock(config, c) // 2 for c in tree.children)


def tree_mass(config: Sequence[int], tree: RootedTree) -> int:
    return config[tree.vertex] + sum(tree_mass(config, c) for c in tree.children)


def fan_response(config: Sequence[int], targets: Set[int], tree: RootedTree, b: int) -> int:
    def child_resp(children: Tuple[RootedTree, ...], rem: int) -> int:
        if not children:
            return 0
        head, rest = children[0], children[1:]
        return max(
            child_resp(rest, rem - k) + fan_response(config, targets, head, k) // 2
            for k in range(rem + 1)
        )

    if tree.vertex in targets:
        return config[tree.vertex] + max(
            a + child_resp(tree.children, b - a) for a in range(b + 1)
        )
    return config[tree.vertex] + child_resp(tree.children, b)


def optimal_allocation(config: Sequence[int], targets: Set[int], tree: RootedTree, b: int) -> Dict[int, int]:
    """Return an explicit legal arrival map (vertex -> arrivals) attaining fan_response."""
    def solve_forest(children: Tuple[RootedTree, ...], rem: int) -> Tuple[int, Dict[int, int]]:
        if not children:
            return 0, {}
        head, rest = children[0], children[1:]
        best_val = -1
        best_alloc: Dict[int, int] = {}
        for k in range(rem + 1):
            r_val, r_alloc = solve_forest(rest, rem - k)
            h_val, h_alloc = solve_tree(head, k)
            total = r_val + h_val // 2
            if total > best_val:
                best_val = total
                merged = dict(r_alloc)
                merged.update(h_alloc)
                best_alloc = merged
        return best_val, best_alloc

    def solve_tree(t: RootedTree, rem: int) -> Tuple[int, Dict[int, int]]:
        if t.vertex in targets:
            best_val = -1
            best_alloc: Dict[int, int] = {}
            for a in range(rem + 1):
                c_val, c_alloc = solve_forest(t.children, rem - a)
                total = config[t.vertex] + a + c_val
                if total > best_val:
                    best_val = total
                    merged = dict(c_alloc)
                    if a > 0:
                        merged[t.vertex] = a
                    best_alloc = merged
            return best_val, best_alloc
        c_val, c_alloc = solve_forest(t.children, rem)
        return config[t.vertex] + c_val, c_alloc

    val, alloc = solve_tree(tree, b)
    assert val == fan_response(config, targets, tree, b)
    assert sum(alloc.values()) <= b
    assert all(v in targets for v in alloc)
    return alloc


def simulate_moves(n: int, edges: Set[Tuple[int, int]], config: Sequence[int],
                   moves: Sequence[Tuple[int, int]]) -> Tuple[int, ...]:
    state = list(config)
    for u, v in moves:
        assert (u, v) in edges or (v, u) in edges, f"Non-edge move ({u}, {v})"
        assert state[u] >= 2, f"Illegal move ({u}, {v}) with stock {state[u]}"
        state[u] -= 2
        state[v] += 1
    return tuple(state)


def harvest_moves(config: List[int], tree: RootedTree) -> List[Tuple[int, int]]:
    moves: List[Tuple[int, int]] = []
    for c in tree.children:
        moves.extend(harvest_moves(config, c))
        while config[c.vertex] >= 2:
            config[c.vertex] -= 2
            config[tree.vertex] += 1
            moves.append((c.vertex, tree.vertex))
    return moves


def attaining_schedule(
    n: int,
    edges: Set[Tuple[int, int]],
    config: Sequence[int],
    feeder: RootedTree,
    downstream: RootedTree,
    fan: int,
    targets: Set[int],
) -> Tuple[List[Tuple[int, int]], Tuple[int, ...]]:
    # Explicit hypothesis checks
    f_verts = feeder.vertices()
    d_verts = downstream.vertices()
    assert len(f_verts) == len(set(f_verts)), "Feeder vertices must be distinct"
    assert len(d_verts) == len(set(d_verts)), "Downstream vertices must be distinct"
    assert feeder.vertex == fan, "Feeder root must be fan vertex"
    assert not (set(f_verts) & set(d_verts)), "Feeder and downstream must be vertex-disjoint"
    assert fan not in d_verts, "Fan vertex must lie outside downstream tree"
    assert targets.issubset(set(d_verts)), "All fan targets must lie in downstream tree"
    for u, v in feeder.arcs() + downstream.arcs():
        assert (u, v) in edges or (v, u) in edges, f"Tree arc ({u}, {v}) missing from graph"
    for t in targets:
        assert (fan, t) in edges or (t, fan) in edges, f"Fan edge ({fan}, {t}) missing from graph"

    state = list(config)
    moves: List[Tuple[int, int]] = []
    moves.extend(harvest_moves(state, feeder))
    budget = greedy_tree_stock(config, feeder) // 2
    assert state[fan] == greedy_tree_stock(config, feeder)

    alloc = optimal_allocation(config, targets, downstream, budget)
    for t, amt in sorted(alloc.items()):
        for _ in range(amt):
            assert state[fan] >= 2
            state[fan] -= 2
            state[t] += 1
            moves.append((fan, t))
    moves.extend(harvest_moves(state, downstream))

    final = simulate_moves(n, edges, config, moves)
    expected = fan_response(config, targets, downstream, budget)
    assert final[downstream.vertex] == expected, f"Schedule gave {final[downstream.vertex]} != {expected}"
    return moves, final


def exhaustive_selected_max(
    config: Sequence[int],
    feeder: RootedTree,
    downstream: RootedTree,
    fan: int,
    targets: Set[int],
    edges: Set[Tuple[int, int]],
) -> int:
    """BFS over all reachable states using ONLY the permitted directed arc families."""
    allowed: List[Tuple[int, int]] = []
    allowed.extend(feeder.arcs())
    for t in sorted(targets):
        assert (fan, t) in edges or (t, fan) in edges
        allowed.append((fan, t))
    allowed.extend(downstream.arcs())

    start = tuple(config)
    seen = {start}
    q = collections.deque([start])
    best = start[downstream.vertex]
    feeder_init = greedy_tree_stock(start, feeder)

    while q:
        st = q.popleft()
        if st[downstream.vertex] > best:
            best = st[downstream.vertex]
        # Verify invariant: feeder stock drops by 2 per fan firing, stays <= initial
        assert greedy_tree_stock(st, feeder) <= feeder_init
        for u, v in allowed:
            if st[u] >= 2:
                nxt = list(st)
                nxt[u] -= 2
                nxt[v] += 1
                nt = tuple(nxt)
                if nt not in seen:
                    seen.add(nt)
                    q.append(nt)
    return best


def verify_selected_fan_suite() -> dict:
    # Architecture 1: Nested target chain (fan 0 -> target root 1 <- target child 2 <- target leaf 3,
    # with fan edges 0-1, 0-2, 0-3, and feeder leaf 4 -> 0).
    edges1 = {(4, 0), (0, 1), (0, 2), (0, 3), (2, 1), (3, 2)}
    feeder1 = RootedTree(0, (RootedTree(4),))
    down1 = RootedTree(1, (RootedTree(2, (RootedTree(3),)),))
    targets1 = {1, 2, 3}
    checked = 0
    for c0, c4, c1, c2, c3 in itertools.product(range(3), range(3), range(2), range(2), range(3)):
        if c0 + c4 + c1 + c2 + c3 > 7:
            continue
        cfg = (c0, c1, c2, c3, c4)
        _, final = attaining_schedule(5, edges1, cfg, feeder1, down1, 0, targets1)
        exact = exhaustive_selected_max(cfg, feeder1, down1, 0, targets1, edges1)
        assert final[1] == exact, f"Mismatch on {cfg}: schedule {final[1]} vs BFS {exact}"
        checked += 1

    # Architecture 2: Non-target root with nested target subtree and sibling target leaf
    # fan 0, feeder 5->0, downstream root 1 (non-target) with children 2 (target, child 3 target) and 4 (target)
    edges2 = {(5, 0), (0, 2), (0, 3), (0, 4), (2, 1), (3, 2), (4, 1)}
    feeder2 = RootedTree(0, (RootedTree(5),))
    down2 = RootedTree(1, (RootedTree(2, (RootedTree(3),)), RootedTree(4)))
    targets2 = {2, 3, 4}
    # Test shared budget with odd surplus pooling across sibling targets (c2=1, c4=1, B=2)
    for cfg in [
        (4, 0, 1, 0, 1, 0),  # B=2: best puts 1 at 2 and 1 at 4 -> 2//2 + 2//2 = 2
        (3, 0, 1, 1, 1, 0),  # B=1: best puts 1 at 4 (or 2) -> (1+0)//2 + 2//2 = 1
        (2, 0, 0, 3, 1, 2),  # B=1: c3=3 gives 1 to 2, floor((2 + floor(2/2))/2) = 1
        (0, 1, 1, 2, 1, 5),  # B=1: feeder leaf 5 gives floor((0 + floor(5/2))/2) = 1
    ]:
        _, final = attaining_schedule(6, edges2, cfg, feeder2, down2, 0, targets2)
        exact = exhaustive_selected_max(cfg, feeder2, down2, 0, targets2, edges2)
        assert final[1] == exact, f"Arch2 mismatch on {cfg}: {final[1]} vs {exact}"
        checked += 1

    # Architecture 3: Nested 2-target response formula check (0, target, [0, target, []])
    nested = RootedTree(1, (RootedTree(2),))
    for B in range(8):
        assert fan_response((0, 0, 0), {1, 2}, nested, B) == B
    # Two sibling target leaves share one budget B -> floor(B/2)
    sib = RootedTree(1, (RootedTree(2), RootedTree(3)))
    for B in range(8):
        assert fan_response((0, 0, 0, 0), {2, 3}, sib, B) == B // 2

    return {"interleaving_cases_checked": checked}


# ---------------------------------------------------------------------------
# 3. Shared-stock bounded failure-certificate family checks
# ---------------------------------------------------------------------------

def build_and_check_failure_cert(
    config: Sequence[int], feeder: RootedTree, downstream: RootedTree, targets: Set[int], M: int
) -> Tuple[bool, Optional[dict]]:
    """Construct and validate the exact BoundedFailureCertificate row system."""
    assert tree_mass(config, feeder) + tree_mass(config, downstream) <= M
    J = M // 2
    K = M + J

    # Build exact feeder rows
    f_harvest: Dict[int, int] = {}
    f_half: Dict[int, int] = {}

    def fill_feeder(t: RootedTree) -> int:
        halves = sum(fill_feeder(c) for c in t.children)
        h = config[t.vertex] + halves
        z = h // 2
        f_harvest[t.vertex] = h
        f_half[t.vertex] = z
        assert h <= M and z <= J and 2 * z <= h <= 2 * z + 1
        assert h == config[t.vertex] + sum(f_half[c.vertex] for c in t.children)
        return z

    fill_feeder(feeder)
    b_star = f_half[feeder.vertex]
    assert b_star <= J

    # Build exact downstream response rows
    q_rows: Dict[int, List[int]] = {}
    z_rows: Dict[int, List[int]] = {}
    h_rows: Dict[int, List[List[int]]] = {}

    def fill_resp(t: RootedTree) -> List[int]:
        child_z = [fill_resp(c) for c in t.children]  # each returns q; store z separately
        # Build suffix table h[i][b] for i = 0..len(children) (matching suffixOfLen)
        m = len(t.children)
        hs = [[0] * (J + 1) for _ in range(m + 1)]
        for idx in range(m):
            c = t.children[m - 1 - idx]
            cz = z_rows[c.vertex]
            for b in range(J + 1):
                best = 0
                for k in range(b + 1):
                    val = hs[idx][b - k] + cz[k]
                    if val > best:
                        best = val
                hs[idx + 1][b] = best
                assert best <= K
        qs = [0] * (J + 1)
        zs = [0] * (J + 1)
        for b in range(J + 1):
            if t.vertex in targets:
                qs[b] = config[t.vertex] + max(a + hs[m][b - a] for a in range(b + 1))
            else:
                qs[b] = config[t.vertex] + hs[m][b]
            zs[b] = qs[b] // 2
            assert qs[b] <= K and zs[b] <= K // 2
            assert 2 * zs[b] <= qs[b] <= 2 * zs[b] + 1
            if t.vertex in targets:
                for a in range(b + 1):
                    assert config[t.vertex] + a + hs[m][b - a] <= qs[b]
            else:
                assert config[t.vertex] + hs[m][b] <= qs[b]
        q_rows[t.vertex] = qs
        z_rows[t.vertex] = zs
        h_rows[t.vertex] = hs
        return qs

    fill_resp(downstream)
    # Check big-M one-hot selector rows
    hr = f_harvest[feeder.vertex]
    assert 2 * b_star <= hr <= 2 * b_star + 1
    feasible = (q_rows[downstream.vertex][b_star] == 0)
    if feasible:
        for i in range(J + 1):
            delta = 1 if i == b_star else 0
            assert 2 * i <= hr + (M + 1) * (1 - delta)
            assert hr <= 2 * i + 1 + (M + 1) * (1 - delta)
            assert q_rows[downstream.vertex][i] <= K * (1 - delta)
        return True, {"budget": b_star, "harvest": hr, "root_q_at_budget": 0}
    return False, None


def verify_failure_families() -> dict:
    # Two selected architectures sharing a 5-vertex graph (0-1, 1-2, 0-3, 3-2, 2-4)
    # Arch A: feeder {0}, fan 0, target 1, downstream root 2 (via 1->2)
    # Arch B: feeder {2}, fan 2, target 3, downstream root 0 (with child 3, edge 3-0)
    edges = {(0, 1), (1, 2), (0, 3), (3, 2), (2, 4)}
    archA = (RootedTree(0), RootedTree(2, (RootedTree(1),)), {1})
    archB = (RootedTree(2), RootedTree(0, (RootedTree(3),)), {3})
    M = 4
    checked = 0
    both_lose_count = 0
    for c0, c1, c2, c3, c4 in itertools.product(range(3), repeat=5):
        if c0 + c1 + c2 + c3 + c4 > M:
            continue
        cfg = (c0, c1, c2, c3, c4)
        okA, _ = build_and_check_failure_cert(cfg, archA[0], archA[1], archA[2], M)
        okB, _ = build_and_check_failure_cert(cfg, archB[0], archB[1], archB[2], M)
        loseA = (fan_response(cfg, archA[2], archA[1], greedy_tree_stock(cfg, archA[0]) // 2) == 0)
        loseB = (fan_response(cfg, archB[2], archB[1], greedy_tree_stock(cfg, archB[0]) // 2) == 0)
        assert okA == loseA and okB == loseB
        if okA and okB:
            both_lose_count += 1
        checked += 1

    # Explicit scope separation: selected architecture loses while an UNRESTRICTED legal play wins.
    # 5-cycle 0-1-2-3-4-0, config C=(0, 0, 0, 2, 2), target 0.
    # Selected arch: feeder {3} (stock 2, budget 1), fan 3, targets [2], downstream 0<-1<-2.
    #   In selected arch: 3->2 gives C_2=1 (cannot move to 1), C_1=0, C_0=0 -> max root stock is 0.
    # Unrestricted legal play: 4->0 gives C_0=1 (using edge 4-0 outside the selected arch) -> WINS.
    sep_edges2 = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}
    sep_cfg2 = (0, 0, 0, 2, 2)
    sep_f2 = RootedTree(3)
    sep_d2 = RootedTree(0, (RootedTree(1, (RootedTree(2),)),))
    sep_t2 = {2}
    ok_sep, cert_sep = build_and_check_failure_cert(sep_cfg2, sep_f2, sep_d2, sep_t2, 4)
    assert ok_sep and cert_sep is not None
    assert exhaustive_selected_max(sep_cfg2, sep_f2, sep_d2, 3, sep_t2, sep_edges2) == 0
    unrestricted_final = simulate_moves(5, sep_edges2, sep_cfg2, [(4, 0)])
    assert unrestricted_final[0] == 1

    return {
        "shared_stock_configs_checked": checked,
        "joint_failure_configs": both_lose_count,
        "separation_verified": True,
    }


# ---------------------------------------------------------------------------
# 4. Flexible collector: packet cuts, integral max-flow, and physical decoding
# ---------------------------------------------------------------------------

def build_split_network(
    adj: Dict[int, Set[int]], S: Set[int], B: Set[int], tail: Set[int], source: int, t: int
) -> Tuple[List[tuple], Dict[Tuple[tuple, tuple], int], tuple, tuple]:
    src = ("SRC",)
    snk = ("SNK",)
    nodes = [src, snk]
    verts = sorted(set(adj.keys()) | S | B | tail)
    for h in verts:
        nodes.append(("IN", h))
        nodes.append(("OUT", h))
    for u in verts:
        nodes.append(("PORT", u))

    cap: Dict[Tuple[tuple, tuple], int] = {}

    def add_cap(a: tuple, b: tuple, c: int) -> None:
        if c > 0:
            cap[(a, b)] = c

    add_cap(src, ("IN", source), t)
    for h in verts:
        add_cap(("IN", h), ("OUT", h), t if h == source else 1)
    for h in verts:
        if h in S and h not in B and h not in tail:
            for y in adj.get(h, set()):
                if y in S and y not in B and y not in tail:
                    add_cap(("OUT", h), ("IN", y), t)
                if y in B:
                    add_cap(("OUT", h), ("PORT", y), t)
    for u in verts:
        if u in B:
            add_cap(("PORT", u), snk, t)
    return nodes, cap, src, snk


def edmonds_karp(nodes: List[tuple], cap: Dict[Tuple[tuple, tuple], int],
                 src: tuple, snk: tuple) -> Tuple[int, Dict[Tuple[tuple, tuple], int]]:
    flow: Dict[Tuple[tuple, tuple], int] = collections.defaultdict(int)
    adj: Dict[tuple, Set[tuple]] = collections.defaultdict(set)
    for (u, v), c in cap.items():
        if c > 0:
            adj[u].add(v)
            adj[v].add(u)

    total = 0
    while True:
        parent: Dict[tuple, Optional[tuple]] = {src: None}
        q = collections.deque([src])
        while q and snk not in parent:
            u = q.popleft()
            for v in adj[u]:
                if v not in parent and cap.get((u, v), 0) - flow[(u, v)] > 0:
                    parent[v] = u
                    q.append(v)
        if snk not in parent:
            break
        aug = 10**9
        v = snk
        while v != src:
            u = parent[v]
            assert u is not None
            aug = min(aug, cap.get((u, v), 0) - flow[(u, v)])
            v = u
        v = snk
        while v != src:
            u = parent[v]
            assert u is not None
            flow[(u, v)] += aug
            flow[(v, u)] -= aug
            v = u
        total += aug
    # Extract nonnegative edge flow
    pos_flow = {e: val for e, val in flow.items() if val > 0 and e in cap}
    return total, pos_flow


def check_all_packet_cuts_ge(
    adj: Dict[int, Set[int]], S: Set[int], B: Set[int], tail: Set[int],
    source: int, t: int, verts: List[int]
) -> Tuple[bool, Optional[int]]:
    """Brute-force check of all packet cuts (only used on small graphs |V| <= 5)."""
    # Only vertices with potential activity matter; enumerate all subsets of S\B\tail (in, out) and B (port)
    helpers = [h for h in verts if h in S and h not in B and h not in tail]
    ports = [u for u in verts if u in B]
    if source not in helpers:
        # Place both source copies on the input side (inputSide = False elsewhere) -> cut = 0
        return (t == 0), 0
    min_cut = 10**9
    for mask_in in range(1 << len(helpers)):
        in_set = {helpers[i] for i in range(len(helpers)) if (mask_in >> i) & 1}
        for mask_out in range(1 << len(helpers)):
            out_set = {helpers[i] for i in range(len(helpers)) if (mask_out >> i) & 1}
            for mask_port in range(1 << len(ports)):
                port_set = {ports[i] for i in range(len(ports)) if (mask_port >> i) & 1}
                c = 0
                if source not in in_set:
                    c += t
                for h in helpers:
                    if h in in_set and h not in out_set:
                        c += t if h == source else 1
                for h in helpers:
                    if h in out_set:
                        for y in adj.get(h, set()):
                            if y in helpers and y not in in_set:
                                c += t
                            if y in ports and y not in port_set:
                                c += t
                for u in ports:
                    if u in port_set:
                        c += t
                if c < min_cut:
                    min_cut = c
                if c < t:
                    return False, c
    return True, min_cut


def decode_physical_paths(
    pos_flow: Dict[Tuple[tuple, tuple], int],
    adj: Dict[int, Set[int]], S: Set[int], B: Set[int], tail: Set[int],
    source: int, t: int
) -> List[Tuple[int, List[int]]]:
    """Decompose positive flow into t simple physical paths (port, helpers)."""
    rem = dict(pos_flow)
    paths: List[Tuple[int, List[int]]] = []
    for _ in range(t):
        src = ("SRC",)
        snk = ("SNK",)
        # BFS for simple path in positive residual flow
        parent: Dict[tuple, Optional[tuple]] = {src: None}
        q = collections.deque([src])
        while q and snk not in parent:
            u = q.popleft()
            for (a, b), val in sorted(rem.items()):
                if a == u and val > 0 and b not in parent:
                    parent[b] = u
                    q.append(b)
        assert snk in parent, "Failed to extract augmenting simple path from flow"
        node_seq: List[tuple] = []
        cur: Optional[tuple] = snk
        while cur is not None:
            node_seq.append(cur)
            cur = parent[cur]
        node_seq.reverse()
        for a, b in zip(node_seq, node_seq[1:]):
            rem[(a, b)] -= 1
            assert rem[(a, b)] >= 0
            if rem[(a, b)] == 0:
                del rem[(a, b)]
        # Decode typed sequence: SRC -> IN s -> OUT s -> ... -> PORT p -> SNK
        assert node_seq[0] == src and node_seq[1] == ("IN", source) and node_seq[2] == ("OUT", source)
        assert node_seq[-1] == snk and node_seq[-2][0] == "PORT"
        port = node_seq[-2][1]
        assert port in B
        helpers: List[int] = []
        idx = 3
        prev = source
        while idx < len(node_seq) - 2:
            assert node_seq[idx][0] == "IN" and node_seq[idx + 1] == ("OUT", node_seq[idx][1])
            h = node_seq[idx][1]
            assert h in S and h not in B and h not in tail
            assert h in adj[prev]
            helpers.append(h)
            prev = h
            idx += 2
        assert port in adj[prev]
        assert len(helpers) == len(set(helpers))
        assert source not in helpers and port not in helpers
        paths.append((port, helpers))

    # Cross-route helper disjointness and port quotas
    used_helpers: Set[int] = set()
    port_counts: Dict[int, int] = collections.Counter()
    for port, helpers in paths:
        for h in helpers:
            assert h not in used_helpers, f"Helper {h} reused across routes!"
            used_helpers.add(h)
        port_counts[port] += 1
    for u, cnt in port_counts.items():
        assert u in B and cnt <= t
    return paths


def verify_collector_decode_suite() -> dict:
    # Small undirected graph on {0,1,2,3,4}:
    #   0 connected to 1, 2; 1 connected to 3; 2 connected to 3, 4; 3 connected to 4
    def make_undir(edges):
        g: Dict[int, Set[int]] = collections.defaultdict(set)
        for u, v in edges:
            g[u].add(v)
            g[v].add(u)
        return g

    g1 = make_undir([(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (3, 4)])
    verts = [0, 1, 2, 3, 4]
    cases = [
        # (S, B, tail, source, t, expected_feasible)
        ({0, 1, 2, 3, 4}, {4}, set(), 0, 2, True),   # 0-2-4 and 0-1-3-4 (helper-disjoint!)
        ({0, 1, 2, 3, 4}, {4}, set(), 0, 3, False),  # deg(0)=2, cut at {1,2} has capacity 2
        ({0, 1, 2, 3, 4}, {3, 4}, set(), 0, 2, True),
        ({0, 1, 2, 3, 4}, {4}, {3}, 0, 2, False),    # tail blocks 3, leaving only 0-2-4 (cap 1)
        ({0, 1, 2, 3, 4}, {4}, {3}, 0, 1, True),     # 0-2-4 succeeds for t=1
        ({0, 1, 2, 3, 4}, {4}, {0}, 0, 1, False),    # source in tail -> fails for t=1
        ({0, 1, 2, 3, 4}, {4}, {0}, 0, 0, True),     # t=0 vacuously passes cut bound even though source in tail!
    ]
    for S, B, tail, src, t, expected in cases:
        cut_ok, min_cut = check_all_packet_cuts_ge(g1, S, B, tail, src, t, verts)
        nodes, cap, nsrc, nsnk = build_split_network(g1, S, B, tail, src, t)
        fval, pflow = edmonds_karp(nodes, cap, nsrc, nsnk)
        flow_ok = (fval >= t)
        assert cut_ok == expected, f"Cut mismatch for {src=},{t=},{tail=}: got {cut_ok} (min_cut={min_cut})"
        assert flow_ok == expected, f"Flow mismatch for {src=},{t=},{tail=}: got {fval}"
        if flow_ok and t > 0:
            decoded = decode_physical_paths(pflow, g1, S, B, tail, src, t)
            assert len(decoded) == t
            assert src in S and src not in B and src not in tail

    # Additional test: shared port quota with repeated port (t=2 using two disjoint helpers into single port 4)
    g2 = make_undir([(0, 1), (0, 2), (1, 4), (2, 4)])
    nodes2, cap2, nsrc2, nsnk2 = build_split_network(g2, {0, 1, 2, 4}, {4}, set(), 0, 2)
    fval2, pflow2 = edmonds_karp(nodes2, cap2, nsrc2, nsnk2)
    assert fval2 == 2
    decoded2 = decode_physical_paths(pflow2, g2, {0, 1, 2, 4}, {4}, set(), 0, 2)
    assert {tuple(h) for _, h in decoded2} == {(1,), (2,)}
    assert all(p == 4 for p, _ in decoded2)

    return {"collector_cases_checked": len(cases) + 1}


def main() -> None:
    r1 = check_pins_and_hygiene()
    r2 = verify_selected_fan_suite()
    r3 = verify_failure_families()
    r4 = verify_collector_decode_suite()
    print(json.dumps({"status": "PASS", "pins": r1, "selected_fan": r2,
                      "failure_families": r3, "collector_decode": r4}, indent=2))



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
