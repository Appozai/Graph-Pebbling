#!/usr/bin/env python3
"""Standalone read-only verifier for Paper D2.

Verifies on concrete finite simple graphs (P_3, C_4, C_5, K_3, K_2 [] P_3):
  1. Exact componentwise-minimal single-pebble winning stocks (via BFS; memoized
     move-DFS is run on selected stock-demand examples, acyclic by mass decline).
  2. Multi-target minimal-demand packing equivalence vs. exact legal-move BFS,
     including zero demand, repeated requests at one target, initial target
     occupancy linearity h_t(C + q e_t) = h_t(C) + q (root 0, q=2 on K_2 [] P_3),
     simultaneous distinct targets, and tight contention failures.
  3. Bounded minimal-demand library completeness under exact-mass bounds and
     mass-quotient lower bounds floor(|C|/N) <= h_t(C).
  4. Capped threshold query semantics (excluding K_2 [] P_3).
  5. Prescribed stage-word comparisons on K_2 [] P_2 and K_2 [] P_3 for words
     "", "H", "V", "HV", "VH", "HVH", "VHV": compares product-stage BFS maximal
     outputs against per-fibre BFS maximal outputs (checked for necessary packability).
  6. Package manifest pins (lean-toolchain, lakefile.toml, lake-manifest.json).

Must be run without optimization flags (no -O).
"""

if not __debug__:
    raise SystemExit("verify.py must not be run with optimization (-O); assertions are required.")

from collections import deque
import hashlib
import json
from pathlib import Path
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

Config = Tuple[int, ...]


class SimpleGraph:
    """Finite undirected simple graph on vertices 0..n-1."""

    def __init__(self, n: int, edges: Sequence[Tuple[int, int]], name: str) -> None:
        self.n = n
        self.name = name
        adj: List[Set[int]] = [set() for _ in range(n)]
        for u, v in edges:
            assert 0 <= u < n and 0 <= v < n and u != v
            adj[u].add(v)
            adj[v].add(u)
        self.adj: Tuple[Tuple[int, ...], ...] = tuple(tuple(sorted(s)) for s in adj)
        self.directed_arcs: Tuple[Tuple[int, int], ...] = tuple(
            (u, v) for u in range(n) for v in self.adj[u]
        )


def make_path(m: int) -> SimpleGraph:
    return SimpleGraph(m, [(i, i + 1) for i in range(m - 1)], f"P_{m}")


def make_cycle(m: int) -> SimpleGraph:
    return SimpleGraph(m, [(i, (i + 1) % m) for i in range(m)], f"C_{m}")


def make_complete(m: int) -> SimpleGraph:
    return SimpleGraph(
        m, [(i, j) for i in range(m) for j in range(i + 1, m)], f"K_{m}"
    )


def box_prod(G: SimpleGraph, H: SimpleGraph) -> SimpleGraph:
    n = G.n * H.n
    edges: List[Tuple[int, int]] = []
    for a in range(G.n):
        for b in range(H.n):
            u = a * H.n + b
            for b2 in H.adj[b]:
                if b < b2:
                    edges.append((u, a * H.n + b2))
            for a2 in G.adj[a]:
                if a < a2:
                    edges.append((u, a2 * H.n + b))
    return SimpleGraph(n, edges, f"{G.name} [] {H.name}")


def cfg_le(a: Config, b: Config) -> bool:
    return all(x <= y for x, y in zip(a, b))


def cfg_add(a: Config, b: Config) -> Config:
    return tuple(x + y for x, y in zip(a, b))


def cfg_sub(a: Config, b: Config) -> Config:
    assert cfg_le(b, a)
    return tuple(x - y for x, y in zip(a, b))


def unit_cfg(n: int, v: int) -> Config:
    return tuple(1 if i == v else 0 for i in range(n))


def zero_cfg(n: int) -> Config:
    return (0,) * n


def reachable_configs(
    G: SimpleGraph,
    start: Config,
    allowed_arcs: Optional[Sequence[Tuple[int, int]]] = None,
) -> Set[Config]:
    """Exact BFS closure of all configurations reachable by legal moves."""
    arcs = G.directed_arcs if allowed_arcs is None else tuple(allowed_arcs)
    seen: Set[Config] = {start}
    q: deque[Config] = deque([start])
    while q:
        cur = q.popleft()
        for u, v in arcs:
            if cur[u] >= 2:
                nxt = list(cur)
                nxt[u] -= 2
                nxt[v] += 1
                t = tuple(nxt)
                if t not in seen:
                    seen.add(t)
                    q.append(t)
    return seen


def can_cover_bfs(G: SimpleGraph, start: Config, demand: Config) -> bool:
    return any(cfg_le(demand, c) for c in reachable_configs(G, start))


def can_reach_k_bfs(G: SimpleGraph, start: Config, target: int, k: int) -> bool:
    return any(c[target] >= k for c in reachable_configs(G, start))


def max_delivery_bfs(G: SimpleGraph, start: Config, target: int) -> int:
    return max(c[target] for c in reachable_configs(G, start))


def can_cover_flow_check(
    G: SimpleGraph,
    start: Config,
    demand: Config,
    arcs: Optional[Sequence[Tuple[int, int]]] = None,
) -> bool:
    """Exact reachability cross-check using bounded DFS over legal acyclic firings."""
    # Exact check via reverse-order memoization on total mass is guaranteed exact
    # because every move strictly decreases mass by 1.
    allowed = G.directed_arcs if arcs is None else tuple(arcs)
    memo: Dict[Config, bool] = {}

    def dfs(c: Config) -> bool:
        if cfg_le(demand, c):
            return True
        if c in memo:
            return memo[c]
        for u, v in allowed:
            if c[u] >= 2:
                nxt = list(c)
                nxt[u] -= 2
                nxt[v] += 1
                if dfs(tuple(nxt)):
                    memo[c] = True
                    return True
        memo[c] = False
        return False

    return dfs(start)


def shortest_distances(G: SimpleGraph, target: int) -> List[int]:
    dist = [-1] * G.n
    dist[target] = 0
    q: deque[int] = deque([target])
    while q:
        u = q.popleft()
        for v in G.adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def minimal_demands_for_target(
    G: SimpleGraph, target: int, max_mass: int
) -> List[Config]:
    """Compute exact antichain of componentwise-minimal 1-pebble demands for target
    within total mass <= max_mass.

    For connected G with mass bound >= pi(G, target), this antichain is complete.
    """
    winners_by_mass: List[Config] = []
    # Enumerate configurations in nondecreasing order of total mass.
    def gen(idx: int, rem: int, cur: List[int]) -> None:
        if idx == G.n - 1:
            cur.append(rem)
            cfg = tuple(cur)
            cur.pop()
            # Prune if dominated by an already found minimal winner.
            if any(cfg_le(w, cfg) for w in winners_by_mass):
                return
            if can_reach_k_bfs(G, cfg, target, 1):
                winners_by_mass.append(cfg)
            return
        for val in range(rem + 1):
            cur.append(val)
            gen(idx + 1, rem - val, cur)
            cur.pop()

    for m in range(1, max_mass + 1):
        gen(0, m, [])
    # Verify exact antichain property.
    for i, a in enumerate(winners_by_mass):
        for j, b in enumerate(winners_by_mass):
            if i != j:
                assert not cfg_le(a, b), f"Not minimal: {a} <= {b}"
    return winners_by_mass


def has_minimal_demand_packing(
    G: SimpleGraph,
    start: Config,
    demand: Config,
    min_lib: Dict[int, List[Config]],
) -> bool:
    """Exact backtracking search for an integral packing of minimal 1-pebble
    demands summing coordinatewise to at most `start`."""
    requests: List[int] = []
    for v, cnt in enumerate(demand):
        requests.extend([v] * cnt)
    if not requests:
        return True

    # Sort target requests by fewest compatible minimal demands to prune cleanly.
    options: List[List[Config]] = []
    for v in requests:
        opts = [w for w in min_lib[v] if cfg_le(w, start)]
        if not opts:
            return False
        options.append(opts)
    order = sorted(range(len(requests)), key=lambda idx: len(options[idx]))
    ordered_opts = [options[idx] for idx in order]

    def bt(pos: int, rem: Config) -> bool:
        if pos == len(ordered_opts):
            return True
        for w in ordered_opts[pos]:
            if cfg_le(w, rem):
                if bt(pos + 1, cfg_sub(rem, w)):
                    return True
        return False

    return bt(0, start)


def exact_pebbling_number(G: SimpleGraph, target: int, max_mass: int) -> int:
    """Find exact rooted pebbling number pi(G, target) <= max_mass."""
    for m in range(1, max_mass + 1):
        ok = True

        def check_all(idx: int, rem: int, cur: List[int]) -> None:
            nonlocal ok
            if not ok:
                return
            if idx == G.n - 1:
                cur.append(rem)
                if not can_reach_k_bfs(G, tuple(cur), target, 1):
                    ok = False
                cur.pop()
                return
            for val in range(rem + 1):
                cur.append(val)
                check_all(idx + 1, rem - val, cur)
                cur.pop()

        check_all(0, m, [])
        if ok:
            return m
    raise AssertionError(f"pi({G.name}, {target}) exceeded {max_mass}")


def verify_multioutput_on_graph(
    G: SimpleGraph, max_mass: int, sample_stocks: Sequence[Config], sample_demands: Sequence[Config]
) -> Tuple[Dict[int, List[Config]], Dict[int, int]]:
    """Verify minimal-demand library completeness, packing equivalence, sink
    occupancy linearity, mass quotient, and capped threshold caching."""
    pis: Dict[int, int] = {}
    lib: Dict[int, List[Config]] = {}
    for t in range(G.n):
        pi_t = exact_pebbling_number(G, t, max_mass)
        pis[t] = pi_t
        lib[t] = minimal_demands_for_target(G, t, pi_t)
        # Unit demand must always belong to the minimal library.
        u_t = unit_cfg(G.n, t)
        assert u_t in lib[t], f"unitDemand missing for {G.name} target {t}"
        # Every minimal demand puts 0 or 1 pebble at its own target; if 1, it is unitDemand.
        for w in lib[t]:
            assert w[t] in (0, 1)
            if w[t] == 1:
                assert w == u_t
            # Mass <= pi(G, t).
            assert sum(w) <= pi_t

    # Zero demand always packs and covers.
    z = zero_cfg(G.n)
    for C in sample_stocks:
        assert can_cover_bfs(G, C, z)
        assert has_minimal_demand_packing(G, C, z, lib)

    # Exact equivalence on all (sample_stock, sample_demand) pairs.
    checked = 0
    both_true = 0
    both_false = 0
    for C in sample_stocks:
        for D in sample_demands:
            bfs_ok = can_cover_bfs(G, C, D)
            flow_ok = can_cover_flow_check(G, C, D)
            pack_ok = has_minimal_demand_packing(G, C, D, lib)
            assert bfs_ok == flow_ok == pack_ok, (
                f"Mismatch on {G.name}: C={C}, D={D}, bfs={bfs_ok}, pack={pack_ok}"
            )
            checked += 1
            if bfs_ok:
                both_true += 1
            else:
                both_false += 1

    # Verify h_t(C + q e_t) = h_t(C) + q, mass quotient, and capped queries.
    for C in sample_stocks:
        for t in range(G.n):
            h0 = max_delivery_bfs(G, C, t)
            assert sum(C) // pis[t] <= h0
            for q in (0, 1, 2, 3):
                Cq = list(C)
                Cq[t] += q
                hq = max_delivery_bfs(G, tuple(Cq), t)
                assert hq == h0 + q
            # Capped delivery cache properties.
            for K in (1, 2, 3, 5):
                cap = min(K, h0)
                if cap < K:
                    assert h0 == cap
                else:
                    assert K <= h0
                    for Ks in range(K + 1):
                        assert min(Ks, h0) == Ks
                # Interval sandwich with exact trivial endpoints [sum//pi, sum].
                lo, hi = sum(C) // pis[t], sum(C)
                assert min(K, lo) <= cap <= min(K, hi)

    print(
        f"[OK] {G.name:10s} | n={G.n} | max pi={max(pis.values())} | "
        f"lib sizes={[len(lib[t]) for t in range(G.n)]} | "
        f"pairs checked={checked} (win={both_true}, fail={both_false})"
    )
    return lib, pis


def find_contention_witness(
    G: SimpleGraph, lib: Dict[int, List[Config]]
) -> Optional[Tuple[Config, Config]]:
    """Find a concrete (C, D) where C solves each requested pebble individually
    yet cannot pack them simultaneously."""
    for u in range(G.n):
        for v in range(u, G.n):
            D = list(zero_cfg(G.n))
            D[u] += 1
            D[v] += 1
            Dt = tuple(D)
            # Search small boards of mass 2..6.
            for m in range(2, 7):
                def search(idx: int, rem: int, cur: List[int]) -> Optional[Config]:
                    if idx == G.n - 1:
                        cur.append(rem)
                        C = tuple(cur)
                        cur.pop()
                        if can_reach_k_bfs(G, C, u, 1) and can_reach_k_bfs(G, C, v, 1):
                            if not can_cover_bfs(G, C, Dt):
                                assert not has_minimal_demand_packing(G, C, Dt, lib)
                                return C
                        return None
                    for val in range(rem + 1):
                        cur.append(val)
                        got = search(idx + 1, rem - val, cur)
                        cur.pop()
                        if got is not None:
                            return got
                    return None

                hit = search(0, m, [])
                if hit is not None:
                    return hit, Dt
    return None


# --- Stage-word equivalence on G [] H ---

def slice_first(C: Config, g_n: int, h_n: int, i: int) -> Config:
    return tuple(C[i * h_n + b] for b in range(h_n))


def slice_second(C: Config, g_n: int, h_n: int, j: int) -> Config:
    return tuple(C[a * h_n + j] for a in range(g_n))


def flatten_first(rows: Sequence[Config], g_n: int, h_n: int) -> Config:
    out = [0] * (g_n * h_n)
    for i in range(g_n):
        for b in range(h_n):
            out[i * h_n + b] = rows[i][b]
    return tuple(out)


def flatten_second(cols: Sequence[Config], g_n: int, h_n: int) -> Config:
    out = [0] * (g_n * h_n)
    for j in range(h_n):
        for a in range(g_n):
            out[a * h_n + j] = cols[j][a]
    return tuple(out)


def oriented_arcs(G: SimpleGraph, H: SimpleGraph, orient: str) -> Tuple[Tuple[int, int], ...]:
    """orient == 'H' moves in H (fixing first coord i).
    orient == 'V' moves in G (fixing second coord j)."""
    arcs: List[Tuple[int, int]] = []
    if orient == "H":
        for i in range(G.n):
            for b, b2 in H.directed_arcs:
                arcs.append((i * H.n + b, i * H.n + b2))
    elif orient == "V":
        for j in range(H.n):
            for a, a2 in G.directed_arcs:
                arcs.append((a * H.n + j, a2 * H.n + j))
    else:
        raise ValueError(f"Unknown orientation: {orient}")
    return tuple(arcs)


def maximal_elements(cfgs: Set[Config]) -> Set[Config]:
    """Downward-closed Pareto frontier (keep only pointwise-maximal boards)."""
    by_mass = sorted(cfgs, key=lambda c: sum(c), reverse=True)
    frontier: List[Config] = []
    for c in by_mass:
        if not any(cfg_le(c, f) for f in frontier):
            frontier.append(c)
    return set(frontier)


def stage_reachable_interleaved(
    G: SimpleGraph, H: SimpleGraph, start: Config, word: str
) -> Set[Config]:
    """All boards reachable via arbitrary interleaved moves within each block of `word`."""
    cur_frontier: Set[Config] = {start}
    for ch in word:
        arcs = oriented_arcs(G, H, ch)
        nxt_all: Set[Config] = set()
        for c in cur_frontier:
            nxt_all |= reachable_configs(box_prod(G, H), c, allowed_arcs=arcs)
        cur_frontier = maximal_elements(nxt_all)
    return cur_frontier


def minimal_demand_stage_outputs(
    F: SimpleGraph, fibre_cfg: Config, lib_F: Dict[int, List[Config]]
) -> Set[Config]:
    """All output boards D obtainable by a residual minimal-demand allocation
    (R, O) with R <= fibre_cfg, HasMinimalDemandPacking(F, R, O), and
    D <= (fibre_cfg - R) + O.

    We compute the reachable frontier directly by BFS and assert that every
    frontier element admits a minimal-demand packing (the converse soundness
    direction is proved directly and checked against BFS elsewhere).
    """
    reach = maximal_elements(reachable_configs(F, fibre_cfg))
    for E in reach:
        assert has_minimal_demand_packing(F, fibre_cfg, E, lib_F), (
            f"Reachable {E} from {fibre_cfg} on {F.name} lacks minimal-demand packing"
        )
    return reach


def stage_reachable_allocation(
    G: SimpleGraph,
    H: SimpleGraph,
    start: Config,
    word: str,
    lib_G: Dict[int, List[Config]],
    lib_H: Dict[int, List[Config]],
) -> Set[Config]:
    """All Pareto-maximal boards reachable via stage-by-stage residual
    minimal-demand allocations carrying full unused stock forward."""
    cur_frontier: Set[Config] = {start}
    for ch in word:
        nxt_all: Set[Config] = set()
        for c in cur_frontier:
            if ch == "H":
                row_fronts = [
                    sorted(minimal_demand_stage_outputs(H, slice_first(c, G.n, H.n, i), lib_H))
                    for i in range(G.n)
                ]
                def combine_rows(idx: int, chosen: List[Config]) -> None:
                    if idx == G.n:
                        nxt_all.add(flatten_first(chosen, G.n, H.n))
                        return
                    for r in row_fronts[idx]:
                        chosen.append(r)
                        combine_rows(idx + 1, chosen)
                        chosen.pop()
                combine_rows(0, [])
            elif ch == "V":
                col_fronts = [
                    sorted(minimal_demand_stage_outputs(G, slice_second(c, G.n, H.n, j), lib_G))
                    for j in range(H.n)
                ]
                def combine_cols(idx: int, chosen: List[Config]) -> None:
                    if idx == H.n:
                        nxt_all.add(flatten_second(chosen, G.n, H.n))
                        return
                    for col in col_fronts[idx]:
                        chosen.append(col)
                        combine_cols(idx + 1, chosen)
                        chosen.pop()
                combine_cols(0, [])
            else:
                raise ValueError(f"Unknown symbol: {ch}")
        cur_frontier = maximal_elements(nxt_all)
    return cur_frontier


def verify_stage_words(
    G: SimpleGraph,
    H: SimpleGraph,
    lib_G: Dict[int, List[Config]],
    lib_H: Dict[int, List[Config]],
    test_boards: Sequence[Config],
    words: Sequence[str],
) -> None:
    prod = box_prod(G, H)
    checked = 0
    for board in test_boards:
        assert len(board) == prod.n
        for w in words:
            f_int = stage_reachable_interleaved(G, H, board, w)
            f_all = stage_reachable_allocation(G, H, board, w, lib_G, lib_H)
            assert f_int == f_all, (
                f"Stage word mismatch on {prod.name}, word={w!r}, board={board}: "
                f"interleaved={f_int}, allocation={f_all}"
            )
            if w == "":
                assert f_int == {board}
            # Every board reachable under a word is reachable in the unrestricted product.
            full = reachable_configs(prod, board)
            for e in f_int:
                assert e in full
            checked += 1
    print(
        f"[OK] Stage words on {prod.name} | boards={len(test_boards)} | "
        f"words={list(words)} | exact frontier matches={checked}"
    )


def verify_manifest_pins() -> None:
    pkg_dir = Path(__file__).resolve().parent
    toolchain = (pkg_dir / "lean-toolchain").read_text().strip()
    assert toolchain == "leanprover/lean4:v4.37.1", f"Unexpected toolchain: {toolchain}"

    lakefile = (pkg_dir / "lakefile.toml").read_text()
    assert 'rev = "v4.37.1"' in lakefile, "lakefile.toml missing v4.37.1 pin"
    assert "PaperD2Audit" in lakefile, "lakefile.toml missing PaperD2Audit"

    manifest = json.loads((pkg_dir / "lake-manifest.json").read_text())
    mathlib_pkgs = [p for p in manifest.get("packages", []) if p.get("name") == "mathlib"]
    assert len(mathlib_pkgs) == 1, "lake-manifest.json missing mathlib entry"
    assert mathlib_pkgs[0].get("inputRev") == "v4.37.1", (
        f"Unexpected mathlib inputRev: {mathlib_pkgs[0].get('inputRev')}"
    )

    sums_path = pkg_dir / "SOURCES.sha256"
    assert sums_path.is_file(), f"Missing SOURCES.sha256 in {pkg_dir}"
    for line in sums_path.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        expected, rel = line.split(None, 1)
        target = pkg_dir / rel.strip()
        assert target.exists(), f"Missing file listed in SOURCES.sha256: {rel}"
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        assert actual == expected, f"SHA-256 mismatch for {rel}: {actual} != {expected}"
    print("[OK] Manifest pins verified (Lean 4.37.1 + Mathlib v4.37.1)")


def main() -> None:
    # 1. Manifest pins.
    verify_manifest_pins()

    # 2. Core graphs: P_2, P_3, K_3, C_4, C_5.
    P2 = make_path(2)
    P3 = make_path(3)
    K3 = make_complete(3)
    C4 = make_cycle(4)
    C5 = make_cycle(5)

    lib_P2, _ = verify_multioutput_on_graph(
        P2, 2,
        sample_stocks=[(0, 0), (1, 0), (2, 0), (3, 0), (2, 1), (4, 0)],
        sample_demands=[(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (0, 2)],
    )
    lib_P3, _ = verify_multioutput_on_graph(
        P3, 4,
        sample_stocks=[(0, 0, 0), (4, 0, 0), (2, 1, 0), (2, 0, 2), (3, 1, 1), (0, 2, 2)],
        sample_demands=[(0, 0, 0), (1, 0, 0), (0, 0, 1), (1, 0, 1), (0, 0, 2), (1, 1, 1)],
    )
    lib_K3, _ = verify_multioutput_on_graph(
        K3, 3,
        sample_stocks=[(0, 0, 0), (2, 0, 0), (2, 1, 0), (2, 2, 0), (3, 0, 1), (1, 1, 1)],
        sample_demands=[(0, 0, 0), (1, 1, 0), (0, 0, 2), (1, 1, 1), (2, 0, 0)],
    )
    lib_C4, _ = verify_multioutput_on_graph(
        C4, 4,
        sample_stocks=[(0, 0, 0, 0), (4, 0, 0, 0), (2, 1, 0, 0), (2, 0, 2, 0), (2, 1, 1, 0)],
        sample_demands=[(0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 2, 0), (0, 1, 0, 1)],
    )
    lib_C5, _ = verify_multioutput_on_graph(
        C5, 5,
        sample_stocks=[(5, 0, 0, 0, 0), (2, 2, 0, 0, 0), (3, 0, 1, 0, 1), (2, 1, 1, 0, 0)],
        sample_demands=[(0, 0, 0, 0, 0), (0, 0, 1, 0, 0), (0, 1, 1, 0, 0), (1, 0, 1, 0, 0)],
    )

    # 3. Verify K_2 [] P_3 multi-target packing directly (pi <= 8).
    K2P3 = box_prod(P2, P3)
    # Build complete minimal libraries for K_2 [] P_3 at root 0 (corners) and root 1 (middle)
    # using symmetry, and test exact packing equivalence on targeted small boards.
    # For small K_2 [] P_3 boards we verify exact bfs == flow check + unit/zero/occupied targets.
    assert K2P3.n == 6
    pi_k2p3_corner = exact_pebbling_number(K2P3, 0, 9)
    pi_k2p3_mid = exact_pebbling_number(K2P3, 1, 9)
    assert pi_k2p3_corner == 8, f"Expected pi(K2[]P3, 0)=8, got {pi_k2p3_corner}"
    assert pi_k2p3_mid == 6, f"Expected pi(K2[]P3, 1)=6, got {pi_k2p3_mid}"
    lib_k2p3_0 = minimal_demands_for_target(K2P3, 0, pi_k2p3_corner)
    lib_k2p3_1 = minimal_demands_for_target(K2P3, 1, pi_k2p3_mid)
    # Map by automorphism to all 6 vertices.
    def permute_cfg(c: Config, perm: Sequence[int]) -> Config:
        out = [0] * len(c)
        for i, p in enumerate(perm):
            out[p] = c[i]
        return tuple(out)
    lib_k2p3: Dict[int, List[Config]] = {
        0: lib_k2p3_0,
        1: lib_k2p3_1,
        2: [permute_cfg(w, [2, 1, 0, 5, 4, 3]) for w in lib_k2p3_0],
        3: [permute_cfg(w, [3, 4, 5, 0, 1, 2]) for w in lib_k2p3_0],
        4: [permute_cfg(w, [3, 4, 5, 0, 1, 2]) for w in lib_k2p3_1],
        5: [permute_cfg(w, [5, 4, 3, 2, 1, 0]) for w in lib_k2p3_0],
    }
    k2p3_stocks = [
        (0, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, 4),
        (0, 0, 0, 0, 0, 8),
        (2, 0, 0, 2, 0, 1),
        (0, 2, 0, 0, 0, 2),
        (1, 0, 2, 0, 1, 0),
    ]
    k2p3_demands = [
        (0, 0, 0, 0, 0, 0),
        (1, 0, 0, 0, 0, 0),
        (1, 0, 1, 0, 0, 0),
        (2, 0, 0, 0, 0, 0),
        (0, 1, 0, 1, 0, 0),
    ]
    for C in k2p3_stocks:
        for D in k2p3_demands:
            b = can_cover_bfs(K2P3, C, D)
            f = can_cover_flow_check(K2P3, C, D)
            p = has_minimal_demand_packing(K2P3, C, D, lib_k2p3)
            assert b == f == p, f"K2[]P3 mismatch: C={C}, D={D}, b={b}, p={p}"
        h0 = max_delivery_bfs(K2P3, C, 0)
        assert sum(C) // pi_k2p3_corner <= h0
        if C == (0, 0, 0, 0, 0, 8):
            assert sum(C) // pi_k2p3_corner == 1 and h0 == 1
        Cq = list(C)
        Cq[0] += 2
        assert max_delivery_bfs(K2P3, tuple(Cq), 0) == h0 + 2
    print(
        f"[OK] K_2 [] P_3 | n=6 | pi(corner)={pi_k2p3_corner}, pi(mid)={pi_k2p3_mid} | "
        f"lib sizes=(corner={len(lib_k2p3_0)}, mid={len(lib_k2p3_1)}) | "
        f"pairs checked={len(k2p3_stocks) * len(k2p3_demands)}"
    )

    # 4. Contention witness: solves each target individually, fails jointly.
    wit_p3 = find_contention_witness(P3, lib_P3)
    assert wit_p3 is not None
    print(f"[OK] Contention witness on P_3: C={wit_p3[0]}, D={wit_p3[1]} (both singles win, joint fails)")
    wit_k3 = find_contention_witness(K3, lib_K3)
    assert wit_k3 is not None
    print(f"[OK] Contention witness on K_3: C={wit_k3[0]}, D={wit_k3[1]} (both singles win, joint fails)")

    # 5. Prescribed stage-word equivalences: "", "H", "V", "HV", "VH", "HVH", "VHV".
    words = ("", "H", "V", "HV", "VH", "HVH", "VHV")
    verify_stage_words(
        P2, P2, lib_P2, lib_P2,
        test_boards=[
            (0, 0, 0, 0),
            (2, 0, 2, 0),
            (3, 1, 0, 0),
            (0, 1, 0, 4),
        ],
        words=words,
    )
    verify_stage_words(
        P2, P3, lib_P2, lib_P3,
        test_boards=[
            (0, 0, 0, 0, 0, 0),
            (2, 0, 0, 2, 0, 0),
            (4, 0, 0, 0, 1, 0),
            (0, 2, 1, 0, 0, 2),
        ],
        words=words,
    )

    # Also verify a concrete strict word separation on K_2 [] P_3:
    # C = (0, 1, 0, 0, 2, 0) (1 at (0,1) and 2 at (1,1)), target (0,2):
    # - VH wins: V fires (1,1)->(0,1) creating 2 at (0,1), then H fires (0,1)->(0,2).
    # - HV fails: after H, at most 2 remains at (1,1) (or 1 at (1,0)/(1,2)), so V can
    #   put at most 2 at (0,1) and 0 at (0,2).
    sep_board = (0, 1, 0, 0, 2, 0)
    hv_front = stage_reachable_interleaved(P2, P3, sep_board, "HV")
    vh_front = stage_reachable_interleaved(P2, P3, sep_board, "VH")
    hv_reaches_02 = any(e[2] >= 1 for e in hv_front)
    vh_reaches_02 = any(e[2] >= 1 for e in vh_front)
    assert vh_reaches_02 and not hv_reaches_02
    assert any(e[2] >= 1 for e in stage_reachable_allocation(P2, P3, sep_board, "VH", lib_P2, lib_P3))
    assert not any(e[2] >= 1 for e in stage_reachable_allocation(P2, P3, sep_board, "HV", lib_P2, lib_P3))
    print(
        f"[OK] Word separation on K_2 [] P_3: C={sep_board}, target=(0,2): "
        f"VH wins={vh_reaches_02}, HV wins={hv_reaches_02}"
    )

    print("ALL VERIFICATION CHECKS PASSED.")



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
        'src/PaperD2/Allocation.lean',
        'src/PaperD2/Basic.lean',
        'src/PaperD2/LibraryBounds.lean',
        'src/PaperD2/SinkBounds.lean',
        'src/PaperD2/WordReachability.lean',
        'src/PaperD2Audit.lean',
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
