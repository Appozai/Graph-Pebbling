#!/usr/bin/env python3
"""Independent exact verifier for Paper D3:
Compressing Pebbling Demand Curves on Series-Parallel Networks.

Checks (single-threaded, stdlib-only, Python 3.9+ compatible):
  (a) SOURCES.sha256 pins (required; fails closed on missing or mismatch).
  (b) Exhaustive 1-3 edge directed SP networks with arc costs in {2, 3} and
      internal stocks in {0..4}, plus 4-edge networks on structured stock slices
      ({0,1,3} for 1-2 interiors; {0,2,4}x{0,1,3}x{0,1,4} for 3 interiors),
      comparing compressed evaluation vs direct integer-split DP for q = 0..16,
      checking convexity, E <= s, z <= stock, tail = minPathCost, and
      F(q) <= q * minPathCost.
  (c) Literal directed legal-play BFS vs F_N(q) on 1-3 edge networks (q in 0..3,
      cost <= 10), including ties between parallel branches and pre-stocked joins
      paying all of B's initial requests; plus a separate closed-form compressed
      evaluation check (no BFS) at huge stock 10^100 + 1 verifying exact free run
      floor((10^100 + 3)/4) and E <= s independently of magnitude.
  (d) Equality family E = s = k (k = 1..12) and the 3-edge path with marginals
      6, 8, 8, ... (non-power-of-two intermediate marginal).
  (e) Stock-interval bounds F_U <= F_C <= F_L and mass-capped prefix truncation
      with absent suffix (None for F(q) > M).
  (f) Embedded-network ambient-graph separation witness on K_3.
"""

if not __debug__:
    raise SystemExit("verify.py must not be executed with Python optimization (-O).")

import collections
import hashlib
import os
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

PKG_DIR = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Data representation for directed two-terminal series-parallel networks
# ---------------------------------------------------------------------------

class SPNet:
    def __init__(self, kind, source, sink, cost=0, left=None, right=None, arc_id=None):
        self.kind = kind      # 'edge' | 'parallel' | 'series'
        self.source = source
        self.sink = sink
        self.cost = cost
        self.left = left
        self.right = right
        self.arc_id = arc_id

    def arcs(self) -> List[Tuple[int, int, int, int]]:
        if self.kind == "edge":
            return [(self.arc_id, self.source, self.sink, self.cost)]
        return self.left.arcs() + self.right.arcs()

    def interiors(self) -> set:
        if self.kind == "edge":
            return set()
        if self.kind == "parallel":
            return self.left.interiors() | self.right.interiors()
        return self.left.interiors() | {self.left.sink} | self.right.interiors()

    def series_count(self) -> int:
        if self.kind == "edge":
            return 0
        if self.kind == "parallel":
            return self.left.series_count() + self.right.series_count()
        return self.left.series_count() + self.right.series_count() + 1

    def node_count(self) -> int:
        if self.kind == "edge":
            return 1
        return self.left.node_count() + self.right.node_count() + 1

    def min_path_cost(self) -> int:
        if self.kind == "edge":
            return self.cost
        if self.kind == "parallel":
            return min(self.left.min_path_cost(), self.right.min_path_cost())
        return self.left.min_path_cost() * self.right.min_path_cost()

    def arc_product(self) -> int:
        if self.kind == "edge":
            return self.cost
        return self.left.arc_product() * self.right.arc_product()

    def total_internal_stock(self, C: Dict[int, int]) -> int:
        return sum(C.get(v, 0) for v in self.interiors())

    def validate(self) -> None:
        assert self.source != self.sink
        if self.kind == "edge":
            assert self.cost >= 2 and self.arc_id is not None
            return
        self.left.validate()
        self.right.validate()
        l_arcs = set(a[0] for a in self.left.arcs())
        r_arcs = set(a[0] for a in self.right.arcs())
        assert l_arcs.isdisjoint(r_arcs), "physical arc reused"
        assert self.left.interiors().isdisjoint(self.right.interiors()), "interior reused"
        if self.kind == "parallel":
            assert self.left.source == self.right.source
            assert self.left.sink == self.right.sink
        else:
            assert self.kind == "series"
            assert self.left.sink == self.right.source
            assert self.left.source != self.right.sink
            assert self.left.source not in self.right.interiors()
            assert self.right.sink not in self.left.interiors()


# ---------------------------------------------------------------------------
# Direct integer-split DP oracle (independent of compression)
# ---------------------------------------------------------------------------

def demand_dp(net: SPNet, C: Dict[int, int], q_max: int) -> List[int]:
    if net.kind == "edge":
        return [net.cost * q for q in range(q_max + 1)]
    if net.kind == "parallel":
        fa = demand_dp(net.left, C, q_max)
        fb = demand_dp(net.right, C, q_max)
        return [min(fa[i] + fb[q - i] for i in range(q + 1)) for q in range(q_max + 1)]
    fb = demand_dp(net.right, C, q_max)
    join_stock = C.get(net.left.sink, 0)
    reqs = [max(b - join_stock, 0) for b in fb]
    fa = demand_dp(net.left, C, max(reqs))
    return [fa[r] for r in reqs]


# ---------------------------------------------------------------------------
# Compressed representation (z, mid, tail) with linear-time cursor operations
# ---------------------------------------------------------------------------

class CompressedCurve:
    def __init__(self, zeros: int, mid: List[int], tail: int):
        self.zeros = zeros
        self.mid = mid
        self.tail = tail

    def check_well_formed(self) -> None:
        assert self.zeros >= 0
        assert self.tail >= 2
        for i in range(len(self.mid)):
            assert 0 < self.mid[i] < self.tail
            if i + 1 < len(self.mid):
                assert self.mid[i] <= self.mid[i + 1]

    def eval_fast(self, q: int) -> int:
        assert q >= 0
        if q <= self.zeros:
            return 0
        r = q - self.zeros
        if r <= len(self.mid):
            return sum(self.mid[:r])
        return sum(self.mid) + (r - len(self.mid)) * self.tail

    def count_le(self, target: int) -> int:
        acc = 0
        cnt = self.zeros
        for b in self.mid:
            if acc + b <= target:
                acc += b
                cnt += 1
            else:
                return cnt
        return cnt + (target - acc) // self.tail

    def trunc_profile(self, mass_cap: int) -> List[int]:
        q_max = self.count_le(mass_cap)
        out = []
        running = 0
        for q in range(q_max + 1):
            if q == 0:
                out.append(0)
            else:
                idx = q - 1
                if idx < self.zeros:
                    d = 0
                elif idx - self.zeros < len(self.mid):
                    d = self.mid[idx - self.zeros]
                else:
                    d = self.tail
                running += d
                out.append(running)
        return out


def merge_curves(cA: CompressedCurve, cB: CompressedCurve) -> CompressedCurve:
    t = min(cA.tail, cB.tail)
    mid = []
    i = 0
    j = 0
    na = len(cA.mid)
    nb = len(cB.mid)
    while i < na or j < nb:
        if i < na and (j == nb or cA.mid[i] <= cB.mid[j]):
            val = cA.mid[i]
            i += 1
        else:
            val = cB.mid[j]
            j += 1
        if val < t:
            mid.append(val)
        else:
            break
    out = CompressedCurve(cA.zeros + cB.zeros, mid, t)
    out.check_well_formed()
    return out


def series_curves(cA: CompressedCurve, cB: CompressedCurve, join_stock: int) -> CompressedCurve:
    threshold = join_stock + cA.zeros
    z = cB.count_le(threshold)
    b_start = cB.eval_fast(z)
    a_zeros = threshold - b_start
    a_idx = 0
    a_len = len(cA.mid)
    target_tail = cA.tail * cB.tail
    mid = []

    def take_sum_a(n: int) -> int:
        nonlocal a_zeros, a_idx
        if n <= a_zeros:
            a_zeros -= n
            return 0
        rem = n - a_zeros
        a_zeros = 0
        s = 0
        while rem > 0 and a_idx < a_len:
            s += cA.mid[a_idx]
            a_idx += 1
            rem -= 1
        if rem > 0:
            s += rem * cA.tail
        return s

    b_start_idx = max(0, z - cB.zeros)
    for b in cB.mid[b_start_idx:]:
        delta = take_sum_a(b)
        if delta < target_tail:
            mid.append(delta)
        else:
            out = CompressedCurve(z, mid, target_tail)
            out.check_well_formed()
            return out

    while True:
        delta = take_sum_a(cB.tail)
        if delta < target_tail:
            mid.append(delta)
        else:
            break

    out = CompressedCurve(z, mid, target_tail)
    out.check_well_formed()
    return out


def compress_net(net: SPNet, C: Dict[int, int]) -> CompressedCurve:
    if net.kind == "edge":
        return CompressedCurve(0, [], net.cost)
    if net.kind == "parallel":
        return merge_curves(compress_net(net.left, C), compress_net(net.right, C))
    return series_curves(
        compress_net(net.left, C),
        compress_net(net.right, C),
        C.get(net.left.sink, 0),
    )


def cap_eval_dp(net: SPNet, C: Dict[int, int], mass_cap: int, q: int) -> Optional[int]:
    val = demand_dp(net, C, q)[q]
    return val if val <= mass_cap else None


# ---------------------------------------------------------------------------
# Literal directed legal-play BFS (arbitrary interleavings on realized arcs)
# ---------------------------------------------------------------------------

def literal_delivers_bfs(net: SPNet, C: Dict[int, int], p: int, q: int) -> bool:
    if q == 0:
        return True
    interiors = sorted(net.interiors())
    verts = [net.source, net.sink] + interiors
    v_idx = {v: i for i, v in enumerate(verts)}
    arc_list = [(v_idx[s], v_idx[t], cost) for (_, s, t, cost) in net.arcs()]

    start = [0] * len(verts)
    start[0] = p
    for i, v in enumerate(interiors):
        start[i + 2] = C.get(v, 0)
    start_t = tuple(start)
    if start_t[1] >= q:
        return True

    visited = {start_t}
    queue = collections.deque([start_t])
    while queue:
        state = queue.popleft()
        for su, tv, cost in arc_list:
            if state[su] >= cost:
                nxt = list(state)
                nxt[su] -= cost
                nxt[tv] += 1
                if nxt[1] >= q:
                    return True
                nxt_t = tuple(nxt)
                if nxt_t not in visited:
                    visited.add(nxt_t)
                    queue.append(nxt_t)
    return False


def ordinary_delivers_bfs(n: int, edges: List[Tuple[int, int]], C: Tuple[int, ...], target: int, req: int) -> bool:
    if C[target] >= req:
        return True
    dir_edges = []
    for u, v in edges:
        dir_edges.append((u, v))
        dir_edges.append((v, u))
    visited = {C}
    queue = collections.deque([C])
    while queue:
        state = queue.popleft()
        for u, v in dir_edges:
            if state[u] >= 2:
                nxt = list(state)
                nxt[u] -= 2
                nxt[v] += 1
                if nxt[target] >= req:
                    return True
                nxt_t = tuple(nxt)
                if nxt_t not in visited:
                    visited.add(nxt_t)
                    queue.append(nxt_t)
    return False


# ---------------------------------------------------------------------------
# Network enumeration for 1..4 edges
# ---------------------------------------------------------------------------

def enumerate_sp_shapes(num_edges: int, costs: Tuple[int, ...]) -> List[SPNet]:
    """Generate ordered directed SP networks with exact edge count."""
    def build(k: int, src: int, tgt: int, next_v: int, next_a: int) -> List[Tuple[SPNet, int, int]]:
        if k == 1:
            return [(SPNet("edge", src, tgt, c, arc_id=next_a), next_v, next_a + 1) for c in costs]
        out = []
        for split in range(1, k):
            # Parallel composition
            lefts = build(split, src, tgt, next_v, next_a)
            for lnet, nv1, na1 in lefts:
                rights = build(k - split, src, tgt, nv1, na1)
                for rnet, nv2, na2 in rights:
                    out.append((SPNet("parallel", src, tgt, left=lnet, right=rnet), nv2, na2))
            # Series composition with fresh join vertex
            mid = next_v
            lefts_s = build(split, src, mid, next_v + 1, next_a)
            for lnet, nv1, na1 in lefts_s:
                rights_s = build(k - split, mid, tgt, nv1, na1)
                for rnet, nv2, na2 in rights_s:
                    out.append((SPNet("series", src, tgt, left=lnet, right=rnet), nv2, na2))
        return out

    return [net for (net, _, _) in build(num_edges, 0, 1, 2, 0)]


def verify_sha256_pins() -> int:
    pin_file = PKG_DIR / "SOURCES.sha256"
    assert pin_file.is_file(), "Missing SOURCES.sha256"
    lines = [ln.strip() for ln in pin_file.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) > 0, "Empty SOURCES.sha256"
    recorded = {}
    for ln in lines:
        parts = ln.split()
        assert len(parts) == 2, "Malformed SOURCES.sha256 line: %r" % (ln,)
        digest, rel = parts
        assert len(digest) == 64 and all(ch in "0123456789abcdef" for ch in digest)
        assert rel not in recorded, "Duplicate SOURCES.sha256 entry: %s" % rel
        p = (PKG_DIR / rel).resolve()
        assert p.is_file(), "Pinned file missing: %s" % rel
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        assert actual == digest, "SHA-256 mismatch for %s: expected %s got %s" % (rel, digest, actual)
        recorded[rel] = digest
    # Ensure all source files in package/ are pinned
    required_rels = {
        'lake-manifest.json',
        'lakefile.toml',
        'lean-toolchain',
        'src/PaperD3/Bounds.lean',
        'src/PaperD3/Compression.lean',
        'src/PaperD3/Network.lean',
        'src/PaperD3Audit.lean',
        'verify.py',
    }
    for rel in sorted(required_rels):
        assert (PKG_DIR / rel).is_file(), "Missing required package file: %s" % rel
    expected_rels = set(required_rels) | {
        p.relative_to(PKG_DIR).as_posix() for p in (PKG_DIR / "src").rglob("*.lean")
    }
    assert set(recorded.keys()) == expected_rels, (
        "SOURCES.sha256 inventory mismatch: unpinned=%s extra=%s"
        % (sorted(expected_rels - set(recorded.keys())), sorted(set(recorded.keys()) - expected_rels))
    )
    return len(recorded)


def main() -> None:
    t0 = time.monotonic()

    # (a) Pin integrity
    n_pins = verify_sha256_pins()
    print("[a] SOURCES.sha256 OK (%d files pinned and verified)" % n_pins)

    # (b) Exhaustive 1-4 edge SP networks with costs {2, 3} and stocks {0..4}
    #     For 1-3 edges: full Cartesian product of stocks {0..4}.
    #     For 4 edges: {0, 1, 3} for 1-2 interiors; {0,2,4}x{0,1,3}x{0,1,4} for 3 interiors.
    q_max = 16
    checked_b = 0
    for k in (1, 2, 3, 4):
        shapes = enumerate_sp_shapes(k, (2, 3))
        if k <= 2:
            stock_vals = (0, 1, 2, 3, 4)
        elif k == 3:
            stock_vals = (0, 1, 2, 3, 4)
        else:
            stock_vals = (0, 1, 3)
        for net in shapes:
            net.validate()
            ints = sorted(net.interiors())
            # Build stock assignments
            if not ints:
                configs = [{}]
            elif len(ints) == 1:
                configs = [{ints[0]: s} for s in stock_vals]
            elif len(ints) == 2:
                configs = [{ints[0]: a, ints[1]: b} for a in stock_vals for b in stock_vals]
            else:
                configs = [
                    {ints[0]: a, ints[1]: b, ints[2]: c}
                    for a in (0, 2, 4) for b in (0, 1, 3) for c in (0, 1, 4)
                ]
            for C in configs:
                cc = compress_net(net, C)
                dp = demand_dp(net, C, q_max)
                for q in range(q_max + 1):
                    assert cc.eval_fast(q) == dp[q], "DP mismatch on k=%d C=%s q=%d" % (k, C, q)
                    assert dp[q] <= q * net.min_path_cost()
                # Discrete convexity
                diffs = [dp[q] - dp[q - 1] for q in range(1, q_max + 1)]
                for i in range(len(diffs)):
                    assert diffs[i] >= 0
                    if i + 1 < len(diffs):
                        assert diffs[i] <= diffs[i + 1]
                # Sharp bounds
                assert len(cc.mid) <= net.series_count()
                assert cc.zeros <= net.total_internal_stock(C)
                assert cc.tail == net.min_path_cost()
                assert cc.tail <= net.arc_product()
                # Query inversion
                for budget in (0, 1, 2, 5, 10, 25):
                    mx = cc.count_le(budget)
                    assert cc.eval_fast(mx) <= budget < cc.eval_fast(mx + 1)
                checked_b += 1
    print("[b] Exhaustive 1-4 edge DP vs compressed OK (%d network/stock pairs, q=0..%d)" % (checked_b, q_max))

    # (c) Literal directed legal-play BFS vs F_N(q)
    #     Includes ties, pre-stocked joins paying all of B's initial requests, and huge stock 10^100 + 1.
    bfs_cases = 0
    for k in (1, 2, 3):
        for net in enumerate_sp_shapes(k, (2, 3)):
            ints = sorted(net.interiors())
            if not ints:
                configs = [{}]
            elif len(ints) == 1:
                configs = [{ints[0]: s} for s in (0, 1, 2, 3, 5)]
            else:
                configs = [{ints[0]: a, ints[1]: b} for a in (0, 1, 2, 4) for b in (0, 1, 3)]
            for C in configs:
                cc = compress_net(net, C)
                for q in (0, 1, 2, 3):
                    cost = cc.eval_fast(q)
                    if cost <= 10:
                        assert literal_delivers_bfs(net, C, cost, q), "BFS failed at exact cost"
                        if cost > 0:
                            assert not literal_delivers_bfs(net, C, cost - 1, q), "BFS beat lower bound"
                        bfs_cases += 1

    # Explicit tied-branch network: two identical 2-edge paths + direct edge of cost 4
    p_a = SPNet("series", 0, 1, left=SPNet("edge", 0, 2, 2, arc_id=0), right=SPNet("edge", 2, 1, 2, arc_id=1))
    p_b = SPNet("series", 0, 1, left=SPNet("edge", 0, 3, 2, arc_id=2), right=SPNet("edge", 3, 1, 2, arc_id=3))
    p_dir = SPNet("edge", 0, 1, 4, arc_id=4)
    tied = SPNet("parallel", 0, 1, left=SPNet("parallel", 0, 1, left=p_a, right=p_b), right=p_dir)
    tied.validate()
    C_tied = {2: 1, 3: 1}
    cc_tied = compress_net(tied, C_tied)
    assert cc_tied.zeros == 0 and cc_tied.mid == [2, 2] and cc_tied.tail == 4
    for q in range(4):
        cost = cc_tied.eval_fast(q)
        assert literal_delivers_bfs(tied, C_tied, cost, q)
        if cost > 0:
            assert not literal_delivers_bfs(tied, C_tied, cost - 1, q)
        bfs_cases += 1

    # Pre-stocked join paying all of B's initial requests + huge stock 10^100 + 1
    huge = 10 ** 100 + 1
    ser_huge = SPNet(
        "series", 0, 1,
        left=SPNet("edge", 0, 2, 2, arc_id=0),
        right=SPNet("series", 2, 1,
                    left=SPNet("edge", 2, 3, 2, arc_id=1),
                    right=SPNet("edge", 3, 1, 2, arc_id=2)),
    )
    ser_huge.validate()
    C_huge = {2: huge, 3: 1}
    cc_huge = compress_net(ser_huge, C_huge)
    assert cc_huge.tail == 8 and len(cc_huge.mid) <= ser_huge.series_count()
    # Verify exact free run from join stock 10^100 + 1:
    # B has edge(2,3,2) ∘ edge(3,1,2) with C(3)=1 -> B marginals: 2, 4, 4, ...
    # B(1)=2, B(q)=4q-2 for q>=1. B(q) <= huge iff 4q-2 <= 10^100 + 1 iff q <= (10^100 + 3)//4.
    q_free = (huge + 2) // 4
    assert cc_huge.zeros == q_free
    assert cc_huge.eval_fast(q_free) == 0
    assert cc_huge.eval_fast(q_free + 1) > 0
    assert cc_huge.eval_fast(q_free + 1) == demand_dp(ser_huge, C_huge, 0)[0] + 2 * (4 * (q_free + 1) - 2 - huge)
    # Also small pre-stocked join checked by literal BFS (C(2) = 10 paying B(1)=2, B(2)=6, B(3)=10; B(4)=14 -> 2*4=8)
    C_pre = {2: 10, 3: 1}
    cc_pre = compress_net(ser_huge, C_pre)
    assert cc_pre.zeros == 3 and cc_pre.mid == [] and cc_pre.tail == 8
    for q in range(6):
        cost = cc_pre.eval_fast(q)
        assert literal_delivers_bfs(ser_huge, C_pre, cost, q)
        if cost > 0:
            assert not literal_delivers_bfs(ser_huge, C_pre, cost - 1, q)
        bfs_cases += 1
    print("[c] Literal directed BFS + ties + pre-stocked join + huge 10^100+1 OK (%d BFS checks)" % bfs_cases)

    # (d) Equality family E = s = k (k = 1..12) and 3-edge path 6, 8, 8, ...
    for k in range(1, 13):
        net = SPNet("series", 0, 1, left=SPNet("edge", 0, 2, 2, arc_id=0), right=SPNet("edge", 2, 1, 2, arc_id=1))
        for j in range(1, k):
            pj = SPNet("series", 0, 1,
                       left=SPNet("edge", 0, j + 2, 2, arc_id=2 * j),
                       right=SPNet("edge", j + 2, 1, 2, arc_id=2 * j + 1))
            net = SPNet("parallel", 0, 1, left=net, right=pj)
        net.validate()
        C_eq = {v: 1 for v in net.interiors()}
        cc_eq = compress_net(net, C_eq)
        assert net.series_count() == k
        assert cc_eq.zeros == 0 and cc_eq.mid == [2] * k and cc_eq.tail == 4
        assert len(cc_eq.mid) == net.series_count()

    p3 = SPNet(
        "series", 0, 3,
        left=SPNet("edge", 0, 1, 2, arc_id=0),
        right=SPNet("series", 1, 3,
                    left=SPNet("edge", 1, 2, 2, arc_id=1),
                    right=SPNet("edge", 2, 3, 2, arc_id=2)),
    )
    p3.validate()
    cc_p3 = compress_net(p3, {1: 1, 2: 0})
    assert cc_p3.zeros == 0 and cc_p3.mid == [6] and cc_p3.tail == 8
    assert [cc_p3.eval_fast(q) for q in range(6)] == [0, 6, 14, 22, 30, 38]
    print("[d] Equality family E=s=k (k=1..12) and 3-edge path (6,8,8,...) OK")

    # (e) Stock-interval bounds F_U <= F_C <= F_L and mass-capped truncation
    interval_checks = 0
    for net in enumerate_sp_shapes(3, (2, 3)):
        ints = sorted(net.interiors())
        L = {v: 0 for v in ints}
        U = {v: 3 for v in ints}
        cc_L = compress_net(net, L)
        cc_U = compress_net(net, U)
        if not ints:
            stock_configs = [{}]
        elif len(ints) == 1:
            stock_configs = [{ints[0]: a} for a in range(4)]
        else:
            stock_configs = [{ints[0]: a, ints[1]: b} for a in range(4) for b in range(4)]
        for C in stock_configs:
            cc_C = compress_net(net, C)
            for q in range(10):
                assert cc_U.eval_fast(q) <= cc_C.eval_fast(q) <= cc_L.eval_fast(q)
            for M in (0, 3, 8, 15):
                prof = cc_C.trunc_profile(M)
                for q in range(12):
                    got = prof[q] if q < len(prof) else None
                    assert got == cap_eval_dp(net, C, M, q)
            interval_checks += 1
    print("[e] Stock-interval bounds F_U <= F_C <= F_L & truncation OK (%d checks)" % interval_checks)

    # (f) Embedded-network ambient-graph separation witness on K_3
    k3_path = SPNet(
        "series", 0, 2,
        left=SPNet("edge", 0, 1, 2, arc_id=0),
        right=SPNet("edge", 1, 2, 2, arc_id=1),
    )
    k3_path.validate()
    cc_k3 = compress_net(k3_path, {1: 0})
    assert cc_k3.eval_fast(1) == 4
    assert not literal_delivers_bfs(k3_path, {1: 0}, 2, 1)
    assert ordinary_delivers_bfs(3, [(0, 1), (1, 2), (0, 2)], (2, 0, 0), target=2, req=1)
    print("[f] Ambient-graph K_3 separation witness OK")

    dt = time.monotonic() - t0
    print("ALL PAPER D3 CHECKS PASSED in %.2fs" % dt)


if __name__ == "__main__":
    main()
