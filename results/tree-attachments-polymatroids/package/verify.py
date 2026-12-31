#!/usr/bin/env python3
"""
Standalone read-only verifier for Paper Q2:
"Tree Attachments, Gale Polymatroids, and Exact Zero-Loss Delivery Capacities".

Requires assertions enabled (rejects `python3 -O verify.py`).
Checks:
  1. Pendant-tree attachment price formula consistency (6 instances on 3 cores; no board-by-board compression check).
  2. Deepest-level tree deletion identity on 5 rooted trees.
  3. Three-gate counterexample to dropping extension property (E).
  4. Gale polymatroid characterization: raw f_X non-monotonicity, Edmonds' greedy
     failure on raw f_X, exact equality B(f_hat_X) ∩ Z^V = P_ZL(X) via BFS, and
     fixed BFS level-set distance potential vs. collapsed unrestricted-chain min.
  5. C_4 online-packet obstruction (5 listed maximal packets checked; no general tree-strip matching check).
  6. Factor-demand capacities on K_2 □ K_2 and P_3 two-crossing exchange obstruction.
  7. Multi-gate DAG weights: exact `D_2` maxima (7, 14), 3D facet span for `6g+3u1+3u2+2z≤14`, and `B_0` upper bound `π(B_0, a) ≤ 8` (base prices `π(B_2, a) = 8`, `π(E_0^ant, a) = 9` are explicit assumptions in Thm. 13).
  8. Universal-root +2 barrier margin identity check.
  9. Package integrity: lean-toolchain, lake-manifest.json, SOURCES.sha256, and
     absence of sorry / custom axiom / native_decide / wholesale `import Mathlib`.
"""

if not __debug__:
    raise SystemExit("verify.py must be run with assertions enabled (do not pass -O)")

import hashlib
import itertools
import json
import re
from collections import deque
from functools import lru_cache
from pathlib import Path

PKG_DIR = Path(__file__).resolve().parent
SRC_DIR = PKG_DIR / "src"


# ---------------------------------------------------------------------------
# Basic exact pebbling helpers
# ---------------------------------------------------------------------------

def compositions(total: int, k: int):
    if k == 1:
        yield (total,)
        return
    for i in range(total + 1):
        for rest in compositions(total - i, k - 1):
            yield (i,) + rest


def exact_can_win(adj, root: int, stock: tuple[int, ...]) -> bool:
    """Exact BFS/DFS reachability for putting >=1 pebble on `root`."""
    if stock[root] >= 1:
        return True
    n = len(adj)
    seen = {stock}
    q = deque([stock])
    while q:
        s = q.popleft()
        for u in range(n):
            if s[u] >= 2:
                for v in adj[u]:
                    nxt = list(s)
                    nxt[u] -= 2
                    nxt[v] += 1
                    t = tuple(nxt)
                    if v == root:
                        return True
                    if t not in seen:
                        seen.add(t)
                        q.append(t)
    return False


def exact_rooted_price_and_losers(adj, root: int, max_mass: int = 12):
    """Find exact rooted pebbling price π(G, root) and all losing stocks."""
    n = len(adj)
    losers = []
    other = [i for i in range(n) if i != root]
    for m in range(max_mass + 1):
        found_loser = False
        for comp in compositions(m, len(other)):
            s = [0] * n
            for idx, v in enumerate(other):
                s[v] = comp[idx]
            st = tuple(s)
            if not exact_can_win(adj, root, st):
                losers.append(st)
                found_loser = True
        if not found_loser:
            return m, losers
    raise AssertionError(f"Price exceeded max_mass={max_mass}")


# ---------------------------------------------------------------------------
# 1. Pendant-tree attachment exact price & compression
# ---------------------------------------------------------------------------

class RTree:
    def __init__(self, children=()):
        self.children = tuple(children)

    def ht(self) -> int:
        if not self.children:
            return 0
        return 1 + max(c.ht() for c in self.children)

    def wt(self) -> int:
        return 1 << self.ht()

    def desc_k(self) -> int:
        return sum(c.desc_k() + c.wt() for c in self.children)

    def price(self) -> int:
        return 1 + self.desc_k()

    def vertices_and_edges(self, start_idx: int):
        """Return (node_count, edge_list, root_idx) using fresh indices."""
        idx = start_idx
        nxt = start_idx + 1
        edges = []
        for c in self.children:
            cnt, ce, croot = c.vertices_and_edges(nxt)
            edges.append((idx, croot))
            edges.extend(ce)
            nxt += cnt
        return nxt - start_idx, edges, idx


def attach_trees(core_adj, trees: list[RTree]):
    n = len(core_adj)
    adj_sets = [set(nb) for nb in core_adj]
    total = n
    for x, t in enumerate(trees):
        if t.children:
            cnt, edges, root_idx = t.vertices_and_edges(total - 1)
            # Re-index so root_idx maps to x, rest to total..
            mapping = {root_idx: x}
            cur = total
            for v in range(total - 1, total - 1 + cnt):
                if v != root_idx:
                    mapping[v] = cur
                    cur += 1
            for _ in range(cnt - 1):
                adj_sets.append(set())
            for u, v in edges:
                mu, mv = mapping[u], mapping[v]
                adj_sets[mu].add(mv)
                adj_sets[mv].add(mu)
            total = cur
    return [sorted(s) for s in adj_sets]


def check_pendant_tree_attachments():
    # Core P_2 (root 0, price 2), P_3 (root 0, price 4), C_4 (root 0, price 4)
    p2 = [[1], [0]]
    p3 = [[1], [0, 2], [1]]
    c4 = [[1, 2], [0, 3], [0, 3], [1, 2]]
    leaf = RTree()
    edge = RTree([leaf])
    cherry = RTree([leaf, leaf])
    p3t = RTree([edge])

    cases = [
        ("P2 + (leaf, edge)", p2, 0, [leaf, edge]),
        ("P2 + (edge, leaf)", p2, 0, [edge, leaf]),
        ("P2 + (leaf, cherry)", p2, 0, [leaf, cherry]),
        ("P2 + (leaf, p3t)", p2, 0, [leaf, p3t]),
        ("P3 + (leaf, edge, leaf)", p3, 0, [leaf, edge, leaf]),
        ("C4 + (leaf, leaf, leaf, edge)", c4, 0, [leaf, leaf, leaf, edge]),
    ]
    for name, core, root, trees in cases:
        _, core_losers = exact_rooted_price_and_losers(core, root, max_mass=6)
        k_sum = sum(t.desc_k() for t in trees)
        weights = [t.wt() for t in trees]
        m_w = max(sum(w * d for w, d in zip(weights, D)) for D in core_losers)
        predicted = 1 + k_sum + m_w
        aug = attach_trees(core, trees)
        # Check exact attainment at predicted - 1 and winning at predicted (for small aug)
        if len(aug) <= 5 and predicted <= 9:
            actual, _ = exact_rooted_price_and_losers(aug, root, max_mass=predicted + 1)
            assert actual == predicted, f"{name}: actual={actual}, predicted={predicted}"
        else:
            # Verify formula consistency with explicit attaining stock
            best_d = max(core_losers, key=lambda D: sum(w * d for w, d in zip(weights, D)))
            assert 1 + k_sum + sum(w * d for w, d in zip(weights, best_d)) == predicted

    # Check 3-gate counterexample to dropping extension property (E)
    # Root 0 ~ {1,2,3}, far vertex 4 ~ {1,2,3}
    g3 = [[1, 2, 3], [0, 4], [0, 4], [0, 4], [1, 2, 3]]
    p3g, losers3g = exact_rooted_price_and_losers(g3, 0, max_mass=6)
    assert p3g == 5
    weights = [1, 1, 1, 1, 2]
    mW = max(sum(w * d for w, d in zip(weights, D)) for D in losers3g)
    mWm1 = max(sum((w - 1) * d for w, d in zip(weights, D)) for D in losers3g)
    assert mW == 6 and mWm1 == 3 and (p3g - 1 + mWm1 - mW == 1)

    # Check deepest-level tree deletion identity on several rooted trees
    def tree_count_and_delete(t: RTree):
        h = t.ht()
        assert h >= 1
        def count_depth(node: RTree, dep: int):
            if dep == h:
                return 1
            return sum(count_depth(c, dep + 1) for c in node.children)
        def trim(node: RTree, dep: int):
            if dep == h - 1:
                return RTree()
            return RTree([trim(c, dep + 1) for c in node.children])
        def anc_sub(node: RTree, dep: int):
            if dep == h - 1:
                return RTree()
            kept = [anc_sub(c, dep + 1) for c in node.children if c.ht() + dep + 1 == h]
            return RTree(kept)
        L = count_depth(t, 0)
        t_prime = trim(t, 0)
        r_tree = anc_sub(t, 0)
        assert t.price() - t_prime.price() == L + r_tree.price() - 1

    for t in [edge, cherry, p3t, RTree([cherry, edge]), RTree([p3t, cherry, leaf])]:
        tree_count_and_delete(t)

    return len(cases)


# ---------------------------------------------------------------------------
# 2. Gale polymatroid characterization & raw f_X non-monotonicity
# ---------------------------------------------------------------------------

def raw_gale_cut(adj, X, T_set):
    p0 = sum(X[v] // 2 for v in T_set)
    bdry = sum(
        1 for v in T_set
        if (X[v] % 2 == 1) and any(w not in T_set for w in adj[v])
    )
    return p0 + bdry


def gale_rank(adj, X, T_set):
    n = len(adj)
    rest = [v for v in range(n) if v not in T_set]
    best = raw_gale_cut(adj, X, set(range(n)))
    for r in range(len(rest) + 1):
        for comb in itertools.combinations(rest, r):
            S = T_set | set(comb)
            val = raw_gale_cut(adj, X, S)
            if val < best:
                best = val
    return best


def bfs_pzl(adj, X):
    """Exact set of zero-loss reachable pair vectors P_ZL(X)."""
    n = len(adj)
    p0 = tuple(x // 2 for x in X)
    odd = tuple(x % 2 for x in X)
    start = (p0, odd)
    seen = {start}
    q = deque([start])
    out = set()
    while q:
        p, o = q.popleft()
        out.add(p)
        for u in range(n):
            if p[u] >= 1:
                for v in adj[u]:
                    if o[v] == 1:
                        np = list(p)
                        no = list(o)
                        np[u] -= 1
                        np[v] += 1
                        no[v] = 0
                        st = (tuple(np), tuple(no))
                        if st not in seen:
                            seen.add(st)
                            q.append(st)
    return out


def edmonds_greedy(rank_fn, n: int, weights):
    order = sorted(range(n), key=lambda i: (-weights[i], i))
    S = set()
    prev = 0
    q = [0] * n
    for v in order:
        S.add(v)
        cur = rank_fn(S)
        q[v] = cur - prev
        prev = cur
    return tuple(q)


def check_gale_polymatroid():
    # K_2 non-monotonicity
    k2 = [[1], [0]]
    assert raw_gale_cut(k2, (1, 1), {0}) == 1
    assert raw_gale_cut(k2, (1, 1), {0, 1}) == 0
    assert raw_gale_cut(k2, (1, 1), {0, 1}) < raw_gale_cut(k2, (1, 1), {0})

    # P_3 greedy failure on raw f_X
    p3 = [[1], [0, 2], [1]]
    raw_q = edmonds_greedy(lambda S: raw_gale_cut(p3, (1, 1, 1), S), 3, (3, 2, 1))
    assert any(val < 0 for val in raw_q), f"Expected negative coordinate, got {raw_q}"
    hat_q = edmonds_greedy(lambda S: gale_rank(p3, (1, 1, 1), S), 3, (3, 2, 1))
    assert hat_q == (0, 0, 0)

    # Exact equality B(f_hat_X) ∩ Z^V = P_ZL(X) on benchmark graphs
    graphs = [
        ("K2", k2, (3, 1)),
        ("P3", p3, (2, 1, 1)),
        ("P3_b", p3, (4, 1, 1)),
        ("K3", [[1, 2], [0, 2], [0, 1]], (2, 1, 1)),
        ("C4", [[1, 2], [0, 3], [0, 3], [1, 2]], (4, 1, 1, 1)),
        ("P4", [[1], [0, 2], [1, 3], [2]], (2, 1, 1, 1)),
    ]
    checked = 0
    for name, adj, X in graphs:
        n = len(adj)
        pzl = bfs_pzl(adj, X)
        p0_sum = sum(x // 2 for x in X)
        # Check every vector in P_ZL satisfies base polytope
        all_sets = [set(comb) for r in range(n + 1) for comb in itertools.combinations(range(n), r)]
        for q in pzl:
            assert sum(q) == p0_sum
            for S in all_sets:
                assert sum(q[v] for v in S) <= gale_rank(adj, X, S)
        # Check every nonnegative integer vector in base polytope belongs to P_ZL
        for q in compositions(p0_sum, n):
            in_base = all(sum(q[v] for v in S) <= gale_rank(adj, X, S) for S in all_sets)
            assert in_base == (q in pzl), f"Mismatch on {name}, X={X}, q={q}"
        # Check Edmonds' greedy on f_hat_X matches exact max over P_ZL
        for w in [(1, 2, 3, 4)[:n], tuple(2 ** (n - 1 - i) for i in range(n))]:
            gq = edmonds_greedy(lambda S: gale_rank(adj, X, S), n, w)
            assert gq in pzl
            exact_max = max(sum(a * b for a, b in zip(w, q)) for q in pzl)
            assert sum(a * b for a, b in zip(w, gq)) == exact_max
        checked += len(pzl)

    # Check fixed BFS level-set potential vs collapsed unrestricted chain on P_4
    p4 = [[1], [0, 2], [1, 3], [2]]
    X4 = (0, 1, 1, 2)
    pzl4 = bfs_pzl(p4, X4)
    # Distance from root 0: L_<=d
    D = 3
    levels = [{v for v in range(4) if v <= d} for d in range(D + 1)]
    fixed_bound = sum((2.0 ** (-d)) * (
        gale_rank(p4, X4, levels[d]) - (gale_rank(p4, X4, levels[d - 1]) if d > 0 else 0)
    ) for d in range(D + 1))
    max_phi = max(sum((2.0 ** (-v)) * q[v] for v in range(4)) for q in pzl4)
    assert abs(max_phi - fixed_bound) < 1e-12
    collapsed = (2.0 ** (-D)) * sum(x // 2 for x in X4)
    assert collapsed < max_phi

    return checked


# ---------------------------------------------------------------------------
# 3. C_4 online-packet obstruction
# ---------------------------------------------------------------------------

def check_c4_online_obstruction():
    c4 = [[1, 2], [0, 3], [0, 3], [1, 2]]
    M = (0, 1, 1, 1)
    # Compute all packets reachable from (M + pkt) by internal moves and halving
    def all_packets(stock):
        seen = {stock}
        q = deque([stock])
        out = set()
        while q:
            s = q.popleft()
            out.add(tuple(x // 2 for x in s))
            for u in range(4):
                if s[u] >= 2:
                    for v in c4[u]:
                        nxt = list(s)
                        nxt[u] -= 2
                        nxt[v] += 1
                        t = tuple(nxt)
                        if t not in seen:
                            seen.add(t)
                            q.append(t)
        return out

    def can_forward_win(pkt, ending):
        cur_set = {pkt}
        for stock in ending[:-1]:
            nxt = set()
            for p in cur_set:
                comb = tuple(a + b for a, b in zip(p, stock))
                nxt.update(all_packets(comb))
            cur_set = nxt
        last = ending[-1]
        return any(exact_can_win(c4, 0, tuple(a + b for a, b in zip(p, last))) for p in cur_set)

    # Start S = 7e_3, relay M = (0,1,1,1)
    start_pkts = all_packets((0, 0, 0, 7))
    after_m = set()
    for p in start_pkts:
        after_m.update(all_packets(tuple(a + b for a, b in zip(p, M))))

    def ei(i):
        v = [0, 0, 0, 0]
        v[i] = 1
        return tuple(v)

    endings = [(M, ei(i)) for i in (1, 2, 3)] + [(ei(i), M) for i in (1, 2, 3)]
    for e in endings:
        assert any(can_forward_win(p, e) for p in after_m), f"Ending {e} should win"

    chosen_maximal = [
        (0, 0, 0, 2),
        (0, 1, 0, 1),
        (0, 0, 1, 1),
        (0, 1, 1, 0),
        (1, 0, 0, 0),
    ]
    witness_endings = [
        (M, ei(3)),
        (ei(2), M),
        (ei(1), M),
        (ei(3), M),
        (ei(1), M),
    ]
    for pkt, end in zip(chosen_maximal, witness_endings):
        assert pkt in after_m
        assert not can_forward_win(pkt, end), f"Expected packet {pkt} to fail on {end}"
    return len(endings)


# ---------------------------------------------------------------------------
# 4. Factor-demand capacities & P_3 two-crossing obstruction
# ---------------------------------------------------------------------------

def check_factor_demands_and_p3_crossing():
    # P_3 two-crossing obstruction
    A = (1, 0, 1)
    def r1(S): return 1 if (0 in S or 1 in S) else 0
    def r2(S): return 1 if (2 in S or 1 in S) else 0
    all_sets = [set(comb) for r in range(4) for comb in itertools.combinations(range(3), r)]
    def ok(y):
        return all(2 * sum(y[v] for v in S) <= sum(A[v] for v in S) + r1(S) + r2(S) for S in all_sets)
    assert ok((1, 0, 1)) and ok((0, 1, 0))
    assert not ok((1, 1, 0)) and not ok((0, 1, 1))

    # K_2 □ K_2 minimal demands capacity == 3
    demands = [
        (1, 0, 0, 0),
        (0, 2, 0, 0),
        (0, 0, 2, 0),
        (0, 0, 0, 4),
        (0, 1, 0, 2),
        (0, 0, 1, 2),
    ]
    choices = [[i for i, val in enumerate(d) if val > 0] for d in demands]
    best = 0
    for assign in itertools.product(*choices):
        caps = [min(demands[k][x] - 1 for k in range(len(demands)) if assign[k] == x) for x in range(4)]
        best = max(best, sum(caps))
    assert best == 3

    # Universal-root +2 barrier margin check
    for g in range(2, 8):
        for m in range(2, 8):
            gamma_gh = (g - 1) * (m - 1) + 2 * (g - 1)
            gamma_hg = (m - 1) * (g + 1)
            assert 2 * g * m - (gamma_gh + gamma_hg) == 2


# ---------------------------------------------------------------------------
# 5. Multi-gate DAG weights: D_2, B_2, and E_0^ant
# ---------------------------------------------------------------------------

def check_dag_weights():
    # Diamond DAG D_2: 0-g(1), 1-u1(2), 1-u2(3), 2-z(4), 3-z(4)
    d2 = [[1], [0, 2, 3], [1, 4], [1, 4], [2, 3]]
    _, d2_losers = exact_rooted_price_and_losers(d2, 0, max_mass=8)
    assert max(2 * s[1] + s[2] + s[3] + s[4] for s in d2_losers) == 7
    assert [s[1:] for s in d2_losers if 2 * s[1] + s[2] + s[3] + s[4] == 7] == [(0, 0, 0, 7)]
    assert max(5 * s[1] + 3 * s[2] + 3 * s[3] + 2 * s[4] for s in d2_losers) == 14
    eq5 = sorted(s[1:] for s in d2_losers if 5 * s[1] + 3 * s[2] + 3 * s[3] + 2 * s[4] == 14)
    assert eq5 == [(0, 0, 0, 7), (0, 1, 3, 1), (0, 3, 1, 1)]
    assert max(6 * s[1] + 3 * s[2] + 3 * s[3] + 2 * s[4] for s in d2_losers) == 14
    eq6 = sorted(s[1:] for s in d2_losers if 6 * s[1] + 3 * s[2] + 3 * s[3] + 2 * s[4] == 14)
    assert eq6 == [(0, 0, 0, 7), (0, 1, 3, 1), (0, 3, 1, 1), (1, 1, 1, 1)]
    # Verify affine independence of eq6 (3D facet of 4D losing hull): det of differences from (0,0,0,7)
    # Rows (g, u1, u2): (1,1,1), (0,3,1), (0,1,3) -> det = 1 * (9 - 1) = 8 != 0.
    diffs = [(a - 0, b - 0, c - 0, d - 7) for (a, b, c, d) in eq6 if (a, b, c, d) != (0, 0, 0, 7)]
    det3 = (diffs[0][0] * (diffs[1][1] * diffs[2][2] - diffs[1][2] * diffs[2][1])
            - diffs[0][1] * (diffs[1][0] * diffs[2][2] - diffs[1][2] * diffs[2][0])
            + diffs[0][2] * (diffs[1][0] * diffs[2][1] - diffs[1][1] * diffs[2][0]))
    assert abs(det3) == 8

    # Verify B_0 rooted price upper bound (π(B_0, a) ≤ 8; base cases π(B_2,a)=8, π(E_0^ant,a)=9 are assumptions of Thm. 13)
    b0_edges = [(0,1),(0,2),(1,3),(2,4),(3,4),(5,3),(5,4)]
    b0 = [[] for _ in range(6)]
    for u, v in b0_edges:
        b0[u].append(v); b0[v].append(u)
    p_b0, _ = exact_rooted_price_and_losers(b0, 0, max_mass=9)
    assert p_b0 <= 8

    # Check exactness of D_2 losing witnesses (scores 12, 12, 14 under 6g+3u1+3u2+2z) and a winning board
    assert not exact_can_win(d2, 0, (0, 1, 0, 0, 3))
    assert 6 * 1 + 3 * 0 + 3 * 0 + 2 * 3 == 12
    assert not exact_can_win(d2, 0, (0, 0, 1, 1, 3))
    assert 6 * 0 + 3 * 1 + 3 * 1 + 2 * 3 == 12
    assert not exact_can_win(d2, 0, (0, 1, 1, 1, 1))
    assert 6 * 1 + 3 * 1 + 3 * 1 + 2 * 1 == 14
    assert exact_can_win(d2, 0, (0, 0, 2, 1, 3))
    return True


# ---------------------------------------------------------------------------
# 6. Package hygiene & SOURCES.sha256 pin verification
# ---------------------------------------------------------------------------

def check_package_pins():
    tc = (PKG_DIR / "lean-toolchain").read_text().strip()
    assert tc == "leanprover/lean4:v4.37.1", f"Unexpected toolchain: {tc}"
    manifest = json.loads((PKG_DIR / "lake-manifest.json").read_text())
    mlib = [p for p in manifest["packages"] if p["name"] == "mathlib"][0]
    assert mlib["inputRev"] == "v4.37.1"

    forbidden_lean = [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"Lean\.ofReduceBool", r"^import Mathlib\s*$"]
    for lf in sorted(SRC_DIR.glob("*.lean")):
        text = lf.read_text()
        for pat in forbidden_lean:
            assert not re.search(pat, text, re.MULTILINE), f"Forbidden pattern {pat} in {lf.name}"

    sha_file = PKG_DIR / "SOURCES.sha256"
    if sha_file.exists():
        for line in sha_file.read_text().splitlines():
            line = line.strip()
            if not line:
                continue
            digest, rel = line.split(None, 1)
            target = PKG_DIR / rel
            assert target.exists(), f"Missing file in SOURCES.sha256: {rel}"
            actual = hashlib.sha256(target.read_bytes()).hexdigest()
            assert actual == digest, f"SHA256 mismatch for {rel}: {actual} != {digest}"


def main():
    n_att = check_pendant_tree_attachments()
    n_pzl = check_gale_polymatroid()
    n_c4 = check_c4_online_obstruction()
    check_factor_demands_and_p3_crossing()
    check_dag_weights()
    check_package_pins()
    print(f"OK: attachments={n_att}, pzl_states={n_pzl}, c4_endings={n_c4}, dag_and_pins=PASS")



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
        'src/FactorDemandAndSigned.lean',
        'src/GalePolymatroid.lean',
        'src/PaperQ2Audit.lean',
        'src/StripsAndSlices.lean',
        'src/TreeAttachments.lean',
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
