"""Independent Python arithmetic & integrity checker for Paper X.

Verifies:
1. Transitive import closure completeness and Lean code hygiene for PaperXAudit.
2. Exact algebraic threshold identities and numerical inequalities for:
   - Stacked eventual linearity onset T = 3 n^2
   - Mixed-pattern uniform onset T = n(n(3nQ+Q) + 2nQ) + 2 = 3 n^2 (n+1) Q + 2
   - Fund reserve bound A*w <= Q*((N+1)*Q*R + c) and M + A*w <= u*Q*R + c
3. Graph-theoretic examples of the Interval property, the ignore_one vertex-weight
   barrier, and tensor slope factorization on small connected graphs.
"""
from __future__ import annotations

if not __debug__:
    raise SystemExit("ERROR: verify.py uses assert statements; run without python -O.")

import re
from collections import deque
from pathlib import Path

BASE = Path(__file__).resolve().parent
SRC = BASE / "lean"


def log(msg: str) -> None:
    print(msg)


# 1. Source closure & code hygiene check
src_files = sorted(p for p in SRC.iterdir() if p.is_file())
assert all(p.suffix == ".lean" for p in src_files), "Non-.lean file in lean/"
assert not any(p.name.endswith(".bak") for p in src_files), ".bak file in lean/"

seen: set[str] = set()
order: list[str] = []


def visit(mod: str) -> None:
    if mod in seen:
        return
    seen.add(mod)
    p = SRC / f"{mod}.lean"
    assert p.is_file(), f"Missing imported module: {mod}"
    txt = p.read_text(encoding="utf-8")
    for imp in re.findall(r"^import\s+(\w+)", txt, re.M):
        visit(imp)
    order.append(mod)


visit("PaperXAudit")
assert len(order) == len(src_files), (
    f"Unused files in lean/: {set(p.stem for p in src_files) - set(order)}"
)


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--.*", "", text)
    return text


bad_code_pat = re.compile(r"\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)\b")
for p in src_files:
    code = strip_lean_comments(p.read_text(encoding="utf-8"))
    hits = bad_code_pat.findall(code)
    assert not hits, f"Disallowed token {hits} in code of {p.name}"

audit_decls = re.findall(r"^#print axioms (\S+)", (SRC / "PaperXAudit.lean").read_text(encoding="utf-8"), re.M)
log(f"INTEGRITY: {len(src_files)} Lean files, complete import closure from PaperXAudit.")
log(f"AUDIT DECLARATIONS: {len(audit_decls)} #print axioms checks; zero sorry/admit/axiom/unsafe/native_decide in code.")

# 2. Algebraic threshold identities and numerical sweeps
for n in range(1, 30):
    assert 3 * n * n >= 2 * n
    for m in range(0, 6):
        Q = 1 << m
        H = (3 * n + 1) * Q
        T_mixed = n * (n * H + 2 * n * Q) + 2
        T_simp = 3 * n * n * (n + 1) * Q + 2
        assert T_mixed == T_simp, (n, m, T_mixed, T_simp)
        assert n * H < T_mixed
        assert 2 * n * Q <= T_mixed
        assert n <= T_mixed
        t = 3 * n * n
        assert t * Q - 1 > n * (3 * n * Q - 2)
        assert t * Q - 1 - n * Q >= (t - 2 * n) * Q + n * (Q - 1)
        a = n * H + 2 * n * Q
        assert T_mixed - 1 > n * a

log("THRESHOLDS: Stacked (T=3n^2) and mixed (T=n(nH+2nQ)+2=3n^2(n+1)Q+2) identities & inequalities verified for 1<=n<=29, 0<=m<=5.")

# Verify fund lemma reserve bound across small sweeps
fund_checked = 0
for d in range(0, 4):
    Q = 1 << d
    for d1 in range(0, d + 1):
        w = 1 << d1
        v = 1 << (d - d1)
        assert w * v == Q
        for e in range(0, 3):
            R = 1 << e
            for N in range(0, 4):
                for c in range(0, 6):
                    reserve = Q * ((N + 1) * Q * R + c)
                    for M in range(0, 30):
                        if M <= c:
                            u, A = 0, 0
                        else:
                            u = N
                            while M > (u * v) * R + c:
                                u += 1
                            A = (u * v) * R + c - M
                        assert A * w <= reserve
                        assert M + A * w <= u * (Q * R) + c
                        if u > 0:
                            assert N <= u * v
                            assert (u * v) * R + c <= M + A
                        fund_checked += 1

log(f"FUND LEMMA: {fund_checked} parameter combinations verified (A*w <= reserve, M+A*w <= u*Q*R+c).")


# 3. Small graph checks: Intervals, ignore_one barrier, tensor slopes
def bfs_all_pairs(n: int, edges: list[tuple[int, int]]):
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dist: list[list[int | None]] = [[None] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[s][v] is None:
                    dist[s][v] = dist[s][u] + 1
                    q.append(v)
    diam = max(dist[u][v] for u in range(n) for v in range(n))
    return adj, dist, diam


def has_intervals(n: int, dist, D: int) -> bool:
    for x in range(n):
        for a in range(n):
            if dist[x][a] == D:
                for i in range(n):
                    if dist[x][i] + dist[i][a] != D:
                        return False
    return True


def verify_ignore_one_barrier(n: int, adj, dist, D: int):
    for x in range(n):
        for a in range(n):
            if dist[x][a] == D:
                for i in range(n):
                    if dist[x][i] + dist[i][a] > D:
                        E = D - dist[i][a] + 1
                        r = [max(D - dist[v][a], E - dist[v][i], 0) for v in range(n)]
                        w = [1 << rv for rv in r]
                        assert w[x] == 1
                        assert w[a] >= (1 << D)
                        for u in range(n):
                            for v in adj[u]:
                                if u == i:
                                    assert w[v] <= w[u], (u, v, w)
                                else:
                                    assert w[v] <= 2 * w[u], (u, v, w)
                        return (x, a, i)
    raise AssertionError("No outside vertex found")


def cart(n1: int, e1, n2: int, e2):
    n = n1 * n2
    edges = []
    for u in range(n1):
        for v1, v2 in e2:
            edges.append((u * n2 + v1, u * n2 + v2))
    for u1, u2 in e1:
        for v in range(n2):
            edges.append((u1 * n2 + v, u2 * n2 + v))
    return n, edges


def slope(n: int, dist, B: list[int]) -> int:
    return max(sum(B[y] * (1 << dist[x][y]) for y in range(n)) for x in range(n))


graphs = {
    "K1": (1, []),
    "P2": (2, [(0, 1)]),
    "P4": (4, [(0, 1), (1, 2), (2, 3)]),
    "K4": (4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
    "C4": (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
    "C5": (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
    "K13": (4, [(0, 1), (0, 2), (0, 3)]),
}

expected_iv = {"K1": True, "P2": True, "P4": True, "K4": False, "C4": True, "C5": False, "K13": False}
for name, (n, edges) in graphs.items():
    adj, dist, D = bfs_all_pairs(n, edges)
    iv = has_intervals(n, dist, D)
    assert iv == expected_iv[name], f"{name}: got {iv}"
    if not iv:
        x, a, i = verify_ignore_one_barrier(n, adj, dist, D)
        log(f"GRAPH {name}: D={D}, Intervals=False; ignore_one barrier verified for (x={x}, a={a}, i={i}).")
    else:
        log(f"GRAPH {name}: D={D}, Intervals=True.")

for g1, g2 in [("P2", "P4"), ("C4", "K4"), ("C4", "C5"), ("P2", "K13")]:
    n1, e1 = graphs[g1]
    n2, e2 = graphs[g2]
    _, d1, D1 = bfs_all_pairs(n1, e1)
    _, d2, D2 = bfs_all_pairs(n2, e2)
    np, ep = cart(n1, e1, n2, e2)
    _, dp, Dp = bfs_all_pairs(np, ep)
    assert Dp == D1 + D2
    assert has_intervals(np, dp, Dp) == (has_intervals(n1, d1, D1) and has_intervals(n2, d2, D2))
    B = [(u + 1) % 3 for u in range(n1)]
    E = [(v + 2) % 3 for v in range(n2)]
    BE = [B[u] * E[v] for u in range(n1) for v in range(n2)]
    assert slope(np, dp, BE) == slope(n1, d1, B) * slope(n2, d2, E)
    log(f"PRODUCT {g1} x {g2}: D={Dp}, Intervals={has_intervals(np, dp, Dp)}, tensor slope={slope(np, dp, BE)}={slope(n1, d1, B)}*{slope(n2, d2, E)}.")

log("PASS Paper X independent checks.")
