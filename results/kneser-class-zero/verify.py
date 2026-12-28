"""Independent Python verification of K(9,4) parameters, Kneser ranges, and barrier arithmetic."""
from collections import deque
from itertools import combinations
from math import comb

lines: list[str] = []


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)
    lines.append(f"PASS: {msg}")


# 1. Exact K(9,4) graph parameters
verts = list(combinations(range(9), 4))
masks = [sum(1 << i for i in s) for s in verts]
check(len(verts) == 126, f"K(9,4) order = {len(verts)} = C(9,4)")
check(len(set(masks)) == 126, "All 126 bitmasks distinct")

adj: list[list[int]] = [[] for _ in range(126)]
for i in range(126):
    mi = masks[i]
    for j in range(i + 1, 126):
        if (mi & masks[j]) == 0:
            adj[i].append(j)
            adj[j].append(i)

degrees = {len(ns) for ns in adj}
edge_count = sum(len(ns) for ns in adj) // 2
check(degrees == {5}, f"K(9,4) is regular of degree {degrees} = C(5,1)")
check(edge_count == 315, f"K(9,4) edge count = {edge_count}")

# BFS distances from vertex 0 (and check max distance = diameter by vertex-transitivity)
dist = [-1] * 126
dist[0] = 0
q = deque([0])
while q:
    u = q.popleft()
    for v in adj[u]:
        if dist[v] == -1:
            dist[v] = dist[u] + 1
            q.append(v)
hist = {d: dist.count(d) for d in sorted(set(dist))}
check(all(d >= 0 for d in dist) and max(dist) == 4, f"K(9,4) connected, eccentricity(0) = diameter = 4, shells = {hist}")

# Verify root-view decomposition counts from vertex 0: 1 root + 5 gates + 20 X + 40 Y + 60 Z
r_mask = masks[0]
c_counts = {k: sum(1 for m in masks if bin(m & r_mask).count("1") == k) for k in range(5)}
check(c_counts == {4: 1, 0: 5, 3: 20, 1: 40, 2: 60}, f"Overlap shell sizes with root = {c_counts}")


# Verify rank table r(k) for K_4 subgraphs on 4 vertices (64 edge subsets)
def max_forest_edges(edge_bits: int, edges: list[tuple[int, int]]) -> int:
    parent = list(range(4))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    rank = 0
    for idx, (u, v) in enumerate(edges):
        if (edge_bits >> idx) & 1:
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[ru] = rv
                rank += 1
    return rank


k4_edges = list(combinations(range(4), 2))
min_rank_by_k: dict[int, int] = {}
for bits in range(64):
    k = bin(bits).count("1")
    rk = max_forest_edges(bits, k4_edges)
    min_rank_by_k[k] = min(min_rank_by_k.get(k, 99), rk)
expected_rk = {0: 0, 1: 1, 2: 2, 3: 2, 4: 3, 5: 3, 6: 3}
check(min_rank_by_k == expected_rk, f"K4 minimum forest rank table = {min_rank_by_k}")

# Verify linear inequalities of section 3 for all 1 <= s <= 6
for s in range(1, 7):
    r = expected_rk[s]
    check(s <= 2 * r and 2 * s + 3 <= 5 * r and 3 * s + 5 <= 8 * r, f"Rank line at s={s}, r={r}")

# 2. Verify K(2k+s, k) radius-3 range 5k <= 2n+1 and binomial/quadratic ranges
for s in range(1, 8):
    for k in range(1, 2 * s + 5):
        n = 2 * k + s
        diam_exact = (k - 1 + s - 1) // s + 1
        rad3 = 5 * k <= 2 * n + 1
        check(rad3 == (diam_exact <= 3), f"K({n},{k}): (5k<=2n+1)={rad3} <=> diam={diam_exact}<=3")

# Verify binomial condition 4*C(M,s) <= C(M+s,s) on quadratic range 1 <= k <= s^2 + s - 1
quad_checked = 0
for s in range(3, 16):
    for k in range(1, s * s + s):
        M = max(0, k - s + 1) // 2
        check(4 * comb(M, s) <= comb(M + s, s), f"s={s}, k={k}, M={M}: 4*C(M,s)<=C(M+s,s)")
        quad_checked += 1
check(quad_checked > 0, f"Verified quadratic => binomial for {quad_checked} pairs (3<=s<=15, 1<=k<=s^2+s-1)")

# Check sharp boundary of binomial inequality for small s
binom_max_k = {}
for s in range(3, 11):
    k = 1
    while True:
        M = max(0, k - s + 1) // 2
        if 4 * comb(M, s) <= comb(M + s, s):
            binom_max_k[s] = k
            k += 1
        else:
            break
lines.append(f"INFO: max k with 4*C(M,s)<=C(M+s,s) for s=3..10: {binom_max_k}")

# 3. Verify 4*C(k+s, s) <= C(2k+s, k) for 3 <= s <= k <= 25
deg_checked = 0
for s in range(3, 26):
    for k in range(s, 26):
        check(4 * comb(k + s, s) <= comb(2 * k + s, k), f"4*C({k+s},{s}) <= C({2*k+s},{k})")
        deg_checked += 1
check(deg_checked > 0, f"Verified quarter-order degree bound for {deg_checked} pairs (3<=s<=k<=25)")

# 4. Verify WeakCert and GateRow certificate barrier arithmetic
for d in range(3, 12):
    check(d < 2 ** (d - 1), f"Q_{d}: WeakCert gap = {2**(d-1) - d} > 0")
for d in range(5, 12):
    check(d + 1 < 2 ** (d - 2), f"Q_{d}: GateRow gap = {2**(d-2) - d - 1} > 0")
for k in range(4, 12):
    check(k + 1 < 2 ** (k - 1), f"Odd graph K({2*k+1},{k}): WeakCert gap = {2**(k-1) - (k+1)} > 0")
for k in range(5, 12):
    check(k + 2 < 2 ** (k - 2), f"Odd graph K({2*k+1},{k}): GateRow gap = {2**(k-2) - (k+2)} > 0")

# K(7,3) exact constant-sum obstruction: deg=4, two gates with overlap 2, two with overlap 1 => 2*2+2*1=6 < 8
g73 = list(combinations(range(7), 3))
r73 = g73[0]
v73 = next(x for x in g73 if len(set(x) & set(r73)) == 1)
gates73 = [g for g in g73 if len(set(g) & set(r73)) == 0]
ovs = sorted(len(set(g) & set(v73)) for g in gates73)
check(ovs == [1, 1, 2, 2], f"K(7,3) gate overlaps with |v∩r|=1: {ovs}, coeff sum = {sum(2 if b==2 else 1 for b in ovs)} < 8")

# Spot-check sparse Kneser barrier: C(k+s, s) < 2^(2*((k//2)//s) - 1)
sparse_hits = []
for s in range(1, 6):
    for k in range(2 * s, 250):
        q = (k // 2) // s
        if comb(k + s, s) < 2 ** (2 * q - 1):
            sparse_hits.append((s, k, 2 * q - 1))
            break
lines.append(f"INFO: first k >= 2s where WeakCert fails on K(2k+s,k): {sparse_hits}")

print("\n".join(lines))
print(f"\nPASS Paper J independent checks ({len(lines)} lines).")
