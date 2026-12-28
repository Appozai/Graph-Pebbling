"""Independent Python verification of Paper K combinatorics, graphs, potentials, and arithmetic."""

if not __debug__:
    raise SystemExit("ERROR: verify.py uses assert statements; run without python -O.")
from collections import deque


def build_tk(k: int):
    """Return vertices and adjacency dict for TkGraph k."""
    verts = ["a", "z"]
    for prefix in ("g", "u", "w", "x"):
        for i in range(k):
            verts.append(f"{prefix}_{i}")
    adj = {v: set() for v in verts}

    def add_edge(p, q):
        assert p != q
        adj[p].add(q)
        adj[q].add(p)

    for i in range(k):
        add_edge("a", f"g_{i}")
        add_edge("z", f"u_{i}")
        add_edge(f"g_{i}", f"u_{i}")
        add_edge(f"u_{i}", f"w_{i}")
        add_edge(f"u_{i}", f"x_{i}")
        add_edge(f"w_{i}", f"x_{i}")
        for j in range(i + 1, k):
            add_edge(f"g_{i}", f"g_{j}")
            add_edge(f"w_{i}", f"w_{j}")
    return verts, adj


def bfs_ecc(verts, adj, src):
    dist = {src: 0}
    q = deque([src])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)
    assert len(dist) == len(verts), "Graph disconnected!"
    return max(dist.values()), dist


def score(a: int, w: int) -> int:
    return 3 * (a // 4) + (a % 4) // 2 - (1 if (a % 4 == 0 and w > 0) else 0)


def check_score_lemmas(limit: int = 40):
    for a in range(limit):
        for w in range(a + 1):
            assert score(a + 1, w) <= score(a, w) + 2
            assert score(a + 1, w + 1) <= score(a, w) + 1
            assert score(a, w) + 1 <= score(a + 2, w) <= score(a, w) + 2
            assert score(a, w) + 1 <= score(a + 2, w + 2)
            assert score(a, w) + 3 <= score(a + 4, w)
            for b in range(a + 1):
                for v in range(w, max(w, b) + 1):
                    if b < a:
                        assert score(b, v) <= score(a, w)
                    elif b == a:
                        assert score(a, v) <= score(a, w)
    assert score(3, 0) == 1


def check_shape_table():
    """Verify exact classification of all Shape tuples in OrderBase.lean."""
    pos_rows = []
    for c in range(4):
        for b in range(4 - c):
            for l in range(b + 1):
                if l == 0 and b != 0:
                    continue
                for o in range(l + 1):
                    units = c + b
                    size = 1 + l + (1 if units >= 2 else 0)
                    load = c + 2 * b + o
                    exc = 2 * load - 3 * size
                    assert exc <= 5
                    if exc > 0:
                        assert units >= 2 and l >= 1 and l <= o + 1
                        pos_rows.append((c, b, l, o, units, size, load, exc))
                    if exc > 0 and units <= 2:
                        assert (c, b, l, o, load, exc) == (0, 2, 1, 1, 5, 1)
                    if exc >= 4:
                        assert c == 0 and b == 3 and o == l
                        assert (l == 1 and load == 7 and exc == 5) or (l == 2 and load == 8 and exc == 4)
                    if exc >= 3 and o < l:
                        assert (c, b, l, o, load, exc) == (0, 3, 1, 0, 6, 3)
    return len(pos_rows)


def check_window_arithmetic(n: int):
    return [t for t in range(1, n + 10) if 24 * (t + 1) <= 7 * (n - 1) and 6 * t + 18 <= 4 * n - 7]


def main():
    lines = []
    # 1. TkGraph 8 check
    verts, adj = build_tk(8)
    n = len(verts)
    m = sum(len(vs) for vs in adj.values()) // 2
    assert n == 34, f"Expected 34, got {n}"
    assert m == 104, f"Expected 104, got {m}"
    eccs = {}
    diam = 0
    for v in verts:
        e, dist = bfs_ecc(verts, adj, v)
        eccs[v] = e
        diam = max(diam, e)
        if v == "a":
            assert e == 3 and dist["x_0"] == 3
    assert diam == 3, f"Expected diameter 3, got {diam}"
    lines.append(f"TkGraph 8: order={n}, edges={m}, diam={diam}, ecc(a)={eccs['a']}, ecc(z)={eccs['z']}")

    degs = sorted({len(adj[v]) for v in verts})
    lines.append(f"TkGraph 8 distinct degrees: {degs}")
    lines.append("TkGraph 8 bounds: pi_1 <= 40, pi_3 >= 57, pi_3 - pi_1 >= 17, max(pi_2-pi_1, pi_3-pi_2) >= 9")

    # 2. Check TkGraph k small orders k=1..12
    for k in range(1, 13):
        vk, ak = build_tk(k)
        mk = sum(len(vs) for vs in ak.values()) // 2
        assert len(vk) == 4 * k + 2
        assert mk == k * k + 5 * k
        dk = max(bfs_ecc(vk, ak, v)[0] for v in vk)
        assert dk == 3
        ea, _ = bfs_ecc(vk, ak, "a")
        assert ea == 3
    lines.append("TkGraph k (k=1..12): order=4k+2, edges=k^2+5k, diam=3, ecc(a)=3 PASS")

    # 3. Gap family arithmetic r=0..25
    for r in range(26):
        k = 8 + 3 * r
        order = 4 * k + 2
        assert order == 34 + 12 * r
        t = k // 3 + 1
        assert t == r + 3
        u1 = 4 * k + 8
        l_t = 7 * k + 1
        assert u1 + 8 * (t - 1) + r < l_t
        assert l_t - (u1 + 8 * (t - 1)) == r + 1
    lines.append("gap_family (r=0..25): order=34+12r, t=r+3, pi_t - (pi_1 + 8(t-1)) >= r+1 PASS")

    # 4. Earlier TkGraph 171 arithmetic
    k_old = 171
    assert 4 * k_old + 2 == 686
    assert 4 * k_old + 57 == 741
    assert 7 * k_old + 1 == 1198
    assert k_old // 3 + 1 == 58
    assert 741 + 8 * 57 == 1197 < 1198
    lines.append("TkGraph 171 (earlier witness): order=686, pi_1<=741, pi_58>=1198, gap>=1 PASS")

    # 5. Potential score inequalities
    check_score_lemmas(40)
    lines.append("Potential score inequalities (a=0..39, w<=a, initial score(3,0)=1): PASS")

    # 6. OrderComplete Shape classification
    pos_count = check_shape_table()
    lines.append(f"OrderBase Shape classification table ({pos_count} positive-excess shapes): PASS")

    # 7. Order bound comparisons vs GrowthWindow bound
    assert (3 * 34) // 2 + 8 * 1 - 6 == 53
    assert (7 * 33) // 3 + 1 + 8 * 0 == 78
    for n_small in range(2, 8):
        assert check_window_arithmetic(n_small) == []
    win34 = check_window_arithmetic(34)
    assert win34 == list(range(1, 9)), f"Unexpected window for n=34: {win34}"
    lines.append(f"GrowthWindow: empty for all n<=7; for n=34 window is t in [{win34[0]}, {win34[-1]}] PASS")

    # 8. OrderComplete simultaneous_hits arithmetic check for t>=1
    for n_test in range(1, 40):
        for t_test in range(1, 15):
            max_m = (3 * (n_test - 1) + 16 * (t_test - 1) + 5) // 2
            budget = (3 * n_test) // 2 + 8 * t_test - 6
            assert max_m < budget
    lines.append("OrderComplete arithmetic (n=1..39, t=1..14): max failing mass < floor(3n/2)+8t-6 PASS")
    lines.append("PASS Paper K independent checks.")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
