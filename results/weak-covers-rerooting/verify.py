"""Small independent legal-move checks for rooted and ordinary covers."""
from __future__ import annotations

from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys


def boards(n, m):
    if n == 1:
        yield (m,)
        return
    for x in range(m + 1):
        for tail in boards(n - 1, m - x):
            yield (x,) + tail


def graph(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def connected(g, skip=-1):
    seen = {next(v for v in range(len(g)) if v != skip)}
    work = list(seen)
    while work:
        for x in g[work.pop()]:
            if x != skip and x not in seen:
                work.append(x)
                seen.add(x)
    return len(seen) == len(g) - int(skip >= 0)


def expand(g, widths, clique=False):
    labels = [v for v, n in enumerate(widths) for _ in range(n)]
    return graph(len(labels), ((i, j) for i, j in combinations(range(len(labels)), 2)
                               if labels[i] in g[labels[j]]
                               or (clique and labels[i] == labels[j])))


def solver(g, root, demand=1):
    @lru_cache(maxsize=None)
    def reach(c):
        if c[root] >= demand:
            return True
        for i, x in enumerate(c):
            if x < 2:
                continue
            for j in g[i]:
                b = list(c)
                b[i] -= 2
                b[j] += 1
                if reach(tuple(b)):
                    return True
        return False
    return reach


def exact(g, r, t, threshold):
    f = solver(g, r, t)
    assert any(not f(c) for c in boards(len(g), threshold - 1))
    assert all(f(c) for c in boards(len(g), threshold))
    f.cache_clear()


def trees():
    count = checks = paths = 0
    for n in range(1, 5):
        for parent in product(*(range(j) for j in range(1, n))):
            count += 1
            g = graph(n, enumerate(parent, 1))
            h, d = [0]*n, [0]*n
            for j in reversed(range(1, n)):
                v = parent[j-1]
                h[v] = max(h[v], h[j]+1)
            for j in range(1,n):
                d[j] = d[parent[j-1]]+1
            w = [1] + [2**a for a in h[1:]]
            cover = expand(g, w)
            for t in (1, 2):
                m = len(cover) + (t-1)*2**h[0]
                exact(g, 0, t, m)
                checks += 1
                if m <= 10:
                    exact(cover, 0, t, m)
                    checks += 1
            for target in range(1,n):
                if d[target] == h[0]:
                    f = solver(g, target)
                    assert any(c[0] == 2**h[0]-1 and not f(c)
                               for c in boards(n,len(cover)-1))
                    f.cache_clear()
                    paths += 1
    print(f"Tree encodings {count}, exact rooted thresholds {checks}, farthest paths {paths}")


def covers():
    count = checks = changed = 0
    for n in (3, 4):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            g = graph(n, (e for i, e in enumerate(edges) if (mask >> i) & 1))
            if not connected(g):
                continue
            count += 1
            sizes = [1+int(not connected(g, v)) for v in range(n)]
            up = expand(g, sizes, True)
            assert all(connected(up,v) for v in range(len(up)))
            changed += int(len(up) > n)
            for r, size in enumerate(sizes):
                f = solver(g,r)
                p = n
                while any(not f(c) for c in boards(n,p)):
                    p += 1
                f.cache_clear()
                for i in range(size):
                    exact(up, sum(sizes[:r])+i, 1, p+size-1)
                    checks += 1
    print(f"Connected labelled graphs {count}, with cuts {changed}, upstairs roots {checks}")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O to enable all checks")
    base = Path(__file__).resolve().parent
    lean_files = sorted((base / "lean").glob("*.lean"))
    assert len(lean_files) == 6, f"Expected 6 .lean files, got {len(lean_files)}"
    trees()
    covers()
    print("PASS")
