"""Independent structural and witness audit for Paper W.

Checks (without invoking Lean):
  1. lean/ contains 382 .lean files with zero missing imports and strict DAG acyclicity.
  2. Transitive import closures for SevenGoalAudit (381), SevenReadback (382),
     ZeroLoss (52), SmallPrism (58), and PrismComplete (67).
  3. Zero forbidden proof-escape tokens in Lean code (comments and strings stripped).
  4. Graph invariants AND exact computational search for both Proposition 4 (SixLaw failure)
     witnesses of orders 12 and 13: order, edge count, 2-vertex-connectivity, ecc(0) = 3,
     mass, pair count = 6, even count = 5, exhaustive forward search confirming two-pebble
     delivery is impossible (168,420 and 661,564 reachable boards), and exact rooted price
     pi(G, 0) = n (no losing board of mass n; losing board of mass n-1 exists).
"""
from __future__ import annotations

if not __debug__:
    raise SystemExit("ERROR: verify.py uses assert statements; run without python -O.")

import re
from collections import Counter, deque
from pathlib import Path

BASE = Path(__file__).resolve().parent
SRC = BASE / "lean"

FORBIDDEN_RE = re.compile(
    r"\b("
    r"sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|"
    r"trustCompiler|leanTrustCompiler|extern|run_tac|run_elab|"
    r"addDecl|addAndCompile|ofReduceBool|ofReduceNat"
    r")\b|debug\.skipKernel"
)
IMPORT_RE = re.compile(r"^(?:public\s+)?import\s+([A-Za-z_][A-Za-z0-9_]*)", re.M)

EXPECTED_CLOSURES = {
    "SevenGoalAudit": 381,
    "SevenReadback": 382,
    "ZeroLoss": 52,
    "SmallPrism": 58,
    "PrismComplete": 67,
}


def strip_lean_comments_and_strings(text: str) -> list[tuple[int, str]]:
    n = len(text)
    i = 0
    depth = 0
    in_str = False
    out = []
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
        elif in_str:
            if ch == "\\" and nxt:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append(" ")
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
                continue
            if ch == "/" and nxt == "-":
                depth = 1
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_str = True
                out.append(" ")
                i += 1
                continue
            out.append(ch)
            i += 1
    return list(enumerate("".join(out).splitlines(), 1))


def check_sixlaw_witness(
    name: str,
    n: int,
    edges: list[tuple[int, int]],
    board: list[int],
    expected_reachable: int,
) -> None:
    adj: list[set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < v < n
        adj[u].add(v)
        adj[v].add(u)
    assert len(board) == n
    assert board[0] == 0
    assert sum(b // 2 for b in board) == 6
    assert sum(1 for b in board if b % 2 == 0) == 5
    # Check 2-vertex-connectivity
    for rem in range(n):
        start = 1 if rem == 0 else 0
        seen = {start}
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v != rem and v not in seen:
                    seen.add(v)
                    q.append(v)
        assert len(seen) == n - 1, f"{name}: cut vertex {rem}"
    # Check ecc(0) == 3
    dist = [-1] * n
    dist[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                q.append(v)
    assert min(dist) == 0 and max(dist) == 3

    # Exact forward search over all reachable boards from `board`:
    # verify 1 pebble is deliverable, 2 pebbles are NOT deliverable, and exact state count.
    nbrs = [sorted(s) for s in adj]
    start_cfg = tuple(board)
    visited = {start_cfg}
    stack = [start_cfg]
    best = start_cfg[0]
    while stack:
        c = stack.pop()
        if c[0] > best:
            best = c[0]
        assert best < 2, f"{name}: unexpectedly delivered 2 pebbles"
        for u in range(1, n):
            if c[u] >= 2:
                for v in nbrs[u]:
                    nxt = list(c)
                    nxt[u] -= 2
                    nxt[v] += 1
                    t = tuple(nxt)
                    if t not in visited:
                        visited.add(t)
                        stack.append(t)
    assert best == 1, f"{name}: expected max delivery 1, got {best}"
    assert len(visited) == expected_reachable, (
        f"{name}: expected {expected_reachable} reachable boards, got {len(visited)}"
    )

    # Exact rooted price check: confirm pi(G, 0) = n.
    # Trivially (0, 1, 1, ..., 1) of mass n-1 has no legal moves and fails root 0, so pi(G, 0) >= n.
    # Exhaustively search for any losing board of mass n (growing losing sub-boards monotonically).
    los: dict[tuple[int, ...], bool] = {}

    def loses(c: tuple[int, ...]) -> bool:
        res = los.get(c)
        if res is not None:
            return res
        if c[0] > 0:
            los[c] = False
            return False
        los[c] = True
        for u in range(1, n):
            if c[u] >= 2:
                for v in nbrs[u]:
                    nxt = list(c)
                    nxt[u] -= 2
                    nxt[v] += 1
                    if not loses(tuple(nxt)):
                        los[c] = False
                        return False
        return True

    order = sorted(range(1, n), key=lambda v: -dist[v])
    suffix_caps = [0] * (n)
    for idx in range(n - 2, -1, -1):
        suffix_caps[idx] = suffix_caps[idx + 1] + (1 << dist[order[idx]]) - 1

    def has_loser(idx: int, left: int, c: tuple[int, ...]) -> bool:
        if left == 0:
            return True
        if idx == n - 1:
            return False
        v = order[idx]
        rest = suffix_caps[idx + 1]
        hi = min((1 << dist[v]) - 1, left)
        for k in range(hi, -1, -1):
            if left - k > rest:
                break
            nxt = list(c)
            nxt[v] = k
            t = tuple(nxt)
            if loses(t) and has_loser(idx + 1, left - k, t):
                return True
        return False

    assert loses((0,) + (1,) * (n - 1)), f"{name}: mass n-1 trivial board should lose"
    assert not has_loser(0, n, (0,) * n), f"{name}: found losing board of mass {n}"

    print(
        f"OK   {name}: n={n}, |E|={len(edges)}, 2-connected, ecc(0)=3, "
        f"|C|={sum(board)}, pairs=6, even=5, reachable={len(visited)}, "
        f"delivers_2=False, pi(G,0)={n}"
    )


def main() -> int:
    lean_files = sorted(SRC.glob("*.lean"))
    assert len(lean_files) == 382, f"Expected 382 .lean files, got {len(lean_files)}"
    all_items = sorted(p.name for p in SRC.iterdir())
    assert all_items == [p.name for p in lean_files], "Unexpected non-.lean file in lean/"
    mods = {p.stem for p in lean_files}

    deps: dict[str, list[str]] = {}
    line_total = 0
    for p in lean_files:
        text = p.read_text(encoding="utf-8")
        line_total += len(text.splitlines())
        imps = IMPORT_RE.findall(text)
        missing = [d for d in imps if d not in mods]
        assert not missing, f"Missing imports in {p.name}: {missing}"
        deps[p.stem] = imps

    color: dict[str, int] = {m: 0 for m in mods}

    def dfs(u: str) -> None:
        color[u] = 1
        for v in deps[u]:
            assert color[v] != 1, f"Import cycle at {u} -> {v}"
            if color[v] == 0:
                dfs(v)
        color[u] = 2

    for m in sorted(mods):
        if color[m] == 0:
            dfs(m)

    edge_count = sum(len(v) for v in deps.values())
    print(
        f"OK   import DAG: {len(deps)} nodes, {edge_count} directed edges, "
        f"0 missing, 0 cycles ({line_total} lines)"
    )

    def closure_of(root: str) -> set[str]:
        seen: set[str] = set()
        stack = [root]
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            stack.extend(deps[u])
        return seen

    for target, expected in EXPECTED_CLOSURES.items():
        got = closure_of(target)
        assert len(got) == expected, f"Closure {target}: got {len(got)}, expected {expected}"
        print(f"OK   closure {target}: {len(got)} modules")

    for p in lean_files:
        text = p.read_text(encoding="utf-8")
        for ln, code_line in strip_lean_comments_and_strings(text):
            m = FORBIDDEN_RE.search(code_line)
            assert m is None, f"Forbidden token {m.group(0)} in {p.name}:{ln}"
    print("OK   token scan: 0 forbidden tokens in Lean code")

    audit_counts = Counter()
    for target in ("SevenGoalAudit", "SevenReadback"):
        txt = (SRC / f"{target}.lean").read_text(encoding="utf-8")
        audit_counts[target] = len(re.findall(r"^#print axioms\s+", txt, re.M))
    print(
        f"OK   axiom print directives: SevenGoalAudit={audit_counts['SevenGoalAudit']}, "
        f"SevenReadback={audit_counts['SevenReadback']}"
    )

    # Proposition 4 SixLaw counterexample graph invariants (n=12 and n=13)
    check_sixlaw_witness(
        "SixLaw n=12",
        12,
        [
            (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 7), (1, 8), (1, 9),
            (2, 3), (2, 7), (2, 8), (2, 9), (3, 4), (3, 5), (3, 7), (3, 8),
            (3, 9), (3, 10), (4, 5), (4, 11), (5, 6), (5, 11), (6, 10),
            (7, 8), (7, 9), (7, 10), (7, 11), (8, 9), (8, 10), (8, 11),
            (9, 10), (9, 11), (10, 11),
        ],
        [0, 7, 7, 0, 0, 0, 0, 1, 1, 1, 1, 1],
        expected_reachable=168420,
    )
    check_sixlaw_witness(
        "SixLaw n=13",
        13,
        [
            (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 9), (1, 10),
            (2, 3), (2, 4), (2, 5), (2, 9), (2, 10), (3, 4), (3, 5), (3, 9),
            (3, 10), (3, 11), (4, 5), (5, 6), (5, 8), (5, 9), (5, 11), (6, 7),
            (6, 12), (7, 8), (7, 11), (8, 9), (8, 10), (8, 11), (8, 12),
            (9, 10), (10, 11), (10, 12), (11, 12),
        ],
        [0, 5, 5, 3, 3, 0, 0, 0, 0, 1, 1, 1, 1],
        expected_reachable=661564,
    )
    print("PASS Paper W independent checks.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
