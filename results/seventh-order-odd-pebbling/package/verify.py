"""An integral certificate for a three-level routing policy."""
from __future__ import annotations
from collections import deque
from itertools import product
import signal
if not __debug__:
    raise SystemExit("Assertions are required")
signal.alarm(600)

# R, a, b, c, A, F, G. Measured in apex pairs before doubling.
def add(*rows):
    return tuple(map(sum,zip(*rows)))
def cost(r):
    R,a,b,c,A,F,G=r
    assert 2*a<=b and 2*b<=c and A>=F>=G
    return (2*(R-A),2*(R-a-F),2*(R-b-G),2*(R-c),2*R-c-G)
def pick(rs):
    def key(r):
        A,B,C,D,E=cost(r)
        return A,D,C,B,E
    return min(rs,key=key)
def base(s,t,i):
    # stock s on base, t occupied leaves, i output
    m=max(0,2*i-s)
    c=max(0,m-t)
    return (m+c,c//2,c,int(not i and s and t>0))
def splits(k,r):
    if k==1:
        yield (r,)
    else:
        for i in range(r+1):
            for rest in splits(k-1,r-i):
                yield (i,)+rest
def branch(fan):
    for stocks in product(*[list(product(range(2),range(z+1))) for z in fan]):
        for flag in range(2):
            rows=[]
            for j in range(3):
                v=min((add(*(base(s,t,i) for (s,t),i in zip(stocks,counts)))
                       for counts in splits(len(fan),max(0,2*j-flag))),key=lambda t:(t[0]-t[3],t[0]-t[2],t[0]-t[1]-t[3]))
                R,b,c,d=v
                h=0
                if not j and flag and d:
                    d-=1
                    h+=2
                rows.append((R,b//2,b,c,h+d,h+d,d+int(h>0)))
            yield sum(s+t for s,t in stocks)+flag,rows

def m3():
    for (ma,A),(mb,B),bit in product(branch([3,3,1]),branch([3,1]),range(2)):
        yield ma+mb+bit,add(A[0],B[0]),pick(add(A[i],B[2-bit-i]) for i in range(3-bit))


def chain(k):
    for bits in product(range(2),repeat=k+1):
        ls,c=bits[:2]
        def chain_need(x,end):
            for s in bits[end:1:-1]:
                x=2*x-s
            return x
        u=chain_need(1,k)
        R,b,C,_=base(c,ls,u)
        on=(R,b//2,b,C,0,0,0)
        A=F=G=0
        for j in range(1,4):
            price=base(c,ls,chain_need(1,j))[0]
            gain=2**j-price
            if j==1: G=max(gain,0)
            if j==2: F=max(G,gain)
            if j==3: A=max(F,gain if gain>=2 else 0)
        assert G<=1 and (F==G or F>=G+1)
        assert A==F or (A>=F+1 and A>=G+2)
        yield sum(bits),(0,0,0,0,A,F,G),on

def insert(table,d,row):
    if d in table:
        table[d]=tuple(map(max,table[d],row))
    else:
        table[d]=row
def summary(source):
    out={}
    for m,idle,on in source:
        s,t=cost(idle),cost(on)
        assert (t[0]-s[0])%2==0
        insert(out,(t[0]-s[0])//2,tuple(m+i for i in s+t))
    return out
def merge(U,T,top=False):
    out={}
    lim=[None]*3
    def lower(S):
        a={}
        assert 0<=min(S) and max(S)<=256
        for d in range(max(S),-1,-1):
            if d in S:
                row=S[d][:5]
                a[d]=tuple(map(max,a.get(d+1,row),row))
            else:
                a[d]=a[d+1]
        return a
    L,K=lower(U),lower(T)
    def put(k,j,on,off):
        assert on[0]-off[0]==2*k
        if top:
            lim[j]=list(map(max,lim[j] or on,on))
        else: insert(out,k,off+on)
    for X,Y,Z in ((U,U,K),(U,T,L)):
        for d,A in X.items():
            for f,B in Y.items():
                if X is Y and f<d: continue
                v=Z.get(max(d,f))
                if v is None: continue
                put(d+f,2,tuple(a+b+c for a,b,c in zip(A[5:],B[5:],v)),tuple(a+b+c for a,b,c in zip(A,B,v)))
    for X,Y,Z in ((U,L,K),(T,L,L)):
        for d,A in X.items():
            if d not in Y or d not in Z:continue
            B,C=Y[d],Z[d]
            put(d,1,tuple(a+b+c+int(not top) for a,b,c in zip(A[5:],B,C)),tuple(a+b+c+int(not top) for a,b,c in zip(A,B,C)))
    return lim if top else out

# Graph construction and literal replay adapted from the companion article
# Higher-Order Odd-Pebbling Counterexamples and Eccentricity-Three Growth.
def bfs_dists(adj: list[set[int]], src: int, banned: set[int] | None = None) -> list[int]:
    n = len(adj)
    dist = [-1] * n
    if banned and src in banned:
        return dist
    dist[src] = 0
    q = deque([src])
    while q:
        u = q.popleft()
        du = dist[u] + 1
        for v in adj[u]:
            if (banned and v in banned) or dist[v] != -1:
                continue
            dist[v] = du
            q.append(v)
    return dist


def is_true_twin_free(adj: list[set[int]]) -> bool:
    closed = [frozenset(adj[u] | {u}) for u in range(len(adj))]
    return len(set(closed)) == len(adj)


def sparse_k_subgraph(adj: list[set[int]], k: int = 3) -> list[list[int]]:
    """Extract a spanning subgraph H <= G as the union of k edge-disjoint BFS spanning forests."""
    n = len(adj)
    used: list[set[int]] = [set() for _ in range(n)]
    sub: list[list[int]] = [[] for _ in range(n)]
    for _ in range(k):
        vis = [False] * n
        for s in range(n):
            if vis[s]:
                continue
            vis[s] = True
            q = deque([s])
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if not vis[v] and v not in used[u]:
                        vis[v] = True
                        used[u].add(v)
                        used[v].add(u)
                        sub[u].append(v)
                        sub[v].append(u)
                        q.append(v)
    return sub


def is_3_connected_exact(adj: list[set[int]]) -> bool:
    """Certify kappa(G) >= 3 via a verified spanning subgraph H <= G and exact Tarjan
    articulation-point checks on H - u for every vertex u."""
    n = len(adj)
    if n < 4:
        return False
    sub = sparse_k_subgraph(adj, 3)
    for u in range(n):
        for v in sub[u]:
            assert v in adj[u], "Spanning subgraph contains non-edge!"
    for banned in range(n):
        start = 1 if banned == 0 else 0
        disc = [-1] * n
        low = [0] * n
        parent = [-1] * n
        disc[banned] = -2
        disc[start] = low[start] = 0
        t = 1
        root_children = 0
        stack = [(start, 0)]
        while stack:
            u, idx = stack[-1]
            nbrs = sub[u]
            if idx < len(nbrs):
                stack[-1] = (u, idx + 1)
                v = nbrs[idx]
                if v == banned:
                    continue
                if disc[v] == -1:
                    parent[v] = u
                    if u == start:
                        root_children += 1
                        if root_children > 1:
                            return False
                    disc[v] = low[v] = t
                    t += 1
                    stack.append((v, 0))
                elif v != parent[u]:
                    if disc[v] < low[u]:
                        low[u] = disc[v]
            else:
                stack.pop()
                p = parent[u]
                if p != -1:
                    if low[u] < low[p]:
                        low[p] = low[u]
                    if p != start and low[u] >= disc[p]:
                        return False
        if t != n - 1:
            return False
    return True


def edge_count(adj: list[set[int]]) -> int:
    return sum(len(ns) for ns in adj) // 2


def replay_moves(adj: list[set[int]], init: dict[int, int], moves: list[tuple[int, int]], root: int) -> int:
    B = dict(init)
    for u, v in moves:
        assert v in adj[u], f"Illegal non-edge move {u} -> {v}"
        assert B.get(u, 0) >= 2, f"Insufficient pebbles at {u}: {B.get(u, 0)}"
        B[u] -= 2
        B[v] = B.get(v, 0) + 1
    return B.get(root, 0)


# ---------------------------------------------------------------------------
# 3. Tree-layered clique-tower builder & exact increment calculator
# ---------------------------------------------------------------------------
def MT(j: int):
    if j == 3:
        return ((3, 3, 1), (3, 1)), ((1,),)
    M1, T1 = MT(j - 1)
    return (M1, M1, T1), (T1,)


def build_tower(children: tuple, s1: int = 3) -> tuple[list[set[int]], list[list[int]], list[int], int]:
    """Build exact adjacency list, layers, leaf-parent list, and apex x."""
    layers: list[list[int]] = [[0]]
    nxt = 1
    l1 = list(range(nxt, nxt + s1))
    nxt += s1
    layers.append(l1)

    parent_of: dict[int, int] = {}
    leaf_parts: list[list[int]] = []
    leaf_parents: list[int] = []

    def alloc(node, depth: int, par: int | None):
        nonlocal nxt
        while len(layers) <= depth:
            layers.append([])
        u = nxt
        nxt += 1
        layers[depth].append(u)
        if par is not None:
            parent_of[u] = par
        if isinstance(node, int):
            while len(layers) <= depth + 1:
                layers.append([])
            part = list(range(nxt, nxt + node))
            nxt += node
            layers[depth + 1].extend(part)
            leaf_parts.append(part)
            leaf_parents.append(u)
            for lv in part:
                parent_of[lv] = u
        else:
            for ch in node:
                alloc(ch, depth + 1, u)

    for ch in children:
        alloc(ch, 2, None)

    D = len(layers)
    x = nxt
    nxt += 1
    layers.append([x])

    adj: list[set[int]] = [set() for _ in range(nxt)]

    def add(u: int, v: int) -> None:
        adj[u].add(v)
        adj[v].add(u)

    for g in layers[1]:
        add(0, g)
        for u in layers[2]:
            add(g, u)

    # Cliques L_2 .. L_{D-2}
    for j in range(2, D - 1):
        lay = layers[j]
        for i in range(len(lay)):
            for k in range(i + 1, len(lay)):
                add(lay[i], lay[k])

    # Tree edges
    for u, p in parent_of.items():
        add(u, p)

    # Complete multipartite L_{D-1}
    leaves = layers[D - 1]
    part_id = {}
    for idx, part in enumerate(leaf_parts):
        for lv in part:
            part_id[lv] = idx
    for i in range(len(leaves)):
        u = leaves[i]
        pu = part_id[u]
        for j in range(i + 1, len(leaves)):
            v = leaves[j]
            if part_id[v] != pu:
                add(u, v)

    # Apex x to all of L_{D-1}
    for lv in leaves:
        add(x, lv)

    return adj, layers, leaf_parents, x


def compute_increments(children: tuple) -> tuple[list[int], int]:
    def inc_node(node):
        if isinstance(node, int):
            out = [1 + (1 if k + 1 < node else 2) for k in range(0, node, 2)]
            return out, 4
        arr: list[int] = []
        mv = 0
        for ch in node:
            ci, cm = inc_node(ch)
            arr.extend(ci)
            mv = cm
        arr.sort()
        out = [arr[k] + (arr[k + 1] if k + 1 < len(arr) else mv) for k in range(0, len(arr), 2)]
        return out, 2 * mv

    all_inc: list[int] = []
    mv = 0
    for ch in children:
        ci, cm = inc_node(ch)
        all_inc.extend(ci)
        mv = cm
    all_inc.sort()
    return all_inc, mv


def greedy_replay_on_tower(adj: list[set[int]], layers: list[list[int]], x: int, qx: int, target_k: int) -> tuple[int, int]:
    """Construct and verify a valid move sequence delivering >= target_k pebbles to v_0
    from qx * e_x + 1_{L_{D-1}} by greedy bottom-up lowest-cost increment pulls."""
    # Map each node in L_2..L_{D-2} to its children in the next layer (tree structure only).
    D = len(layers) - 1
    layer_of = {}
    for j, lay in enumerate(layers):
        for v in lay:
            layer_of[v] = j
    children_of: dict[int, list[int]] = {}
    for j in range(2, D - 1):
        for u in layers[j]:
            children_of[u] = sorted(v for v in adj[u] if layer_of[v] == j + 1)

    B = {x: qx}
    for lv in layers[D - 1]:
        B[lv] = 1
    moves: list[tuple[int, int]] = []

    def fire(u: int, v: int) -> None:
        assert v in adj[u] and B.get(u, 0) >= 2
        B[u] -= 2
        B[v] = B.get(v, 0) + 1
        moves.append((u, v))

    def pull_next_one(u: int) -> None:
        j = layer_of[u]
        if j == D - 2:
            need = 2 - B.get(u, 0)
            lvs_occ = [lv for lv in children_of[u] if B.get(lv, 0) >= 1]
            for idx in range(need):
                lv = lvs_occ[idx] if idx < len(lvs_occ) else children_of[u][0]
                cnt = 1 if idx < len(lvs_occ) else 2
                for _ in range(cnt):
                    fire(x, lv)
                fire(lv, u)
            return
        need = 2 - B.get(u, 0)
        for _ in range(need):
            best_ch = min(children_of[u], key=lambda ch: first_cost(ch))
            pull_next_one(best_ch)
            fire(best_ch, u)

    def first_cost(u: int) -> int:
        return node_stream(u)[0]

    def node_stream(u: int) -> list[int]:
        j = layer_of[u]
        if j == D - 2:
            lvs_occ = sum(1 for lv in children_of[u] if B.get(lv, 0) >= 1)
            need1 = 2 - B.get(u, 0)
            out = []
            rem = lvs_occ
            # Generate enough terms until exhausted (max 2*total needed <= 16)
            for step in range(max(1, (rem // 2) + 2)):
                need = need1 if step == 0 else 2
                c = min(need, rem) + 2 * max(0, need - rem)
                rem = max(0, rem - need)
                out.append(c)
            # append sentinel max-cost entries
            out.extend([4] * 4)
            return out
        arr: list[int] = []
        mv = 0
        for ch in children_of[u]:
            cs = node_stream(ch)
            arr.extend(cs)
            mv = max(mv, cs[-1])
        arr.sort()
        need1 = 2 - B.get(u, 0)
        out = []
        idx = 0
        while idx < len(arr):
            need = need1 if idx == 0 else 2
            seg = arr[idx : idx + need]
            while len(seg) < need:
                seg.append(mv)
            out.append(sum(seg))
            idx += need
            if len(out) >= 16:
                break
        out.append(2 * mv)
        return out

    # Deliver 2 * target_k pebbles into L_1[0], then fire target_k moves L_1[0] -> 0.
    g0 = layers[1][0]
    for _ in range(2 * target_k):
        best_u = min(layers[2], key=lambda u: first_cost(u))
        pull_next_one(best_u)
        fire(best_u, g0)
    for _ in range(target_k):
        fire(g0, 0)

    # Confirm via independent replay from scratch
    init = {x: qx}
    for lv in layers[D - 1]:
        init[lv] = 1
    got = replay_moves(adj, init, moves, 0)
    assert got == target_k, f"Expected {target_k}, got {got}"
    return len(moves), B[x]


# ---------------------------------------------------------------------------

def witness(rows):
    """Recompute the extremal comparison with actual stocks, without compression."""
    def join(children,bit,request):
        order=sorted(range(3), key=lambda i:cost(children[i][2])[0]-cost(children[i][1])[0])
        take=order[:request]
        return (bit+sum(t[0] for t in children),add(*(t[1] for t in children)),
                add(*(t[1+int(j in take)] for j,t in enumerate(children))))
    M=[rows[i] for i in [65463]+[65535]*3+[28020]*12+[65534]*15+[65404]]
    for k in range(3,7):
        chains=list(chain(k))
        def parent(i):
            bit=int(k==3 and i<2 or k==4 and i==0)
            ix=-1 if k==3 or (k==4 and i==0) else -2
            return join([M[2*i],M[2*i+1],chains[ix]],bit,2-bit)
        M=[parent(i) for i in range(len(M)//2)]
    assert len(M)==2
    m,_,route=join(M+[list(chain(7))[-2]],0,1)
    print("Direct witness for the fourth comparison",m,route)
    assert m+cost(route)[3]==815
    # Empty stock. Any minimal pair of
    # branches has the same first score by the distance lower bound.
    M=rows[0]
    for k in range(3,7):
        M=join([M,M,next(chain(k))],0,2)
    m,_,route=join([M,M,next(chain(7))],0,2)
    assert m==0 and cost(route)[0]==1024
    print("Direct witness for the first comparison",m,route)

def graph():
    m,t=MT(7)
    branches=(t,m,m)
    adj,layers,_,x=build_tower(branches)
    assert [len(L) for L in layers]==[1,3,3,7,15,31,63,95,191,383,1]
    assert len(adj)==793 and edge_count(adj)==99202 and is_true_twin_free(adj)
    assert min(map(len,adj))==3 and is_3_connected_exact(adj)
    a,b=bfs_dists(adj,0),bfs_dists(adj,x)
    assert all(a[v]==j and b[v]==10-j for j,L in enumerate(layers) for v in L)
    incs,mx=compute_increments(branches)
    assert mx==256 and incs==[144,144,208,208,240,240,248,248,252,252,254,254,255,255,255]
    assert sum(incs[:14])==3202
    lo=greedy_replay_on_tower(adj,layers,x,6403,6)
    hi=greedy_replay_on_tower(adj,layers,x,6404,7)
    assert hi[1]==0
    print("Graph, layers, distances, connectivity, distinct closed neighborhoods and increments verified")
    print("Legal deliveries of six and seven (moves, remaining apex stock)",lo,hi)
def _assert_exact_pin_set():
    import hashlib
    from pathlib import Path
    pkg = Path(__file__).resolve().parent
    manifest = pkg / "SOURCES.sha256"
    assert manifest.is_file(), f"Missing SOURCES.sha256 in {pkg}"
    required = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py", "src/PaperP2.lean"}
    required.update(p.relative_to(pkg).as_posix() for p in (pkg / "src").rglob("*.lean"))
    for rel in sorted(required):
        assert (pkg / rel).is_file(), f"Missing required package file: {rel}"
    pinned = {}
    for raw in manifest.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        assert len(parts) == 2, f"Malformed SOURCES.sha256 line: {line!r}"
        digest, rel = parts[0], parts[1].lstrip("*").removeprefix("./")
        assert rel not in pinned, f"Duplicate pin in SOURCES.sha256: {rel}"
        pinned[rel] = digest
    assert set(pinned) == required, (
        f"SOURCES.sha256 inventory mismatch: unpinned={sorted(required - set(pinned))}, "
        f"extra={sorted(set(pinned) - required)}"
    )
    for rel, expected in sorted(pinned.items()):
        actual = hashlib.sha256((pkg / rel).read_bytes()).hexdigest()
        assert actual == expected, f"Hash mismatch for {rel}"


if __name__=='__main__':
    _assert_exact_pin_set()
    graph()
    assert all(2*base(0,0,y)[0]==8*y for y in range(65))
    rows=list(m3())
    assert len(rows)==65536
    witness(rows)
    U=summary(rows)
    del rows
    for k in range(3,8):
        T=summary(chain(k))
        print("Height, branching states, chain states",k,len(U),len(T))
        assert len(U)==2**(k+1)-1 and len(T)==3*2**(k-2)
        if k<7: U=merge(U,T)
        else:
            _,one,two=merge(U,T,True)
            print("One and two arrivals, before rounding allowance",one,two)
            assert one==[694,696,727,815,711] and two==[1024,1001,1015,982,983]
            for r,limit in ((one,815),(two,1024)):
                r[-1]+=3
                assert max(r)==limit
            print("Certified maxima",max(one),max(two))
