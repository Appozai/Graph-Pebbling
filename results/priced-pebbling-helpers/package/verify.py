"""Exact cost tables and independent finite legal-move controls."""
from functools import lru_cache
from itertools import product
from heapq import heappop,heappush
import signal
if not __debug__: raise SystemExit("Assertions required")
signal.alarm(600)
class _InfType:
    """Exact +infinity sentinel safe for arbitrarily large Python integers."""
    def __repr__(self): return "INF"
    def __eq__(self, other): return isinstance(other, _InfType)
    def __ne__(self, other): return not isinstance(other, _InfType)
    def __lt__(self, other): return False
    def __le__(self, other): return isinstance(other, _InfType)
    def __gt__(self, other): return not isinstance(other, _InfType)
    def __ge__(self, other): return True
    def __add__(self, other): return self
    def __radd__(self, other): return self
inf = _InfType()
def vec(u,n):
    return tuple(int(i==u) for i in range(n))
def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))
def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))
def box(a):
    return product(*(range(x+1) for x in a))
def network(n,edges):
    adj=[set() for _ in range(n)]
    for u,v in edges:
        assert 0<=u<n and 0<=v<n and u!=v
        adj[u].add(v)
        adj[v].add(u)
    return adj
def table(adj,H,price):
    n=len(H)
    assert len(price)==len(adj)==n and min(price)>=1 and min(price)<inf
    assert all(p==inf or type(p) is int for p in price)
    assert all(type(h) is int and h>=0 for h in H)
    zero=(0,)*n
    result={}
    def close(row,rate):
        queue=[]
        for i,t in enumerate(row):
            if t<inf: heappush(queue,(t,i))
        while queue:
            t,i=heappop(queue)
            if t!=row[i]: continue
            for j in adj[i]:
                new=2*t if rate is None else t+rate[i]
                if new<row[j]:
                    row[j]=new
                    heappush(queue,(new,j))
        return tuple(row)
    rate=close(list(price),None)
    assert max(rate)<inf
    result[zero]=rate
    for a in sorted(box(H),key=sum):
        if a==zero:continue
        row=[0 if vec(i,n)==a else inf for i in range(n)]
        for b in box(a):
            if b==zero or b==a:continue
            L,R=result[b],result[diff(a,b)]
            for i in range(n):
                for j in adj[i]:
                    row[j]=min(row[j],L[i]+R[i])
        result[a]=close(row,rate)
    # All lower inequalities, including the same-resource extensions.
    for i in range(n):
        assert rate[i]<=price[i]
        if H[i]:assert result[vec(i,n)][i]==0
    for a in result:
        for b in box(a):
            L,R=result[b],result[diff(a,b)]
            for i in range(n):
                for j in adj[i]:
                    assert result[a][j]<=L[i]+R[i]
    return result
def solve(T,H,D,truncate):
    n=len(H)
    zero=(0,)*n
    B=sum(H) if truncate else sum(D)
    answer=sum(max(0,t-B)*p for t,p in zip(D,T[zero]))
    v={a:int(0) if a==zero else inf for a in T}
    for i,d in enumerate(D):
        for _ in range(min(d,B)):
            v={a:min(v[b]+T[diff(a,b)][i] for b in box(a)) for a in T}
    return answer+min(v.values())
def legal(adj):
    @lru_cache(None)
    def win(C,D):
        if min(diff(C,D))>=0: return True
        for i,k in enumerate(C):
            if k>=2:
                for j in adj[i]:
                    nxt=list(C)
                    nxt[i]-=2
                    nxt[j]+=1
                    if win(tuple(nxt),D):return True
        return False
    return win
def test():
    count=0
    for edges in ([(0,1),(1,2)],[(0,1),(1,2),(2,0)]):
        adj=network(3,edges)
        win=legal(adj)
        for pr in product((1,3,inf),repeat=3):
            if min(pr)==inf:continue
            # A cheapest supplier can pay for any two units within two edges.
            limit=8*min(pr)
            purchases=sorted((sum(c*p for c,p in zip(w,pr) if c),w)
                for w in box(tuple(limit//p if p<inf else 0 for p in pr)))
            for H in box((2,1,1)):
                T=table(adj,H,pr)
                for D in box((2,2,2)):
                    if sum(D)>2:continue
                    opt=solve(T,H,D,True)
                    assert opt==solve(T,H,D,False)
                    bound=next(c for c,w in purchases if win(plus(H,w),D))
                    assert opt==bound
                    count+=1
        win.cache_clear()
    assert count==6240
    print(count,"priced requests matched legal play and untruncated optimization")
    adj=network(3,[(0,1),(1,2)])
    T=table(adj,(0,1,0),(3,inf,inf))
    assert solve(T,(0,1,0),(0,0,10**80),True)==12*10**80-6
    print("Binary request 10^80 verified")
    for d in (2,3,4):
        n=3*d-1
        adj=network(n,[(i,(i+1)%n) for i in range(n)])
        D=vec(d,n)
        A=set(range(n-d+1,n))
        B=set(range(d+1,n-d+1))
        win=legal(adj)
        for S in (set(),A,B,A|B):
            H=tuple(int(i in S) for i in range(n))
            opt=solve(table(adj,H,(1,)+(inf,)*(n-1)),H,D,True)
            assert opt==(2 if S==A|B else 2**d)
            for p in (opt-1,opt):
                if d<4 or p<=2:
                    assert win((p,)+H[1:],D)==(p==opt)
        win.cache_clear()
        print("Cycle",n,"four cost tables checked")
    for k in range(1,6):
        n=2*k+2
        layers=[[0]]+[[1+2*i,2+2*i] for i in range(k)]+[[n-1]]
        adj=network(n,[(a,b) for u,v in zip(layers,layers[1:]) for a in u for b in v])
        win=legal(adj)
        minimal=[]
        for mask in sorted(box((1,)*(2*k)),key=sum):
            C=(2,)+mask+(0,)
            if win(C,vec(n-1,n)) and not any(min(diff(mask,q))>=0 for q in minimal):
                minimal.append(mask)
        assert len(minimal)==2**k and all(sum(q)==k for q in minimal)
        win.cache_clear()
    print("All masks through five two-choice layers verified")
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
        'src/PaperL4.lean',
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

if __name__=="__main__":
    _assert_exact_pin_set()
    test()
