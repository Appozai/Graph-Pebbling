"""Separate arithmetic and graph check for the 340-vertex graph in main.tex."""
from collections import deque
from itertools import combinations
import resource, signal
signal.alarm(120)
if not __debug__:
    raise SystemExit("ERROR: verify.py uses assert statements; run without python -O.")
K = 2**60
q = (1,1,1,1,4)
A = '012 013 023 123 124 034'.split()
B = '012 013 023 123 014 024 134 234'.split()
T = [set(map(int,t)) for t in A+B]
I = range(5)
J = range(14)
assert {tuple(sorted(t)) for t in T} == set(combinations(I,3))
assert [sum(1<<i for i in t) for t in T] == [7,11,13,14,22,25,7,11,13,14,19,21,26,28]
adj = {}
def edge(x,y):
    assert x!=y and y not in adj.get(x,())
    adj.setdefault(x,set()).add(y)
    adj.setdefault(y,set()).add(x)
def clique(s):
    for x,y in combinations(s,2): edge(x,y)
for i in I:
    for l in range(59): edge((i,l),(i,l+1))
    edge((i,24),('s',i))
    edge(('s',i),('h',i))
clique([('h',i) for i in I])
for j,t in enumerate(T):
    for i in t: edge((i,59),('g',j))
    edge(('g',j),('m',j))
    edge(('m',j),('d',int(j>=6)))
for a in 'gm': clique([(a,j) for j in J])
edges = [(x,y) for x in adj for y in adj[x]]
assert len(adj)==340
low = {(i,l) for i in I for l in range(24)}
high = set(adj)-low
def bfs(x):
    d = {x:0}
    pending = deque([x])
    while pending:
        u = pending.popleft()
        for v in adj[u]:
            if v not in d:
                d[v]=d[u]+1
                pending.append(v)
    assert set(d)==set(adj)
    return d
dist = {x:bfs(x) for x in adj}
diam = max(max(d.values()) for d in dist.values())
high_diam = max(dist[x][y] for x in high for y in high)
pivot = max(dist[(i,24)][y] for i in I for y in adj)
low_pivot = max(dist[(i,24)][y] for i in I for y in low)
assert high_diam <=46 and pivot<=38 and low_pivot<=29
print(len(adj),'vertices',len(edges)//2,'edges',len(adj)**2,'ordered distances')
print('diameter, max high-high distance, pivot radius, pivot to low:',diam,high_diam,pivot,low_pivot)
assert 388*2**55 >= (2*2**24+340)*2**38
assert 388*2**55-340*2**47 >= 12*K+2**56 >= (2*2**33+340)*2**29
assert 12*K+2**56 > 12*K + 5*340*2**24
def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for r in compositions(n-i,k-1): yield (i,)+r
def supported(x,F):
    return any({i for i in I if x[i]}<=t for t in F)
def pay(x,F,H):
    for y in compositions(4,5):
        z=tuple(a-b for a,b in zip(x,y))
        if min(z)>=0 and supported(y,F) and supported(z,H): return True
    return False
for name,F in [('A',T[:6]),('B',T[6:])]:
    results = [pay(x,F,F) for x in compositions(8,5)]
    assert len(results)==495 and all(results)
    print(name+name, sum(results), '/',len(results))
assert not pay(q,T[:6],T[6:])
print('AB fails for q, all 70 four-token subvectors tested including infeasible ones')
def cost(i,x):
    a,b=x
    if a in I: return (32 if i==a else 1)<<b
    if a=='s': return (16 if i==b else 2)<<24
    if a=='h': return (8 if i==b else 4)<<24
    return K if a=='g' else 2*K
def cross(x,y):
    if x[0] in I and y[0]=='g': return x[0],1
    if x[0]=='g' and y[0] in I: return y[0],-1
    return None,0
stock = [(32*t+27)*2**55 for t in q]
assert sum(stock)==391*2**55
for i in I:
    assert sum(stock[j]*cost(i,(j,0)) for j in I)<(39+31*q[i])*K
    for x,y in edges:
        j,s=cross(x,y)
        assert cost(i,y)-2*cost(i,x) <= (-31*K*s if i==j else 0)
print(5*len(edges),'path-weight inequalities')
def test(a,b):
    U=T[a] if 4 not in T[a] else T[b] if 4 not in T[b] else T[a]|T[b]
    c = [1+(i in U) for i in I]
    fee = [1+(t<=U) for t in T]
    def val(x):
        k,j=x
        if k=='g': return fee[j]
        if k=='m': return 2*fee[j]
        return 2 if k=='d' else 0
    for x,y in edges:
        i,s=cross(x,y)
        assert val(y)-2*val(x) <= (s*c[i] if s else 0)
    return 4*(fee[a]+fee[b])-sum(c[i]*q[i] for i in I)
gap=[test(a,b) for a in range(6) for b in range(6,14)]
assert len(gap)==48 and min(gap)>0
print(len(gap)*len(edges),'second weight inequalities, minimum contradiction margin',min(gap))
print('upper, losing mass, guaranteed gap:',388*2**55,sum(stock),3*2**55+1)
mem=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
assert mem < 768*1024**2
print('PASS, peak RSS (macOS bytes)',mem)
