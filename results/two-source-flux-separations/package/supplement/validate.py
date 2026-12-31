"""Check the graph and finite proof data without importing the generator."""
from bisect import bisect_right
from pathlib import Path
import signal,resource,sys,json
signal.alarm(90)
def guard():
    rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if rss*(1 if sys.platform=='darwin' else 1024)>768*2**20:raise MemoryError('UNKNOWN')
def verify():
    if not __debug__:raise SystemExit('ERROR: run without python -O.')
    base=Path(__file__).resolve().parent
    p=json.loads((base/'price-frontier.json').read_text())
    E=p['graph']
    F=[list(map(tuple,fs)) for fs in p['menus']]
    assert len(E)==len(F)==436
    n=len(E)
    for i,row in enumerate(E):
        assert len(row)==len(set(row)) and i not in row
        for j in row:assert 0<=j<n and i in E[j]
    distances=[]
    for r in range(n):
        layer={r}; d={r:0}; j=0
        while layer:
            layer={v for u in layer for v in E[u]}-d.keys()
            j+=1
            for v in layer:d[v]=j
        assert len(d)==n
        distances.append(d)
    assert max(max(row.values()) for row in distances)==12
    assert all(distances[x][r]==12 for x in [0,1] for r in [2,3])
    print(n,'vertices,',sum(map(len,E))//2,'edges, diameter 12, four cross distances 12.')
    pools=[set(M) for M in F]
    assert (1,0) in pools[0] and (0,1) in pools[1]
    for i,M in enumerate(F):
        assert all(x>=0 and y>=0 and x+y>0 for x,y in M)
        assert all(x<u and y>v for (x,y),(u,v) in zip(M,M[1:]))
        assert M[0]==(0,2**distances[1][i]) and M[-1]==(2**distances[0][i],0)
    index=[[v for v,_ in M] for M in F]
    parent={}
    for i,M in enumerate(F):
        guard()
        for x,y in M:
            if (i,x,y) in [(0,1,0),(1,0,1)]:continue
            witness=next(((j,a,b) for j in E[i] for a,b in F[j]
                if (x-a,y-b) in pools[j] and 0<a+b<x+y),None)
            assert witness is not None,(i,x,y)
            parent[i,x,y]=witness
    print('Strict derivations verified',len(parent),'plus two initial units.',flush=True)
    # For each directed edge and each *ordered* input pair, the largest
    # affordable left coordinate has the least right coordinate.
    obligations=0
    for i,M in enumerate(F):
        guard()
        for j in E[i]:
            xs=index[j]; fees=F[j]
            for x,y in M:
                for u,v in M:
                    k=bisect_right(xs,x+u)-1
                    assert k>=0 and fees[k][1]<=y+v,(i,j,x,y,u,v)
                    obligations+=1
    print('Checked',obligations,'ordered pairs across all directed edges. No clipping.',flush=True)
    # Enumerate all splits by available left stock and compute required right.
    def cost(i,j,x):
        return min((b+F[j][bisect_right(index[j],x-a)-1][1],a,b) for a,b in F[i] if a<=x)
    receipts=[]
    def record(i,x,y):
        if (i,x,y) in [(0,1,0),(1,0,1)]:return
        j,a,b=parent[i,x,y]
        record(j,a,b);record(j,x-a,y-b)
        receipts.append((j,i))
    X,Y=3632,6014
    for i,j,expect in [(2,2,10339),(3,3,10146),(2,3,9901)]:
        guard()
        price=max((x+cost(i,j,x)[0],x) for x in range(8193))
        assert price[0]==expect
        print('Targets',i,j,'split price',expect,'failure at',price[1],expect-1-price[1])
        need,a,b=cost(i,j,X)
        print('At fixed left stock',X,'minimum right is',need)
        if i==j:
            assert need<=Y
            u,v=F[j][bisect_right(index[j],X-a)-1]
            receipts.clear()
            record(i,a,b);record(j,u,v)
            stock=[X,Y]+[0]*(n-2)
            for z,w in receipts:
                assert w in E[z] and stock[z]>=2
                stock[z]-=2;stock[w]+=1
            assert stock[i]>=2
            print('Replayed',len(receipts),'legal moves to',i)
            out_path=base/('win'+str(i)+'.json')
            out_data=json.dumps(receipts,separators=(',',':'))
            assert out_path.is_file(), f'Missing replay file {out_path.name}'
            assert out_path.read_text()==out_data, f'Replay mismatch against {out_path.name}'
        else:
            assert need==6016 and need>Y
    print('PASS')
if __name__=='__main__':verify()
