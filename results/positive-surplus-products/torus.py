"""Integer upper-bound certificates for failures in either order of play on odd tori."""
import itertools

def price(k):
    return (4*(1 << k) - (-1)**k)//3

# Index -1 is the constant coefficient in an affine form.
class Form(dict):
    def __add__(self, b):
        r = Form(self)
        for i, a in (b if isinstance(b, dict) else {-1:b}).items():
            r[i] = r.get(i, 0) + a
            if not r[i]:
                del r[i]
        return r
    __radd__ = __add__
    def __mul__(self, b):
        return Form({i:v*b for i,v in self.items() if v*b})
    __rmul__ = __mul__
    def __sub__(self, b):
        return self + (-1)*b
    def __rsub__(self, b):
        return (-1)*self + b

def cap(vec, q, split=None):
    k = len(vec)//2
    d = 1 << k
    z = d*vec[0]
    l = sum((d >> i) * vec[i] for i in range(1,k+1))
    r = sum((d >> i) * vec[-i] for i in range(1,k+1))
    # Each emitted form must be nonpositive.
    yield vec[0]-q
    yield sum(vec) + (d-1)*vec[0] - (d*q+price(k)-1)
    yield z+l+r-(d*q+2*d-2)
    yield 2*(z+l)+vec[k+1]-(2*d*(q+1)-1)
    yield 2*(z+r)+vec[k]-(2*d*(q+1)-1)
    if split is not None:
        a = split
        b = q-a-vec[0]
        yield d*a-l
        yield l-(d*(a+1)-1)
        yield r-(d*(b+1)-1)
        yield 2*l+vec[k+1]-(2*d*(a+1)+d*b-1)
        yield 2*r+vec[k]-(2*d*(b+1)+d*a-1)

def lose5(y):
    return y[0]==0 and 4*y[1]+2*y[2]+y[3]<=7 and 4*y[4]+2*y[3]+y[2]<=7

def profiles(k):
    if k!=2:
        return [None]
    return [(0,)+y for y in itertools.product(range(4),repeat=4)
            if y <= y[::-1] and lose5((0,)+y)]

class Model:
    def __init__(self,k,h,q):
        self.n = 0
        self.base = []
        self.groups = []
        self.limit = price(k)*price(h)
        m,n = 2*k+1, 2*h+1
        def vars_(r):
            a = [Form({self.n+i:1}) for i in range(r)]
            self.n += r
            return a
        x = [vars_(n) for _ in range(m)]
        self.x = x
        self.obj = sum(map(sum,x))
        def row(v,t,top):
            self.base.extend(cap(v,t))
            if top>0:
                self.groups.append([list(cap(v,t,a))[5:] for a in range(top+1)])
        s = vars_(n)
        self.base.extend(cap(s,0))
        for j in range(n):
            row([v[j] for v in x],s[j],0 if j==0 else (1<<min(j,n-j))-1)
        if q is None:
            q=vars_(m)
            self.base.extend(cap(q,0))
            for i in range(m):
                row(x[i],q[i],(1<<min(i,m-i))-1)
            return
        for i in range(m):
            row(x[i],q[i],q[i])
        # x = 2v + bit. Each first-stage transfer uses only the pairs in its own source.
        v=[vars_(n) for _ in range(m)]
        for i,j in itertools.product(range(m),range(n)):
            self.base.extend([2*v[i][j]-x[i][j],x[i][j]-2*v[i][j]-1])
        for j in range(n):
            self.base.append(sum(x[i][j]-v[i][j] for i in range(m))-2*s[j]-4)
        def plus(*vecs):
            return [sum(u) for u in zip(*vecs)]
        def bound(i,deleted):
            y=list(q)
            for j in deleted:
                y[j]=0
            y[i]=0
            while lose5(y):
                y[i]+=1
            return y[i]-1
        for i in range(m):
            u,w = (i-1)%m,(i+1)%m
            for src in [[u],[w],[u,w]]:
                t = bound(i,src)
                row(plus(x[i],*(v[j] for j in src)),t,t)
        # Alternate first plays. X_i -> neighbor, retaining some pairs.
        w = [vars_(n) for _ in range(m)]
        for i,j in itertools.product(range(m),range(n)):
            self.base.extend([2*w[i][j]-v[i][j],v[i][j]-2*w[i][j]-1])
        for i in range(m):
            near,far=(i-1)%m,(i+1)%m
            row(plus(x[i],v[near],v[far],w[(i-2)%m],w[(i+2)%m]),bound(i,[(i+j)%m for j in (1,2,3,4)]),0)
        for i in (2,3):
            for j in (i-1,i+1):
                for t in range(1,q[i]+1):
                    y = list(q)
                    y[i]=t
                    while lose5(y):
                        y[j]+=1
                    u=y[j]-1
                    self.groups.append([list(cap(plus(x[i],[-2*z for z in w[i]]),t-1)),
                                        list(cap(plus(x[j],w[i]),u))])
