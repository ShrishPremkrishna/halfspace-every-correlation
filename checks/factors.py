"""Small polynomial checks for Lemma 11.1(ii) and the last bound of Lemma 2.4(ii). No floating-point input."""
from fractions import Fraction as Q
from math import comb, factorial
from functools import lru_cache

class P(dict):
    def __add__(self,y):
        if not isinstance(y,P):y=P({(0,0):Q(y)})
        r=P(self)
        for i,k in y.items():r[i]=r.get(i,0)+k
        return r
    __radd__=__add__
    def __mul__(self,y):
        if not isinstance(y,P):return P({i:v*Q(y) for i,v in self.items()})
        r=P()
        for (a,b),x in self.items():
            for (c,d),z in y.items():r[a+c,b+d]=r.get((a+c,b+d),0)+x*z
        return r
    __rmul__=__mul__
    def __truediv__(self,y):return self*Q(1,y)
    def __neg__(self):return -1*self
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return -self+y
    def __pow__(self,n):return self**(n-1)*self if n else P({(0,0):Q(1)})

x=P({(1,0):Q(1)})
p=P({(0,1):Q(1)})
@lru_cache(None)
def bern(n,a,b):
    return [[sum(comb(j,k)*a**(j-k)*b**k*comb(n-j,i-k) for k in range(max(0,i+j-n),min(i,j)+1))
             for j in range(n+1)] for i in range(n+1)]

def check(f,xs,ps=(0,1)):
    f=P({i:v for i,v in f.items() if v})
    j0=min(a for a,b in f)
    n=max(a for a,b in f)-j0
    m=max(b for a,b in f)
    for a,b in zip(xs,xs[1:]):
        A=bern(n,Q(a),Q(b))
        Z=[[sum(A[i][j]*f.get((j+j0,k),0) for j in range(n+1)) for k in range(m+1)] for i in range(n+1)]
        for c,d in zip(ps,ps[1:]):
            B=bern(m,Q(c),Q(d))
            for i in range(n+1):
                for k in range(m+1):
                    v=sum(Z[i][j]*B[k][j] for j in range(m+1))
                    assert v>=0,(n,m,a,b,c,d,i,k,float(v))
    print(n,m,(len(xs)-1)*(len(ps)-1),(len(xs)-1)*(len(ps)-1)*(n+1)*(m+1))

def series(n,j):return sum((-x)**i/factorial(2*i+j) for i in range(n+1))
def masks():
    # x=m*s. cos,sinc replaced by the lower and upper Taylor polynomials.
    f=1-(1-series(13,0))*p
    F=1-(1-series(14,0))*p
    g=series(13,1)
    G=series(14,1)
    a=(1-3*p)*x/6
    u=p*x
    P0=[Q(1,20),Q(1,8),Q(1,6),Q(1,4)]
    # Upper bound on 1 - sinc / f. Use F in the positive summand and f in the negative.
    check(g-F+(a+Q('.225')*u*u)*f,[0,10,60],P0)
    c=Q('.03')*p*p
    for pp,e in [(P0[:2],c+Q('.15')*(p-8*p*p)),(P0[1:],c)]:
        check(f-G-a*F+e*x*x*f,[0,Q('9.8')],pp)
    # D lower via a positive Taylor polynomial of exp, using nonnegativity of sinc.
    E=sum((u/2)**i/factorial(i) for i in range(5))
    check(g*E-1+a+u*u/10,[0,Q('9.8')],P0)

def kernel():
    # x is now frequency squared.
    a=1;lo=P()
    for j in range(32):
        lo+=(-x)**j/a
        a*=2*j+1
    hi=lo+x**32/a
    # on each interval choose the direction of 1-x
    for xs,g,G in [([0,1],lo,hi),([1,2,16],hi,lo)]:
        low=(1-x)*g-1
        high=(1-x)*G-1
        for f in [Q('4.5')+x*low,Q('4.5')-x*high]:
            check(f,xs)

if __name__=='__main__':
    assert __debug__
    masks()
    kernel()
