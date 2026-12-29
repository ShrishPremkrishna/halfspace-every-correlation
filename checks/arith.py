"""Interval arithmetic and shared formulas for tilt.py, small.py, scalar.py and finite.py.

An I is a closed interval with integer end points in units of 1/S. Every operation rounds outwards.
Python 3.10 or later, no other packages. Assertions must be enabled.
"""
from math import comb, factorial as fac, isqrt
from fractions import Fraction as F
from functools import lru_cache as cache
assert __debug__

S = 10**42

def up(x,y):
    return -((-x)//y)

class I:
    __slots__=('l','h')
    def __init__(self,l,h=None):
        if h is None:
            if isinstance(l,int):
                self.l=self.h=l*S
            elif isinstance(l,I):
                self.l=l.l;self.h=l.h
            else:
                v=F(str(l))*S
                self.l=v.numerator//v.denominator
                self.h=up(v.numerator,v.denominator)
        else:self.l=l;self.h=h
    def __repr__(self):return f'[{self.l/S:.7g},{self.h/S:.7g}]'
    def __neg__(self):return I(-self.h,-self.l)
    def __add__(self,o):
        if isinstance(o,int):return I(self.l+o*S,self.h+o*S)
        if not isinstance(o,I):o=I(o)
        return I(self.l+o.l,self.h+o.h)
    __radd__=__add__
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return (-self)+o
    def __mul__(self,o):
        if isinstance(o,int):
            return I(self.l*o,self.h*o) if o>=0 else I(self.h*o,self.l*o)
        if not isinstance(o,I):o=I(o)
        a,b,c,d=self.l,self.h,o.l,o.h
        if min(a,c)>=0:return I(a*c//S,up(b*d,S))
        v=(a*c,a*d,b*c,b*d)
        return I(min(v)//S,up(max(v),S))
    __rmul__=__mul__
    def __truediv__(self,o):
        if isinstance(o,int) and o>0:return I(self.l//o,up(self.h,o))
        if not isinstance(o,I):o=I(o)
        assert o.l>0, o
        a=self.l*S;b=self.h*S
        return I(a//(o.h if a>=0 else o.l),up(b,o.l if b>=0 else o.h))
    def __rtruediv__(self,o):return I(o)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        if n==0:return I(1)
        if n==1:return self
        if n==2 and self.l>=0:return I(self.l*self.l//S,up(self.h*self.h,S))
        den=S**(n-1)
        x,y=self.l**n,self.h**n
        return I(0 if n%2==0 and self.l<0<self.h else min(x,y)//den,up(max(x,y),den))
    def sqrt(self):
        assert self.l>=0,self
        return I(isqrt(S*self.l),isqrt(S*self.h)+1)
    def exp(self):
        # |x| <= 500. Taylor bounds through 5,6 on [-1,0], reciprocal for x>0.
        def f(a):
            if a>0:return 1/f(-a)
            assert a>=-500*S
            x=I(a,a)/1024
            z=I(1)
            for j in range(5,0,-1):z=1+z*x/j
            z=I(z.l,(z+x**6/720).h)
            for _ in range(10):z=z*z
            return z
        return I(f(self.l).l,f(self.h).h)

def mx(a,b):return I(max(I(a).l,I(b).l),max(I(a).h,I(b).h))

def mn(a,b):return -mx(-a,-b)

K=I(I('.6366197723675813').l,I('.6366197723675814').h)

kap=K.sqrt()

t=I(1)/2

one=I(1)

pi=I(I('3.14159265358979').l,I('3.14159265358980').h)

J=I(2)/3

def box(a,b):
    return I(I(a).l,I(b).h)

def less(a,b):
    assert I(a).h<I(b).l,(a,b)

def moment(M):
    a=kap*(2/pi)**5*(-pi**2/(8*M)).exp()/M.sqrt()+(1+I('28.4')*M/pi**2)/45
    b=3*(one/48+30*M/540+105*M*M/2025)
    return a,b

def gauss(i):
    return K*comb(2*i,i)/(4**i*(2*i+1))

def df(j):
    return 1 if j<2 else j*df(j-2)

def add(p,q,a=1):
    r=p.copy()
    for k,b in q.items():
        r[k]=r.get(k,0)+a*b
        if not r[k]:del r[k]
    return r

def shift(p,i):
    if i==1:return p
    return {tuple(sorted(k+(i,))):v for k,v in p.items()}

def FT(n,t):
    return sum(F((-1)**i,2**(n-i)*fac(n-i)*fac(2*i+t)) for i in range(n+1))

@cache(None)
def log(k,n):
    # [u^k y^n] log(F(y)+u T(y))
    if not n+k:return 0
    return FT(n,k)*int(k<=1)-sum(F(k+n-i-j,k+n)*FT(i,j)*log(k-j,n-i)
           for j in range(min(1,k)+1) for i in range(n+1) if i+j)

@cache(None)
def gen(k,n):
    # [u^k y^n] prod_i (F(y b_i)+u b_i T(y b_i))
    if not n+k:return {():F(1)}
    z={}
    for r in range(k+1):
        for i in range(n+1):
            if i+r:
                z=add(z,shift(gen(k-r,n-i),r+i),F(r+i,k+n)*log(r,i))
    return z

def monomial(j,h):
    # coefficient of U^(2h+1) in (-1)^n He_j (j-2)!!/j!
    n=j//2
    return F((-1)**h*df(j-2),fac(2*h+1)*2**(n-h)*fac(n-h))

def absolute(h,i):
    # E |Z|^(2h+1) He_(2i)(Z) / kappa
    if i<=h:return F(fac(2*h+1)*df(2*h-2*i),fac(2*h+1-2*i))
    return fac(2*h+1)*(-1)**(i-h-1)*df(2*i-2*h-3)

def scalar(j,n):
    assert j%2 and n>=j//2
    p={}
    for i in range(n+1):
        a=sum(monomial(j,h)*absolute(h,i) for h in range(int(i!=0),1+j//2))
        p=add(p,gen(0,i),2*(-1)**i*a)
    for k in range(1,j+1,2):
        p=add(p,gen(k,(j-k)//2),-2*df(j-2)*df(k-2))
    p=add(p,gen(j,0),df(j-2)**2)
    p=add(p,{():F(1)},-F(df(j-2)**2,fac(j)))
    assert all(sum(m)>=3 for m in p),p
    return p

def beta(n,j):return 1-(t/I('.9'))**(n+1-j)

def pmax(p,s,absolute=False):
    return sum(I(abs(x) if absolute else max(0,x))*s**sum(m) for m,x in p.items())

def legendre(j):
    # Bernstein in u^2 on [0,3.4^2], including the factor 2
    n=j//2
    p=[F(0)]+[-2*monomial(j,h)*F(34,10)**(2*h) for h in range(1,n+1)]
    ans=0
    for a in range(32):
        z=[sum(p[i]*comb(i,r)*F(a**(i-r),32**i) for i in range(r,n+1)) for r in range(n+1)]
        ans=max(ans,max(sum(z[r]*F(comb(i,r),comb(n,r)) for r in range(i+1)) for i in range(n+1)))
    return I(ans)

def moment_errors(s,N):
    # Absolute power series majorant for prod F, through pi^2/4.
    Y=pi*pi/4
    a=[abs(FT(i,0)) for i in range(31)]
    b=[one]
    for i in range(1,N+1):
        b.append(sum(b[i-j]*(j*a[j]) for j in range(2,i+1))/i if i>1 else I(0))
    top=sum(Y**i*a[i] for i in range(2,len(a)))+2*Y**31/fac(31)
    R=(top.exp()-sum(Y**i*b[i] for i in range(N+1)))/Y**(N+1)
    # Gaussian tail integral above L for power x^r
    L=pi/(2*s.sqrt())
    def G(r):
        if r<=0:return 1/L**(1-r)
        return L**(r-1)+(r-1)*G(r-2)
    # The part beyond L: zero centers, and the other centers paired as in Lemma 2.2(iii).
    prod=(2*pi).sqrt()*(1+I('28.4')*s/pi**2)/90+(-L*L/2).exp()/(L**5*s**3)
    # Bounds in units of kappa*B
    def err(h):
        return fac(2*h+1)*(s**(N-1)*R*df(2*N-2*h-1)+kap*(
          sum(b[i]*s**i*G(2*i-2*h-2) for i in range(N+1))*(-L*L/2).exp()/s**2+
          prod*s/L**(2*h-2)))
    return [0]+[err(h) for h in range(1,N+1)]
