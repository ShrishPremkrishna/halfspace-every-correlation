"""Interval certificate for the two squares (Sections 10 and 11 of the paper). Integers only, assertions required."""
from math import factorial, isqrt
from functools import lru_cache
from fractions import Fraction


# All scalar operations enclosed on multiples of 1/S.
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
                v=Fraction(str(l))*S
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
# Machin's formula with alternating bounds: 2/pi lies in K.
def atan(x,n):return sum((-1)**i*Fraction(x)**(2*i+1)/(2*i+1) for i in range(n+1))
pi_lo=16*atan(Fraction(1,5),13)-4*atan(Fraction(1,239),4)
pi_hi=16*atan(Fraction(1,5),14)-4*atan(Fraction(1,239),5)
assert Fraction(K.l,S)*pi_hi<=2<=Fraction(K.h,S)*pi_lo
cut=I(375)/100
Y=cut*cut
t=I(1)/2
one=I(1)
def ok(a,b):return I(a).h<=I(b).l

class Moments:
    # W(x)=(L/z exp(-x²/2z²) - 1/d exp(-x²/2p))/delta.
    # For the unpaired norm take W(x)=1/z exp(-x²/2z²).
    def __init__(self,z,d,p,delta,L,dz):
        self.z,self.d,self.p,self.delta,self.L,self.dz=z,d,p,delta,L,dz
        self.Z=z*z
        self.cache={}
        if d is not None:
            self.H=dz/(d*z*(1-p)*(z+d*L))
            self.X=2*p*self.Z*self.H*z/(L*dz)
            assert ok(self.X,'.51')
    def calc(self,q,k):
        # tuple of signed moment and upper bound for the negative part
        key=(q.l,q.h,k)
        if key in self.cache:return self.cache[key]
        z,d,p,L,dz,Z=self.z,self.d,self.p,self.L,self.dz,self.Z
        A=1-q*Z
        if d is None:
            base=kap/A.sqrt()
            out=base*(Z/A)**(k//2)*df(k),I(0)
        else:
            B=1-q*p
            if k==0:
                m=kap*(q-1)*dz/(A*B*(1-p)*(L/A.sqrt()+1/B.sqrt()))
            else:
                old=self.calc(q,k-2)[0]
                m=(k-1)*Z/A*old+kap*df(k)*(p/B)**(k//2-1)/B.sqrt()*dz/(A*B)
            # Integrate the upper positive parabola times the Gaussian.
            X=self.X
            v=-B*X/(2*p)
            u=I(0)
            for i in range(0,-1,-1):
                u=u*v+I(2)/(factorial(i)*(k+1+2*i)*(k+3+2*i))
            neg=K*self.H*X.sqrt()*X**(k//2)*u
            out=m,neg
        self.cache[key]=out
        return out
    def ab(self,q,k):
        m,n=self.calc(q,k)
        return m+2*n
    def tail(self,q,s):
        z,p,d,L,dz,Z=self.z,self.p,self.d,self.L,self.dz,self.Z
        A=1/Z-q
        assert A.l>0
        v=(L/z)*(-A*Y/2).exp()/A
        if d is not None:
            a=v*dz/(2*p*Z)*(Y+2/A)
            if self.delta.l>0:a=mn(a,v/self.delta)
            v=a
        return 2*K*v/(Y*s)
    def sig_tail(self,C,m):
        z,p,d,L,dz,Z=self.z,self.p,self.d,self.L,self.dz,self.Z
        A=1/Z-1
        a=absfee(m)
        # x^3, x² and x^4 charges. The omitted negative lobe lies below cut.
        def h(j):
            if j<=1:return cut**(j+1)/Y
            return cut**(j-1)+(j-1)*h(j-2)/A
        def g(j):
            extra=C.sqrt()/6*h(4+j) if m is None else I(0)
            return I('2.51')/(C*Y*Y)*h(3+j)+a*(h(2+j)+h(4+j)/4)+extra
        v=g(0)
        if d is not None:
            v=g(2)*dz/(2*p*Z)
            if self.delta.l>0:v=mn(v,g(0)/self.delta)
        return kap*K*L/z*(-Y*A/2).exp()/A*v
@lru_cache(None)
def df(k):return (k-1)*df(k-2) if k>=2 else 1

def absfee(m):return I(1)/3 if m is None else (m-3)/6

def norms(M,q,C,s,m=None,J=27):
    # Upper norms for degree >=3 (all pure odd in the sparse case) and degree 1.
    A=1+s*((2*Y*s/3).exp()-1)
    def term(j):
        if m is None:
            x=I('.17')*s*M.ab(I(0),j+3)
            z=M.ab(4*s/3,j+1)/3
            b2=z*z*(j*s*A**(j-1)+j*(j-1)*C*A**max(j-2,0))
        else:
            x=s*m/24*(m*C*Y*Y/24).exp()*M.ab(I(0),j+3)
            y=M.ab(I(0),j+1)*(m-3)/6+M.ab(I(0),j+3)*I('.10')*s
            b2=y*y*(j*s+j*(j-1)*C)
        v2=8*x*x+8*b2/7
        return v2*q**(j-1)/factorial(j)
    mnq=4*s/3 if m is None else I(0)
    rho=q*M.Z/(1-mnq*M.Z)
    if m is None:rho=rho*A
    assert ok(rho**2*I((J+7)**2)/((J+1)*(J+2))*(J+2)*(J+1)/(J*(J-1)),'.875'),(rho,q,M.Z,J)
    first=term(1)
    sq=sum(term(j) for j in range(3,J,2))+8*term(J)
    if m is not None:sq+=first
    tail=M.tail(q,s)
    return sq.sqrt()+tail,first.sqrt()+tail

def mixed(M,m,r,p,C,s,eta,beta,delta,J=19):
    c=C*(m/24+(1+(m-1)/eta)/8)
    q=2*s*mx(0,t-m/12)
    assert ok(c*Y*Y,'2.46'),c*Y*Y
    def term(j):
        v=M.ab(q,j+1)+c*M.ab(q,j+5)+I('1.6')*c*c*M.ab(q,j+9)
        return v*v*2**(j-1)/factorial(j)
    assert ok((2*M.Z/(1-q*M.Z))**2*(J+13)**2/((J+1)*(J+2)),I(3)/4)
    ss=sum(term(j) for j in range(1,J,2))+4*term(J)
    qtail=1+(1-p)/r
    v=(ss*(m-1)/eta).sqrt()/2+M.tail(qtail,s)*t.sqrt()
    return v*v*delta/(4*beta)

def signed_f(M,C,s,high):
    def P(j):
        a,b=M.calc(one,j)
        return a+b
    def N(j):
        a,b=M.calc(one,j)
        return b if not high else a
    neg=I('.035')*s*N(6)+s*N(4)/3+C*(N(4)+N(6))/6
    neg+=I('.17')*C*N(6)/3
    if high:return kap*neg+M.sig_tail(C,None),I(0)
    pos=C*(I('.126')*P(6)+P(8)/288)
    disc=(1-s)/6*(M.calc(one,4)[0]-(1-s)*s*P(6)/4)
    return kap*(neg+pos)+M.sig_tail(C,None),kap*disc

def signed_g(M,C,s,m):
    a=(m-3)/6
    def P(j):
        v,b=M.calc(one,j)
        return v+b
    def N(j):return M.calc(one,j)[1]
    d=I('.03')+mx(0,(m-8)*I('.15'))
    up=((a+d)*s*P(4)+a*C*(P(4)+P(6))/2+(m/6)**2*C*P(6)/2+
        I('.0375')*s*P(6)+I('.56')*(m/24)**2*C*P(8))
    lo=I('.225')*I('1.002')*s*N(4)+I('.002')*a*N(2)+a/4*N(4)
    return kap*(up+lo)+M.sig_tail(C,m)

def chi(C,s,m,r,p,d,u,delta,high):
    a=p/(1-p)
    # error in the g expectation, divided by B delta
    cg=K*kap*u*I('2.25')/(3*(1-p))*(
        (mx(m*m/720,I('.0375'))*s+
         m*m*C/1152*3/(I('.7')**2*I('.7').sqrt()))/kap+I('.03')*m*m*C+I('.0001'))
    tf=I('.144')*C+I('.00002')
    factor=3*a/delta if high else I('2.25')*(r+1)/(2*(1-p)*(1-r*r))
    cf=K*kap*u*factor*((I('.035')*s+3*C/288)/kap+tf)
    return cg+cf

def collision(r,p,d,C,s,u,beta,delta,high,disc):
    if high:
        v=I(1)/3
        l=K*beta/(1-t*t).sqrt()*(s*v*(1+3*v)/3+C*3*v*v*(3+5*v)/8)
        a=K
        for j in range(1,6,2):
            l-=a*mn(beta*t**(j-1),p**(j//2))*(s*j*(j-1)*(j-2)/3+C*j*(j-1)*(j-2)*(j-3)/8)
            a=a*(j*j)/((j+1)*(j+2))
        return l/delta
    def term(Z,h):
        v=Z/(1-Z)
        w=p/(1-p)
        k=K*u*h/(2*(1-p)*(1-Z))
        return (k*(1+3*(w+v))/3,k*3*(3*(v+w)+5*(v*v+v*w+w*w))/8)
    a,b=term(r*r,(1+r)/2)
    c,e=term(t*t,one/4)
    return s*mx(0,a+c-disc)+C*(b+e)

def main(r,C,h,high):
    delta=2*r-1
    p=(1-r)/2
    d=p.sqrt()
    m=1/p
    u=1/(1-p).sqrt()
    b=u*(1-t*t).sqrt()/2
    eta=r/(2*(1-p))
    s=C.sqrt()
    assert ok(m*s*Y,'9.8') and ok(s*Y,1) and ok(m*C,'.033')
    T=Moments(t,d,p,delta,2*b,one/4)
    q=norms(T,I(2),C,s,m)[0]
    mix=mixed(T,m,r,p,C,s,eta,b,delta)
    sc=chi(C,s,m,r,p,d,u,delta,high)
    sg=signed_g(T,C,s,m)
    z=2*p/r
    base=K*u*(m/24)
    if high:
        A=Moments(d,None,p,delta,one,None)
        sf= signed_f(A,C,s,True)[0]/delta
        disc=I(0)
        e,f=norms(A,1/(2*p),C,s)
        a=2*p*kap/(1-r*r)/(1-r*r).sqrt()/3*(s+3*C*r*r/(1-r*r)).sqrt()
        assert ok(2*p,r*r)
        q=q*delta
        price=(h*f*s+e*a+(a+q)**2/(4*b)+z*z*(e+(a+q)/(2*b))**2/(4*d-z*z/b)+kap*u*h)/delta
    else:
        A=Moments(r,d,p,delta,2*d,(r+1)/2)
        sf,disc=signed_f(A,C,s,False)
        v,f=norms(A,1/r,C,s)
        y=norms(A,mx(1,2*p/(r*r)),C,s)[0]*mn(1,2*p/(r*r))
        rho=z*z/(4*d*b)
        hden=(I(20)/3+4*delta+4*delta**2+I(4)/3*delta**3)/((1+delta)**4*(1+rho))
        price=h*f*s+v*v*delta/(4*d)+(q+y/(2*d))**2/(4*b*hden)
    cl=collision(r,p,d,C,s,u,b,delta,high,disc)
    gap=base-mix-price-sg-sf-sc-cl
    return gap,(base,mix,price,sg,sf,sc,cl)

rows=[(500,600,500,7475,False),(600,635,400,7671,False),(635,650,400,7671,True),
      (650,707,400,9220,True),(707,750,400,11121,True),(750,800,300,11370,True),
      (800,830,245,12258,True),(830,850,205,12057,True),(850,875,165,12086,True),
      (875,890,130,11546,True),(890,900,110,11242,True)]
if __name__=='__main__':
    assert __debug__
    count=0
    for (l,r,C,h,high),width in zip(rows,[5,4,3,5,10,10,10,10,10,10,8],strict=True):
        gap=S
        for i in range(l,r,width):
            z=I(i*S//1000,min(i+width,r)*S//1000)
            val,xx=main(z,I(C)/100000,I(h)/1000000,high)
            assert val.l>S//1000,(i,val,xx)
            gap=min(gap,val.l)
            count+=1
        print(l,r,width,(r-l+width-1)//width,'gap per B delta (millionths)',gap*1000000//S)
    print('cells',count)
