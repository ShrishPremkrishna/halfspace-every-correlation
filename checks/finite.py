"""Section 7: replay of the certificate finite.jsonl for .02^2 <= B <= .13^2.

A row is [n, b-, b+ (1e-4), l-, l+ (1e-3), R (1e-2), H (1e-3), rho (1e-2),
intervals in u for degree 7, integration intervals, one vector per degree (1e-7)].
"""
from arith import *
from tilt import q, fee, tail

from pathlib import Path
import json
C=I('2.27')
L=I('.91')
nu=40
def lo(a):return I(a.l,a.l)
def hi(a):return I(a.h,a.h)
def hull(a,b):return I(min(a.l,b.l),max(a.h,b.h))
def le(a,b):assert I(a).h<=I(b).l,(a,b)

# A single polynomial upper bound for the multiplier on its entire support.
P=[F(i,10000) for i in [10011,9814,-3976,12853,7533,-14971,11637]]
def kernel_check():
    def add(a,b):
        r=[F(0)]*max(len(a),len(b))
        for p in (a,b):
            for i,x in enumerate(p):r[i]+=x
        return r
    def mul(a,b):
        r=[F(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):r[i+j]+=x*y
        return r
    def diff(a,b):return add(a,[-z for z in b])
    def refl(a):return [(-1)**i*sum(a[j]*comb(j,i) for j in range(i,len(a))) for i in range(len(a))]
    def pos(a,x):
        n=len(a)-1
        for i in range(n+1):
            assert sum(a[j]*F(comb(i,j),comb(n,j))*x**j for j in range(i+1))>=0
    k=mul([1,-1],P)
    pl=F(31415926,10**7);ph=F(31415927,10**7)
    less(pl,pi);less(pi,ph)
    def sc(q,m):
        return [F(0) if j%2 else (-1)**(j//2)*(pl if (j//2%2==0)==(m%2==1) else ph)**j/fac(j+q) for j in range(2*m+1)]
    s=sc(1,7);ss=mul(s,s)
    # sinc lower polynomial positive: at least 1-y^2/6 for y<=pi/2.
    pos([-i*k[i] for i in range(1,len(k))],F(1))
    pos(diff(mul(k,ss),add(mul([1,-1],sc(0,6)),[0]+sc(1,6))),F(1,2))
    r=[(i+2)*z*ph**2 for i,z in enumerate(sc(3,6))]
    pos(diff(mul(refl(P),ss),mul([1,-2,1],r)),F(1,2))

def sinc2(x):
    if x.h>=I('3.14').l:return I(0)
    a=one
    z=x**2
    for j in range(5,0,-1):a=1-z*a/(2*j*(2*j+1))
    return lo(mx(0,a)**2)

def expneg(x):
    a=one
    z=lo(x)/64
    for j in range(4,0,-1):a=1+z*a/j
    return hi(one/a**64)

@cache(None)
def grid(N):
    dz=2*pi/C/N
    r=[]
    for i in range(N):
        y=I(i)/N
        a=I(0)
        for c in reversed(P):a=I(c)+a*y
        z=dz*(i+1)
        r.append((lo(dz*i),hi(z),hi(mn(1,(1-y)*a)),sinc2(z)))
    return r,dz

def parameters(s,D,H,R,N):
    h=s*H
    r=hi(h)/lo(h)
    c1=pi*H*lo(s).sqrt()/2
    c2=R*lo(h)
    m=J=T=I(0)
    row,dz=grid(N)
    for left,right,k,b in row:
        mu=lo((left/hi(h))**2*mx((1-hi(s))*b,sinc2(right/H)))
        x=(1-L)*mu/2
        J+=k*expneg(x)*mx(1,r/(1+2*x*(r-1)))
        if right.h>=c1.l:m+=k*expneg(mu/2)/mx(left,c1)**2
        if right.h>=c2.l:T+=k*expneg(mu/4)/mx(left,c2)
    J=hi(J*dz/pi/hi(h))
    m=hi(kap*((C*H)**2/24+one/12+I('.105')*hi(s)*hi(D))+K*m*dz*H/lo(s))
    T=hi(I(2).sqrt()*K*T*dz/lo(s))
    less(m,'.27')
    return m,J,T

def bounds(k,s,d):
    B=s**2
    def avoid(j):return mn(1,1-comb(j,2)*B+2*comb(j,3)*s**3*d+3*comb(j,4)*B**2)
    gain=mx(0,(1-s)**(k-2)-comb(k-2,2)*B)
    c=mn(1-(1-(1-s)**(k-1))*d,avoid(k-1)-(k-1)*s*d*gain)
    l=[1-comb(k,2)*B,k*s*(1-(k-1)*s*d-comb(k-1,2)*B),
       k*s*d*(1-(k-1)*s-comb(k-1,2)*B),
       k*(k-1)*B*((1-d)*(1-comb(k-2,2)*B)-2*(k-2)*s*d),0,0]
    h=[avoid(k),k*s*c,k*s*d*c,k*(k-1)*B*(1-d**2)*avoid(k-2),
       k*(k-1)*(k-2)*s**3*avoid(k-3),k*s*(d-s)]
    return [box(mx(0,x),y) for x,y in zip(l,h)]

@cache(None)
def moments(R100):
    r=I(R100)/100
    x=kap*(-r**2/2).exp()
    # The tail of the positive series after the 100th term.
    less(r**2/203,one/4)
    a=I(S,(2*S))
    for j in range(100,0,-1):a=1+r**2*a/(2*j+1)
    a*=x*r
    m={1:a}
    for j in range(1,41,2):
        a-=r**j*x/df(j)
        m[j+2]=a
    return m

@cache(None)
def coef(R100,k,i):
    m=moments(R100)
    return [m[k+2*(i+j)]*df(k+2*(i+j)-2)/df(k-2)/fac(j)/3**j for j in range(11)]

def integ(k,a,R100):
    less(a*(I(R100)/100)**2/3,'3.8')
    for i in range(5):
        A=coef(R100,k,i)
        v=A[-1]*box(1,'1.6')
        for c in reversed(A[:-1]):v=c+v*a
        yield v

@cache(None)
def coeff(i,j):return I(abs(FT(i,j)))

def cross(k,n,s,u,v):
    a=u*s
    B=s**2
    m=(n-1-k)//2
    f=[one]
    L=[0]+[coeff(j,0)*s**j+coeff(j,1)*a*s**(j-1) for j in range(1,m+1)]
    r=I(0)
    for j in range(1,m+1):
        f.append(sum(i*L[i]*f[j-i] for i in range(1,j+1))/j)
        if k+2*j<7:continue
        if j==1:w=a/3
        elif j==2:w=a**2/18+7*v*B/90-B/12
        else:w=hull(f[j],-f[j])
        r+=hull(w,I(0))*(beta(n,k+2*j)/beta(n,7)*df(k+2*j-2)/df(k-2)/4**j)
    return r

def price(k,n,s,d,H,R100,nx,rho,coeffs):
    assert len(coeffs)==6 and coeffs[4]>=0
    lam=[I(v)/10**7 for v in coeffs]
    vcost=sum(x*y for x,y in zip(lam,bounds(k,s,d)))
    b=I(0) if k<7 else beta(n,k)/beta(n,7)
    g=1/(one/rho*(2*L)**max(0,7-k)/(2*L)**max(0,k-7)+one/nu)
    less(b,g)
    B=s**2;w2=(s*H*C)**2
    factor=gauss(k//2)*t**(k-1)/B
    defect=I(0)
    for i in range(nx):
        u=box(i,i+1)*I(k).sqrt()/nx
        v0=u**2/k
        v1=mn(mn(u**2,1),(u*hi(d)).sqrt())
        if v0.l>v1.h:continue
        y=cross(k,n,s,u,hull(v0,v1))
        J0,J1,J2,J3,J4=integ(k,s*u,R100)
        for v in (v0,v1):
            T=(1-2*one/k**2)*u**3-(3-4*one/k)*u*v
            A=[one,u,v,u**2-v,T,(u-k*s)**2]
            E=B*(1-v)
            el=lo(J0-w2*J1/24-(E/12+B*v*I('.008'))*J2-I('.041')*s**3*d*J3)-1
            eh=hi(J0-w2*J1/40-E/12*(J2-w2*J3/40-B*J4/24))-1
            assert el.l<=eh.h
            p=I(0)
            for x in (el,eh):
                for a in (lo(y),hi(y)):
                    p=mx(p,b*x**2-2*x*a+(b*x-a)**2/(g-b))
            defect=mx(defect,p*factor-sum(c*a for c,a in zip(lam,A)))
    return hi(vcost+defect)

def cell(n,a,b,c,d,R100,H1000,r100,nx,N,*vectors):
    assert n in [8,10,12] and len(vectors)==n//2-1
    assert all(type(i) is int for i in (n,a,b,c,d,R100,H1000,r100,nx,N,*sum(vectors,[])))
    assert 200<=a<b<=1300 and 0<=c<d<=1000 and a<=10*d
    assert 0<R100<=650 and 0<H1000<=1000 and r100>100 and min(nx,N)>0
    assert (n==12 and b<=450) or (n==10 and b<=1000) or n==8
    s=box(a,b)/10000
    D=mx(box(c,d)/1000,lo(s))
    R=I(R100)/100;H=I(H1000)/1000;rho=I(r100)/100
    if H1000<1000:le(1-lo(D),H**2*(1-hi(s)))
    le(s*R**2,'3.42');le(C*s*H*R,'1.6')
    m,J,T=parameters(s,D,H,R,N)
    coef=4*rho*J/(64*L**7)
    less('.05',coef)
    cost=coef*m+nu*T**2+I('.00382' if n==8 else '.00460')
    for k,v in zip(range(3,n,2),vectors):
        cost+=price(k,n,s,D,H,R100,nx if k==7 else 24,rho,v)
    ans=I(1)
    for i in range(a,b,3):
        goal=(I('.074')-fee(n,I(min(i+3,b))/10000)/(I(i)/10000)**2)/beta(n,7)
        ans=mn(ans,goal-cost)
    less(0,ans)
    return ans.l

def verify():
    kernel_check()
    rows=[json.loads(line) for line in Path(__file__).with_suffix('.jsonl').read_text().splitlines()]
    # Entire strip over every subinterval of s, including both endpoints.
    for i in range(200,1300):
        cur=i//10
        for c,d in sorted((r[3],r[4]) for r in rows if r[1]<=i<r[2]):
            assert cur>=c,(cur,c,d)
            cur=max(cur,d)
        assert cur==1000
    for n in (12,10,8):
        sub=[r for r in rows if r[0]==n]
        slack=min(cell(*r) for r in sub)
        print(n,len(sub),'rows, min slack',slack/S,'quadrature',sum(r[9] for r in sub),
              'u intervals',sum(r[8]+24*(n//2-2) for r in sub),flush=True)
if __name__=='__main__':verify()
