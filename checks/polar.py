"""Scalar certificate for the inverse norm in polar coordinates (Section 8 of the paper).
Python 3 standard library only. All bounds are rational.
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from functools import cache

assert __debug__
D=10**14
def hi(x):
    return Q(-(-x*D//1),D)
def lo(x):
    return -hi(-x)
def root(x):
    return Q(isqrt(int(x*D*D)),D)
def sqrt(x):
    return root(x)+Q(1,D)
@cache
def expneg(x):
    """Upper bound by (1+x/2^24)^(-2^24) with lower rounded powers."""
    assert x>=0
    # Clip x to 40 before squaring to bound the working integers.
    y=D+min(x,40)*D//2**24
    for _ in range(24):
        y=y*y//D
    return Q(D,y)

def atan(x,n):
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n+1))
pi=Q('3.14159265358979')
Pi=Q('3.14159265358980')
assert pi<16*atan(Q(1,5),13)-4*atan(Q(1,239),4)
assert Pi>16*atan(Q(1,5),12)-4*atan(Q(1,239),5)
K0=lo(2/Pi)
K=hi(2/pi)
k0=root(K0)
k=sqrt(K)

def add(*xs):
    return [sum(x[i] for x in xs if i<len(x)) for i in range(max(map(len,xs)))]
def scale(c,x):
    return [c*y for y in x]
def ex(p,n):
    a=[1]
    for i in range(n,0,-1):
        a=add([1],*(scale(Q(v)/i,[0]*j+a) for j,v in enumerate(p) if v))
    return a

def cert(p,a,b):
    # (1+y)^n P((a+b y)/(1+y)).
    n=len(p)-1
    a=Q(a); b=Q(b)
    v=[sum(comb(k,j)*a**(k-j)*p[k] for k in range(j,n+1))*(b-a)**j for j in range(n+1)]
    assert min(sum(v[j]*comb(n-j,i-j) for j in range(i+1)) for i in range(n+1))>=0
def cert_ray(p):
    for i in range(4):
        cert(p,i,i+1)
    cert(p[::-1],0,Q(1,4))

def envelope():
    # a>=0: interval in a. W is the upper endpoint of r^2.
    n=64
    assert Q('.855')*Q('.81')**3/2520<Q('.00025')
    for R,d in [(Q('.71'),Q('.01')),(Q('.8'),Q('.02')),(Q('.9'),Q('.05'))]:
        W=R**2
        for i in range(n):
            a,A=W*i/n,W*(i+1)/n
            J=(W-a)**2/(6*(1-W))
            V=2*J*max(0,W-(7-6*W)*a)/(15*(1-W))
            p=A*A/3+J
            b=(R+A)/2
            assert (A*(d+V)+p*A*A/2+Q('.00025'))**2<=2*d*(d+8*a**3/45)
            assert b*expneg(Q('4.5')-3*A)/9+p*expneg(Q('4.5'))/3 < d
            F=[1,-b,b*b/9,-2*b**3/405]
            pol=add(F,ex([0,-A],9),scale(-p,[0,0]+ex([0,-a],8)),
                    scale(d,[0]*3+ex([0,-A,Q(1,2)],5)))
            for j in range(3):
                cert(pol,j,j+1)
    # a<0: b=-a. Use a common .01 lower bound on the extra coefficient.
    for i in range(20,36):
        r,R=Q(i,40),Q(i+1,40)
        for j in range(i+1):
            b,H=Q(j,40),Q(j+1,40)
            p=H*H/3+(R*R+H)**2/(6*(1-R*R))
            J=(r*r+b)**2/(6*(1-r*r))
            s=Q('.01')+8*b**3/45+2*J*(r*r+(7-6*r*r)*b)/(15*(1-r*r))
            f=[1,0,-p,s,0,s/2]
            cert_ray(f)
            cert_ray(add(f,[1,Q('-.45')]))
    # exp(.81²/2) <= 1/(1-x/64)^64
    assert (1-Q('.81')**2/128)**64>Q(40,57)
    print('one-coordinate bounds passed')

if __name__=='__main__':
    envelope()

def radmom(j,C):
    assert 0<C<=Q('.03') and 1<=j<=3
    # [0,.52/B] and [.52/B,1.4/B].
    val=sum(factorial(j+2*i)*(C/2)**i/factorial(i) for i in range(3))
    val+=factorial(j+6)*C**3/(48*Q('.74')**(j+7))
    return hi(val+expneg(Q('.3848')/C)*(Q('1.4')/C)**(j+1)/(j+1))

def angular(l,r,C,n=64):
    assert Q('.5')<=l<r<=Q('.9')
    # q=2x/(1+x^2), 0<=x<=1. Orient lower and upper endpoints.
    eps=Q('.01') if r<=Q('.71') else Q('.02') if r<=Q('.8') else Q('.05')
    M=sqrt(C)
    w=r*r
    J1,J2,J3=[radmom(i,C) for i in (1,2,3)]
    total=0
    for i in range(n):
        j=i+1
        q=Q(2*i*n,n*n+i*i);Q1=Q(2*j*n,n*n+j*j)
        y=l*q; Y=r*Q1
        z=1-Y; Z=1+y
        P=max((w-y)**2,(l*l-Y)**2)/3+(1-l*l)*Y*Y/6
        V=Q(8,45)*max(0,Y-l*l)**3+(1-l*l)*Y*Y*max(0,7*Y-6*l*l)/45
        H=4*w*w/3+Q('.95')*Y*Y
        a=1-w-(r-w)*Q1; T=Q('1.4')/(C*(1+Y))
        assert z>=a and a*T>=2
        pos=(eps/Z**3+V/(1-Y**2)**3)*J3/3*2*r*(3+Y**2)
        sq=P*P*24*r*(1+Y**2)/(1-Y**2)**4
        cross=r*H*J2/Z**3
        lin=r*4*w/3*(J1-1)/Z**2
        hi0=2*r
        hi1=2*r*(T*T+2*T/z+2/z**2)
        if q:
            hi0=min(hi0,2/(q*T))
            hi1=min(hi1,(T+1/z)/q)
        tail=hi0*expneg(a*T)/(C*a)+hi1*P*expneg(z*T)/z
        total+=hi((M*(pos+cross)+C*sq+lin+tail)*n/(n*n+i*i))
    return hi(4*total/pi**2)

if __name__=='__main__':
    for a,b,C in [(500,600,500),(600,650,1000),(650,707,1100),(707,750,1500),
                  (750,800,2100),(800,830,2400),(830,850,2500),(850,875,2600),
                  (875,890,2600),(890,900,2600)]:
        print(a,b,float(max(angular(Q(i,1000),Q(min(i+5,b),1000),Q(C,100000)) for i in range(a,b,5))))
