"""Section 3: the tilt at one half. Section 4: the comparison at nine tenths."""
from arith import *

q=I('.9')
p=one/20
d=p.sqrt()

def arcs(z):
    return sum(gauss(i)*z**(2*i) for i in range(12))+box(0,gauss(12)*z**24/(1-z**2))

jd=arcs(d)
jq=(1-2*d*jd)/q

def tail(q,jq,n):
    return jq-sum(gauss(i)*q**(2*i) for i in range(n//2))

def eta(s):
    y=kap-I('.126')*s**2/p
    less(0,y)
    h=(s**2*kap+(s**3*(K-y**2)).sqrt())/p
    w=kap/6*(3*y-(3+17*s**2).sqrt()-(1+p)*h)-((1-y**2)*(I('.02')+p*p*(1-K))).sqrt()
    return 2*d/q*(jd-kap*y-p*w)

def fee(n,s):
    return (t/q)**n*(eta(s)+tail(q,jq,n))-tail(t,J,n)

def rate(s):
    return I('.074')-I('.14')*mx(0,s-I('.13'))

def prelim():
    # Characteristic inequality at p=1/3 and 3/8 on [0,4].
    
    def atan(q):
        a=sum(F((-1)**h,(2*h+1)*q**(2*h+1)) for h in range(16))
        return box(a,a+F(1,33*q**33))
    p0=16*atan(5)-4*atan(239)
    assert pi.l<=p0.l<=p0.h<=pi.h and K.l<=(2/p0).l<=(2/p0).h<=K.h
    for P in [F(1,3),F(3,8)]:
        # derivative divided by z, multiplied by 1-P+P cos(z), variable z^2
        a=[1]+[P*(-1)**i/fac(2*i) for i in range(1,12)]
        b=a+[F(0)]
        for i,v in enumerate(a):b[i+1]+=(3*P-1)*v/6
        for i in range(11):b[i]-=F((-1)**i,fac(2*i+1))
        for i in range(13):
            assert sum(b[j]*16**j*F(comb(i,j),comb(12,j)) for j in range(i+1))>=0
    less(4,I('1.5').exp())
    # cosh price and third moments
    for j,v in enumerate(['.7358','1.6241','1.3443'],1): less([0,2,3,1][j]*(I(j)*I(-1).exp())**j,v)
    less(I('.28')*I('2.25')/I('1.28'),'.493')
    less(I('.493')**2,'.244')
    a,b=moment(I('.493'))
    less(I('.28')*I('1.35').sqrt(),t-(6*a-2*one/15)*I('.493')-b*I('.244'))
    a,b=moment(I('.28'))
    less((J-K)*4-gauss(1)+K/3*((1+6*a-2*one/15)*I('.28')+b*I('.28')**2)*I('.28')**2,'.01946')
    less(t**6*tail(one,one,6)-tail(t,J,6),'.00274')
    less(0,eta(I(0)))

@cache(None)
def props(i,j,kind):
    s=box(I(i)/100000,I(j)/100000)
    c=I('.045') if kind==1 else I(0)
    B=s*s
    L=1+s/2
    Xl=1+4*s/5
    Xu=1+s
    bu=1-3*c*(1+2*s)
    bl=bu-3*c*s/8
    low=Xl*bl**2-4*c*bu*B
    less(0,low)
    b=rate(s) if kind==1 else I('.057') if kind==0 else I('.00274')/B
    R=I('.26')-I('.15')*s
    return s,c,B,L,Xl,Xu,bu,bl,low,b,R,kap*L*(1-2*c*L.sqrt())

def gap(i,j,h,k,kind):
    s,c,B,L,Xl,Xu,bu,bl,low,r,R,F0=props(i,j,kind)
    z=box(I(h)/10000,I(k)/10000)
    a=z/2
    w=(1+a)**2/(1+a*a)
    H=4-3*(1+a)*(1+3*a)/(1+a*a)
    D=(3-a)**2*(1+a)**2/(1+a*a)**2
    X=1+s/(1+a*a)
    b=1-3*c*(1+s*(2+a)/(1+a*a))
    M=L+s*(1+a)/2
    A=(1+a)*(1-3*a)
    E=A+2*(1+a)**3-I('.28')*(1+a)**4
    F=kap*(L+c*(3*L*s*(1+a)/2-B*E-2*M*M.sqrt()))
    less(0,F)
    u=Xu*b*b-s*a*a/(1+a*a)*bl**2-2*c*B*w*H*box(bl,bu)+9*c*c*B*D*Xu
    u+=c*c*s**3*w*z*(H**2-9*D)+24*c*c*(X**3-3*B*Xl*w*w+2*s**3*z*w**3)
    u=(one/4).exp()*(u-low*z*z/41)
    # (F-G)/s after cancellation
    v=L.sqrt();y=M.sqrt()
    t0=v/(2*(1+v))
    e=3*t0-(1+a)/2*(2*y+v)/(y+v)**2
    diff=kap*(t0+c*s*((1+a)/2*e-E)-s*mx(0,-A)*(1+6*c*L)/(24*L*v))
    if kind==1:
        diff-=4*c.sqrt()*(I('.7358')+I('1.6241')*c+I('1.3443')*c**2)*((s/2-1)/(2*c)+B/(24*c*c)).exp()/s
    Q=J+r*B
    return diff-F*3*r*s/(2*Q)-(r/(2*R)).sqrt()*(u-(2*F*F0-F0*F0)/Q+R)

def verify(i,j,h,k,kind):
    if gap(i,j,h,k,kind).l>0:return 1
    if j-i>1 and (j-i>=(k-h)//2 or k-h<=1):
        m=(i+j)//2
        return verify(i,m,h,k,kind)+verify(m,j,h,k,kind)
    assert k-h>1,(i,j,h,k,kind,gap(i,j,h,k,kind))
    m=(h+k)//2
    return verify(i,j,h,m,kind)+verify(i,j,m,k,kind)

def poisson():
    less(kap*(one/8+3*one/128),'.126')
    def check(i,j):
        y=I(i)/1000
        u=one
        f=I(0)
        for k in range(10):
            f+=u*(1+y/(2*k+2))
            u*=y*y/(4*(k+1)**2)
        if (I(j)/1000*(kap-y.sqrt()*(-y).exp()*f)).h<I('.126').l:return 1
        assert j-i>1
        m=(i+j)//2
        return check(i,m)+check(m,j)
    return check(0,4000)

def big(i,j):
    l=I(i)/100000;h=I(j)/100000
    if fee(6,h).h<(rate(h)*l*l).l:return 1
    assert j-i>1,(i,j,fee(6,h),rate(h)*l*l)
    m=(i+j)//2
    return big(i,m)+big(m,j)

if __name__=='__main__':
    prelim()
    print('Poisson',poisson(),'secant',big(13000,28000))
    for k,(l,h) in enumerate([(0,200),(200,28000),(28000,100000)]):
        print('tilt',l,h,verify(l,h,0,10000,k))
