"""Rational checks for the bounds of B and x (Section 9 of the paper).
All scalar cells are closed. Requires the adjacent polar.py, no packages.
"""
from polar import Q, k, k0, K, K0, sqrt, root, hi, lo, expneg, pi, Pi, comb, factorial, cache, angular, add, scale, cert

assert __debug__
arc=[Q(comb(2*j,j),4**j*(2*j+1)) for j in range(96)]
@cache
def series(x,up):
    assert 0<x<=Q('.81')
    t=6 if up else 0
    for a in reversed(arc):
        t=(hi if up else lo)(a+x*t)
    return t
def const(r,R):
    u=(K*series(R*R,True)-Q(2,3))/(2*(2*R-1))
    v=(Q(2,3)-K0*series((1-r)/2,False))/(2*r-1) if r>Q('.5') else (K/root(Q('.75'))-Q(2,3))/2
    return hi(u+v),lo(K0*(series(r*r,False)-1))

def mask(r,R,g,G,p0,M,C):
    t=1-r;T=1-R
    z=k0*p0/G
    u0=min(M,(2*R-1)/(2*R))
    v=lo(r/(4*G*(1+(R/T-1)*u0-R/T*u0**2)*(2*R-1)))
    u=lo(k0*(1-Q(1,2)/(1-15*max(0,t/2-Q(1,6))**2)))
    w=C+t/r
    t0=max(0,k0*2/t*((1-3*t/2)/24-Q('.0042')*M/T))
    x=max(t0,u/w-z/(2*v*w*w))
    return lo(z*x+v*max(0,u-w*x)**2)

def seven_loss(low,up,M,C):
    b,e,c=low
    B,E,F=up
    t=b/3+e/2+5*c/8
    T=B/3+E/2+5*F/8
    y=e/20+c/8
    Y=E/20+F/8
    assert b>0 and e>0 and c>0 and 4*t*c/168>=Y**2
    W=hi(4*M/pi**2)
    J=hi(k*(2/pi)**5*expneg(pi**2/(8*M))/root(M)+(1+Q('28.4')*M/pi**2)/45)
    s3=3*(Q(3,144)+30*M/540+105*M*M/2025)
    s5=60*(Q(1,144)+6*M/540+15*M*M/2025)
    s7=2520*(Q(1,144)+2*M/540+3*M*M/2025)
    # Coefficients of D, F and B^2 (X, H, Z of the paper).
    X=4*E/5-2*c/3+max((6*J-Q(2,15))*T,(6*J-Q(2,15))*t)
    X+=max((120*J*W-Q(8,3))*Y,(120*J*W-Q(8,3))*y)+(112+5040*J*W**2)*F/168
    Z=-5*c/6+s3*T+s5*Y+s7*F/168
    H=34*F/21
    X+=B/3-2*e+2*F
    H+=2*E
    Z+=-e+2*F*(Q(5,6)+Q(5,8))
    S=(E+11*M*F/3)**2/b
    S0=(e+11*M*c/3)**2/B
    X+=S/2
    Z+=S-5*e*c*max(0,1-C-2*M)/(4*B)+25*F*F/(96*b)
    X+=Q(3,2)*E-5*c+25*F*F/(24*e)+Q(25,8)*F
    H+=15*F/2-20*3*e/40-140*5*c/112
    Z+=Q(9,8)*E+25*F*F/(6*e)+Q(75,16)*F
    H-=2*c*(7*(1-M)+5*(2-M))/6+S0*(2-M)
    H-=25*c*c/E*((4-6*M)/24+Q(1,6))
    n=min(0,H)
    return hi(M*max(0,X+M*(H+n))-n*M*M+C*max(0,Z))

def seven_step(r,R,C,a,z,uv,ek):
    M=min(Q('.628')**2,sqrt(C))
    t=1-r;T=1-R
    q=r*r;Q1=R*R
    g=Q(1,4)+a*(r-Q('.5'));G=Q(1,4)+a*(R-Q('.5'))
    # (1/2 q^j - g t^(2j-1))/(2r-1), j=1,2,3
    lower=[(1+r)/4]; upper=[(1+R)/4]
    for j in (1,3):
        lower.append(q*lower[-1]+T**j/4)
        upper.append(Q1*upper[-1]+t**j/4)
    v=[z**j*(lower[j]-a*t**(2*j+1)/2) for j in range(3)]
    V=[z**j*(upper[j]-a*T**(2*j+1)/2) for j in range(3)]
    def lin(w):
        return w[0]+3*w[1]/4+5*w[2]/8
    den=[z**j*q**(j+1) for j in range(3)]
    Den=[z**j*Q1**(j+1) for j in range(3)]
    f=lo(lin(v)/(2+lin(Den)))
    F=hi(lin(V)/(2+lin(den)))
    assert f>0
    amp=lo(Q(1,2)-(2*R-1)*F)
    assert amp>0
    low=[lo(x-F*y) for x,y in zip(v,Den)]
    up=[hi(x-f*y) for x,y in zip(V,den)]
    b,e,c=low
    t0=Q(1,4)+a/2
    gap=uv-(Q(2,3)-K)*t0/(2*G)-f*ek-K0*(b/6+3*e/40+5*c/112)
    assert gap>0
    fee=seven_loss(low,up,M,C)+(2*R-1)*up[0]**2*C/(9*amp)
    rate=mask(r,R,g,G,t0,M,C)-K*fee
    if rate<=0:return C
    return min(C,hi(gap/rate))

steps=[(Q(a),Q(z)) for a,z in [('.5','.1'),('.1','.5'),('.1','.5'),('.1','.65'),('.075','.75'),('.075','.9')]+[('.075','1')]*4+[('.05','1')]*2]
def seven(r,R,goal):
    C=Q('.628')**2
    uv,ek=const(r,R)
    for a,z in steps:
        C=seven_step(r,R,C,a,z,uv,ek)
        if C<goal: return C
    return C
rows=[(500,600,500),(600,650,1000),(650,707,1100),(707,750,1500),(750,800,2100),(800,830,2400),(830,850,2500),(850,875,2600),(875,890,2600),(890,900,2600)]
def slices(fn,l,r,goal,depth=0):
    if fn(l,r,goal)<goal:return 1
    assert depth<9,(l,r,fn(l,r,goal),goal)
    m=(l+r)/2
    return slices(fn,l,m,goal,depth+1)+slices(fn,m,r,goal,depth+1)
def log_test():
    # Lower bounds for the sparse log on the entire band. Work in x=u^2.
    w=[0]+[Q((-1)**(i+1),factorial(2*i)) for i in range(1,16)]
    square=add(*(scale(v,[0]*j+w) for j,v in enumerate(w)))
    cube=add(*(scale(v,[0]*j+square) for j,v in enumerate(w)))
    fourth=add(*(scale(v,[0]*j+cube) for j,v in enumerate(w)))
    # The constant, linear, quadratic terms cancel before splitting p.
    for i,j in [(5,8),(8,12),(12,17),(17,21),(21,25)]:
        p=Q(i,100);P=Q(j,100)
        f=add([0,Q(1,2),-(1-3*p)/24,Q('.0007')],scale(-1,w),
              scale(-p/2,square),scale(-P*P/3,cube),scale(-P**3/(4*(1-2*P)),fourth))
        assert not any(f[:3])
        for a in range(0,64,8):
            cert(f[3:],a,a+8)
    # (1-3p)/24 <= .85/24 < 64*.0007 after the polynomial interval
    assert Q('.85')/24<64*Q('.0007')
    # Third-moment tail allowance in the second step.
    M=Q('.416')**2
    J=k*(2/pi)**5*expneg(pi*pi/(8*M))/root(M)+(1+Q('28.4')*M/pi**2)/45
    assert Q('.21')+6*J<1
    print('log and third moment passed')

def start():
    for l,r,cap in rows:
        n=sum(slices(seven,Q(i,1000),Q(i+1,1000),Q(cap,100000)) for i in range(l,r))
        print('start',l,r,cap,n,flush=True)
if __name__=='__main__':
    log_test()
    start()

def sigma(R):
    return hi(R/root(1-R*R))
@cache
def xi(R,C):
    """Upper bound on (2 E chi error minus leading term)/(2 kappa sigma B)."""
    h=sqrt(sqrt(C))
    s=sigma(R)
    a=3*s/2
    # even Taylor upper polynomial for the decaying Gaussian
    u=-a*a/2
    b=0
    for i in range(22,-1,-1):
        b=Q(2,factorial(i)*(2*i+5)*(2*i+7))+b*u
    near=k*(Q('.035')*h*h*hi(k*a**5*b)+5*C/288)
    r=root(Q('9.869'))/(2*h)
    t=Q('1.4')/sqrt(C)
    v=2/sqrt(C)
    tail=(2/pi)**4*(expneg(Q('.33')*r*r)/(Q('.66')*r)+expneg(Q('.156')*t*t)/(Q('.312')*t))
    tail+=expneg(v*v/2)/(4*v**3)+sqrt(2*Pi)*C*(1+5*sqrt(C)/Q('9.869'))/24
    assert 3*h*s<pi
    return hi(near+Q('1.8')*K*s*s*tail)

@cache
def e3(r,R,C):
    h=sqrt(sqrt(C));M=h*h
    assert h<Q('.416')
    L=pi/(2*h*R)
    assert K*(L+1/L)*expneg(L**2/2)/(root(Q(6))*M)<Q('.002')
    m=1-2*R*R*M
    e=k/root(Q(6))*((1/(m*root(m))-1)/h+Q('2.55')*h*R**4)
    s=sigma(R)
    e+=K*s*s*expneg(pi*pi/(8*h*h*s*s))/(r**3*(pi/2)**2)+Q('.002')
    return hi(e)
def step14(r,R,C,cost):
    g=Q('.25')+Q('.05')*(r-Q('.5'))
    G=Q('.25')+Q('.05')*(R-Q('.5'))
    t=1-r;T=1-R
    a=lo((r*r+T*T-Q('.55')*t**3)/R**4)
    A=hi((R*R+t*t-Q('.55')*T**3)/r**4)
    b=lo(g*T/R**2);B=hi(G*t/r**2)
    L=lo(root(1-R**2)*(a+b)/2);U=hi(sqrt(1-r*r)*(A+B)/2)
    assert a>0 and b>0 and B<L*r*r and 5*k0*(a+b-25*B/3)>2*U/r
    uv,ek=const(r,R)
    gap=uv-Q('.55')*(Q(2,3)-K)/(4*G)-a*ek/2+B*K/6+4*B*k*Q('5.2')*expneg(Q('12.5'))
    w=mask(r,R,g,G,Q('.275'),sqrt(C),C)
    fee=B*e3(r,R,C)**2/(1-B/(L*r*r))+U/r*cost
    if w<=fee: return C
    assert gap>0
    return hi(gap/(w-fee))

caps=[(500,500),(480,400),(480,400),(480,400),(480,300),
      (450,245),(390,205),(330,165),(280,130),(250,110)]
report=[
    (8170,8170,8170,7475),(16944,10576,9490,7671),(24807,14482,12998,9220),
    (42538,19560,17561,11121),(81978,27006,20526,11370),(136918,34677,24449,12258),
    (183424,36985,25660,12057),(293144,41646,28197,12086),(399634,44141,28794,11546),
    (511643,46437,29481,11242)]
def last():
    assert len(rows)==len(caps)==len(report)==10
    assert rows[0][0]==500 and rows[-1][1]==900 and Q('.2661')**4>Q('.005')
    assert all(x[1]==y[0] for x,y in zip(rows,rows[1:]))
    for (i,j,x),(u,v),out in zip(rows,caps,report):
        assert 0<v<=500 and v<=u<=x<=2600
        n=0; gap=0;costs=[0,0,0]
        for a in range(i,j,5):
            r=Q(a,1000);R=Q(min(j,a+5),1000)
            for kx,(src,dst) in enumerate([(x,u),(u,v)]):
                if src==dst:continue
                C=Q(src,100000)
                A=angular(r,R,C)
                costs[kx]=max(costs[kx],A)
                charge=hi(A+2*k*sigma(R)*xi(R,C))
                n+=slices(lambda l,h,g:step14(l,h,C,charge),r,R,Q(dst,100000))
            C=Q(v,100000)
            A=angular(r,R,C)
            costs[2]=max(costs[2],A)
            gap=max(gap,xi(R,C)+A*sqrt(1-r*r)/(2*k0*r))
        if x==u==v:costs=[costs[2]]*3
        assert all(val*10**6<bound for val,bound in zip(costs+[gap],out))
        print('last',i,j,n,*out,flush=True)
        assert gap<Q('.0123')

if __name__=='__main__':
    last()
