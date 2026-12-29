"""Section 6: fourth sums B <= .02^2, with the cutoff growing as B decreases."""
from arith import *
from tilt import tail

l=I('.91')
m=I('.24')
rho=I('1.16')
nu=200

def prelim():
    s=I('.02')
    f=sum(I(abs(FT(i,0))) for i in range(2,24))+2*one/fac(24)
    g=sum(I(abs(FT(i,1))) for i in range(1,24))+2*one/fac(24)
    less(f,'.11');less(g,'.4')
    less(f.exp()-1-one/12,'.033')
    # the means of Y and of its square for k b <= .4
    less((I('.11')+I('.16')).exp()-1,'.4')
    less((I('.22')+I('.96')*I('.4')).exp(),'1.85')
    # upper prices for the three integrals, after u=1/sqrt(s)
    less(I('.91'),(1-one/24)**2)
    less(I('.31'),(pi-2*pi/I('2.27'))*(1-(pi-2*pi/I('2.27'))**2/6))
    less(1/(2*pi*(1-l)*I('.91')).sqrt()+3/(s*pi)*(-(1-l)*I('.31')**2/(2*s*s)).exp(),'1.4')
    less(kap*(I('2.27')**2/24+one/12+I('.105')*s)+K*((-I('.455')/s).exp()*s*s.sqrt()/I('.91')+3*(-I('.31')**2/(2*s*s)).exp())/s**2,m)
    less((I(2).sqrt()*K*((-I('.2275')/s).exp()*s/I('.455')+3/s*(-I('.31')**2/(4*s*s)).exp()))/s,'.0001')
    less(I('2.27')**2/24,'.22')
    less(moment(s)[0]+3*kap*(-one/(2*s)).exp()/s.sqrt(),'.025')
    assert F('.033')+F('.025')<=F('.058')
    less(I('.4')*s,I('.09')**2)
    # the missing part of the Gaussian integral and the lower bound of e_S, for k >= 3
    less(I('.48')*I('.52')*I('.56')*I('.6'),'.084')
    less(I('.12')+I('.22')/5+I('.084'),'.25')
    # normal distance
    less((kap+m*s*s)*(1-I('.49')**2/2),1/I(2).sqrt())
    less(2*m/kap,I('.78')**2)
    less((1+5*I('.8')**2/pi**2)*2/3,I('.94')**2)
    for a,b in [('.49','7'),('.14','3')]:
        less(I('.78')+I('.94')*(1+(2*s.sqrt()+I(a))*I(b)),I(b))
    # x-kappa: 2 kappa times this sum is at most .013 kappa
    less(sum(I(comb(2*i,i))/16**i for i in range(3,24))+I(1)/4**22+I('.4')*sum(df(2*i-1)*s**i/4**i for i in range(3,24)),'.0065')
    less(I('.013')*kap,4*rho/(64*l**7))
    # the values of g_k, and the prices of e^2 and z^2
    g=lambda k:1/(one/rho*(2*l)**max(0,7-k)/(2*l)**max(0,k-7)+one/nu)
    q=I('.28')
    less('1.1533',g(7));less('3.73',g(9))
    for k,(x,y) in price.items():
        if k<7:
            less(1/q+1/g(k),y);assert x==F('.28')
        else:
            c=1/(g(k)-1)
            less((1+c)*(1+q),x);less(c+(1+c)/q,y)
    less(3*I('1.85')/I('14.4')**2,'.027')
    less(tail(one,one,20)*t**20/I('.01')**2,'.0013')

price={3:(F('.28'),F('13.04')),5:(F('.28'),F('6.44')),7:(F('9.64'),F('33.42')),9:(F('1.76'),F('5.28'))}

def sums():
    """The sums over the degrees. All use 2^(1-k) gamma_k = K g_k and a geometric tail of ratio 1/2 from k = 17 on."""
    def total(f,start):
        z=I(0)
        for k in range(start,18,2):z+=(2 if k==17 else 1)*gauss(k//2)/K*t**(k-1)*f(k)
        return z
    # ratio of the terms for k+2 and k, k >= 17: at most 1/4 times the growth of the factor
    grow=lambda f:all(f(k+2).h<=2*f(k).l for k in range(17,41,2))
    e=lambda k:I(price[min(k,9)][0]);z=lambda k:I(price[min(k,9)][1])
    u=lambda k:k**3*(e(k)/(9*I('.94')**(k+2))+z(k)/96)
    v=lambda k:(k-1)*u(k)+(k*(k+2))**2*(e(k)/16+I('.027')*z(k))
    # beyond 41 the growth of k^2(k+2)^2 and k^3(k-1) is smaller, (43/41)^4/.94^2 < 2
    less((I(43)/41)**4/I('.94')**2,2)
    for f in (u,v):assert grow(f)
    less(total(u,3),'.86');less(total(v,3),'13.65')
    less(total(lambda k:I(k*k*(k-1)),5),'.7902')
    less(total(lambda k:I(k*k*(k-1)*(k-2))/2,5),'1.681')
    less(total(lambda k:I(k*(k+2)*(k+4)),1)*2*I('.4')/(64*I('.9')),'.2995')
    b=2/I(3).sqrt()
    a1=b/3-one/4-3*one/32
    a2=b/3-3*one/16
    less(a1,'.0412');less(a2,'.1975');less(a1+a2+b*3/2,'1.971')
    less(2*I('1.971')*I('.058')+I('.7902')/6+I('.2995'),'.66')
    less(I('1.681')/6,'.2802')
    # odd h >= 3: 2(2h-1)!!/(2h)!! 3^(-h) times 2/sqrt 3, ratio below 1/50
    less(b*2*I(5)/16/27/(1-one/50),'.09')

def prices(s,limit):
    main=4*rho*I('1.4')*m/(64*l**7)+nu*I('.0001')**2
    sq=K*(I('.86')*s+I('13.65')*s*s)
    M=K*(I('.66')+I('.2802')*s)*s
    D=2*kap*(I('.0412')/6*(I('.06')+174960*s**4)+I('196.83')*s**5)
    total=main+sq+M+D+I('.0013')
    print(s,main,sq,M,D,'sum',total)
    less(total,limit)

if __name__=='__main__':
    prelim()
    sums()
    prices(I('.002'),'.0512')
    prices(I('.02'),'.0724')
    print('small fourth sums passed')
