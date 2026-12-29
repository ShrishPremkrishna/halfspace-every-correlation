"""Section 7: scalar prices and the one-variable bounds."""
from arith import *

def price(n,b):
    N=5
    e=moment_errors(b,N)
    y=I('3.4'); d=I('.49')
    ans=xi=I(0)
    for j in range(7,n,2):
        a=K*pmax(scalar(j,N),b)/b**2
        v=2*K*sum(abs(monomial(j,h))*e[h] for h in range(1,j//2+1))
        c=2*kap*(monomial(j,0)+df(j-2)*pmax(gen(1,j//2),b,True))
        u=kap*legendre(j)*I('.27')
        w=8*kap*(-y*y/(2*d*d)).exp()*sum(
            abs(monomial(j,h))*y**(2*h+1)/(1-(2*h+1)*d*d/(y*y))
            for h in range(1,j//2+1))/I('.02')**2
        p=t**(j-1)*beta(n,j)/beta(n,7)
        ans+=p*(a+v+u+w)
        xi+=p*c
    print(n,'B',ans,'xi',xi)
    less(ans,'.00382' if n==8 else '.00460')
    less(xi,'.05')

def point():
    
    def positive(p,x):
        n=len(p)-1
        for i in range(n+1):
            assert sum(p[j]*F(comb(i,j),comb(n,j))*x**j for j in range(i+1))>=0
    y=F(342,100)
    assert sum(abs(FT(i,0))*y**(i-3) for i in range(3,24))+2*y**21/fac(24)<F(41,1000)
    p=[F(0)]*17
    for i in range(10):
        for j in range(8):
            p[i+j]+=F((-1)**j,fac(i)*6**i*fac(2*j+1))
    p[0]-=1
    p[2]+=F(8,1000)
    positive(p,y)
    p=[0,0,F(1,15),-F(1,3)/F(314,100),F(2,45)+F(1,30)-F(1,24),
       F(1,30)/F(314,100),-F(1,315)-F(1,225),-F(1,840)/F(314,100),F(1,3150)]
    positive(p,F(8,10))
    less(I('3.42')**2,2*(pi/2)**4)
    less((kap+I('.27')*I('.13')**2)*(1-I('.49')**2/2),1/I(2).sqrt())

if __name__=='__main__':
    point()
    for n,h in [(12,45),(10,100),(8,130)]:price(n,I(h)/1000)
