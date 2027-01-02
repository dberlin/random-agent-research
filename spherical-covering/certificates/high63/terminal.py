from math import prod,factorial as fac,comb
from functools import lru_cache
from jet import A,P
import graph4 as g

@lru_cache(None)
def contracts(n,d):
    @lru_cache(None)
    def power(p,j):
        if j==0:return prod(fac(i) for i in p)
        total=0
        for i in {0,*p}:
            q=list(p)
            if i:q.remove(i)
            q.append(i+2)
            mult=p.count(i) if i else n-len(p)
            total+=mult*power(tuple(sorted(q,reverse=True)),j-1)
        return total
    def row(deg):
        return [A(sum(c*power(p,j) for p,c in g.KAPPA[deg].items()))*n**j/prod(range(n+8,n+8+2*j)) for j in range(d+1)]
    return [row(g.DEG[name]) for name in g.ALL]


def quartic(n,k,top,dis,nodes):
    alpha=(n-top)/((n-1)*top);e=A(n)/2+4
    def eval_at(z):
        if z==0:return A(1)/24,-e*alpha/30
        x=alpha*z
        val=sum(comb(3,i)*(-1)**(3-i)*(1-(1+x)**(1+i-e))/(e-1-i) for i in range(4))/(6*x**4)
        return val,((1+x)**-e/6-4*val)/z
    poly=P([]);basis=P([1]);X=P([0,1])
    for z in [A(0),*nodes]:
        f,d=eval_at(z)
        poly+=basis*((f-poly(z))/basis(z))
        if z!=0:
            poly+=basis*(X-z)*((d-poly.derivative()(z))/basis(z))
            basis*=X-z
        basis*=X-z
    poly=poly(X-1)
    scale=prod(range(n,n+8,2))/A(prod(range(n,n+8)))*(n/k)**4
    scale*= (1+(n-k)/((n+1)*k))**(e-4)*(1-n*dis/k)**-e
    return [abs(scale*g.COUNT[name]*sum(poly[j]*m for j,m in enumerate(row))/16) for name,row in zip(g.ALL,contracts(n,2*len(nodes)))]


def pair(t):
    a=A(t)/2;e=(-a).exp()
    q=(a-2+(a+2)*e)/a**3
    return (e-1+a)/a**2+a*q,q


def comparison(n,k,top,cost,F,N,nodes):
    q=quartic(n,k,top,cost[-2],nodes)
    c0,c1=F;models=[]
    for t in range(4,24):
        p,v=pair(t)
        ae,al=[(p*y-x/2).lower() for x,y in zip(c0[:2],c1[:2])]
        cu=[abs(v*y-x/6).upper() for x,y in zip(c0[2:],c1[2:])]
        models.append((ae,al,cu))
    worst=None;rt=A(2).sqrt();r=A(n-2).sqrt()
    a1,a2,a3,a4,a5,a6,*_=cost
    for j in range(N):
        x=r*j*j/(N*N);y=r*(j+1)**2/(N*N)
        beta=2-y*y/n-rt*a1-a2*x*x-a3*y
        assert beta>0
        sig=(beta+a4*a4).sqrt()-a4
        assert sig>0
        b=(a5/sig+a6*y/(sig*sig)).upper()
        m=b.min((n-k+n*cost[-2])/(n-1));B=b*b;M=m*m
        z=y*y
        D=[2*m,(B+M-4*B/n).sqrt()*y,b*y*z,2*rt*b,rt*b*z]
        quart=[2*M,rt*m*b*y,B+M,B,2*B*y,B*z,B*z,4*B,B*y,2*B*z,B*z*z,B*y*z*rt,4*B,2*B*z,B*z*z]
        Q=sum(a*v for a,v in zip(q,quart))
        best=None
        for i,(ae,al,cu) in enumerate(models):
            L=(ae+(al-ae)*x*x/(n-2)).min(ae+(al-ae)*z/(n-2))
            C=sum(a*z for a,z in zip(cu,D))
            val=(L-C-Q).lower()
            assert val.is_finite(), (n,k,j,i)
            if best is None or val>best[0]:best=(val,j,b,L,C,Q,i)
        if worst is None or best[0]<worst[0]:worst=best
    return worst
