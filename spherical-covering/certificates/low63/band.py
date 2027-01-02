"""Arguments: n, first and last integer K band starts, chi cells, exit mesh multiplier."""
import sys
from exit import concentration,radius,segment,n,over,M as mesh
from price import A,P,prices
import graph4 as g
from math import factorial as fac,prod,comb
from functools import lru_cache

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

nodes=[A(0),A('.81'),A('1.33')]
@lru_cache(None)
def contract(deg):
    return [A(sum(c*power(p,j) for p,c in g.KAPPA[deg].items()))*n**j/prod(range(n+8,n+8+2*j)) for j in range(5)]

def quartic(k,dis):
    # h(z) = integral theta^3/6 (1+alpha*z*theta)^(-(n+8)/2) dtheta.
    # Upper trapezoids for the inverse power, preserving the theta^3 weight.
    top=k+1+over  # includes displacement into next K interval
    alpha=(n-top)/((n-1)*top)
    def eval_at(z):
        f=d=A(0)
        for j in range(13):
            a=A(j)/12;b=alpha*a;w=A(0)
            for step in (-1,1):
                if 0<=j+step<=12:
                    w+=sum(comb(3,t)*a**(3-t)*(A(step)/12)**t/((t+1)*(t+2)*72) for t in range(4))
            v=1+b*z;term=w*v**(-A(n+8)/2)
            f+=term;d-=A(n+8)/2*b*term/v
        return f,d
    poly=P([]);basis=P([1]);X=P([0,1])
    for j,z in enumerate(nodes):
        f,d=eval_at(z)
        poly+=basis*((f-poly(z))/basis(z))
        if j:
            poly+=basis*(X-z)*((d-poly.derivative()(z))/basis(z))
            basis*=X-z
        basis*=X-z
    poly=poly(X-1)
    scale=prod(range(n,n+8,2))/A(prod(range(n,n+8)))*(n/A(k))**4
    scale*= (1+(n-k)/A((n+1)*k))**(A(n)/2)*(1-n*dis/k)**(-A(n+8)/2)
    return [scale*g.COUNT[name]*sum(poly[j]*m for j,m in enumerate(contract(g.DEG[name])))/16 for name in g.ALL]

def pair(t):
    a=A(t)/2;e=(-a).exp()
    q=(a-2+(a+2)*e)/a**3
    return (e-1+a)/a**2+a*q,q
pairs=[pair(t) for t in range(5,21)]

def costs(k,cost,N):
    q=quartic(k,cost[-2]);fl=[]
    assert len(q)==15
    for j in range(N):
        x=A(n-2).sqrt()*j/N;y=A(n-2).sqrt()*(j+1)/N
        b=radius(cost,x,y)
        m=b.min((n-k+over)/(n-1));B=b*b;M=m*m
        t=A(2).sqrt();z=y*y
        cubic=[2*m,(B+M-4*B/n).sqrt()*y,b*y*z,2*t*b,t*b*z]
        quart=[2*M,t*m*b*y,B+M,B,2*B*y+2*B*z/n,B*z,B*z,4*B,B*y,2*B*z,B*z*z,B*y*z*(t+y/n),4*B,2*B*z,B*z*z]
        Q=sum(abs(a)*v for a,v in zip(q,quart))
        fl.append((x*x/(n-2),y*y/(n-2),b,cubic,Q))
    return fl

def comparison(F,fl):
    c0,c1=F
    models=[]
    for p,q in pairs:
        ae,al=[(p*y-x/2).lower() for x,y in zip(c0[:2],c1[:2])]
        cu=[abs(q*y-x/6).upper() for x,y in zip(c0[2:],c1[2:])]
        models.append((ae,al,cu))
    worst=None
    for j,(u,v,b,D,Q) in enumerate(fl):
        best=None
        for i,(ae,al,cu) in enumerate(models):
            L=(ae+(al-ae)*u).min(ae+(al-ae)*v)
            C=sum(a*z for a,z in zip(cu,D))
            val=(L-C-Q).lower()
            assert val.is_finite(), (j,i)
            if best is None or val>best[0]:best=(val,j,b,L,C,Q,i)
        if worst is None or best[0]<worst[0]:worst=best
    return worst

def check(start,last,N=160):
    assert 7<=start<=last and last+1.5<n/2 and N>0
    ok=True;prev=None
    for k,p in prices(start,last+2):
        row=[]
        if prev is not None:row.append(comparison(p.moments(segment(A(k),A(k)+over)),prev))
        if k<=last:
            cost=concentration(p,k)
            prev=costs(k,cost,N)
            for j in range(4):
                row.append(comparison(p.moments(segment(k+A(j)/4,k+A(j+1)/4)),prev))
            print(n,'coefficients',k,*[round(float(x),7) for x in cost])
        worst=min(row,key=lambda z:z[0])
        print(n,k,'margin,chi index,R,lead,cubic,quartic,pair',*[round(float(x),8) for x in worst],flush=True)
        if not worst[0]>0:
            print('REFUSED',n,k,flush=True)
        ok=ok and worst[0]>0
    assert ok
    print('PASS n',n,'K',start,last+1,'N',N,'mesh',mesh)

if __name__=='__main__':check(*map(int,sys.argv[2:5]))
