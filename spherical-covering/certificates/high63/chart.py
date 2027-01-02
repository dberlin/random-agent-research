from jet import Price, A,P,ctx,targets
from pathlib import Path
from math import log2,ceil
from functools import lru_cache
import json

@lru_cache(None)
def rows(par,i):
    path=Path(__file__).resolve().parent/'seeds'/f'{par}-{i}.json'
    with path.open() as f:return [[A(z) for z in row] for row in json.load(f)]


def price(n,i):
    ctx.prec=144
    b=1000+4*i*(n-1);half=A(2*(n-1))/1000+A('.09')
    cap=ceil((.80*n+115)/log2(b/(2000*float(half))))
    return Price(n,b,[row[:n//2+1] for row in rows(n%2,i)],cap,half)


def bern(poly):
    return poly(A(0,1))


def quotient(a,b):
    val=(a[0]/b[0]).mid()
    q=a-val*b
    for size in (1,2,4,8,16):
        lo=None;hi=None
        for j in range(size):
            u=A((2*j+1-size)/size,1/size)
            den=b(u)
            if not den>0:break
            diff=q(u)/den
            assert diff.is_finite()
            lo=diff.lower() if lo is None else min(lo,diff.lower())
            hi=diff.upper() if hi is None else max(hi,diff.upper())
        else:
            if size==16 or hi-lo<abs(val)/8:
                return val+lo.union(hi)
    raise ArithmeticError('division')


def normalized(p,u):
    # power (1+u)^p on the unit interval with binomial truncation
    L=21
    v=A(1);co=[v]
    for i in range(L):
        v*= (p-i)/(i+1);co.append(v)
    z=sum(abs(x) for x in u.coeffs())
    assert z*(1+p/(L+1))<A('.45')
    return P(co)(u)+A(0,2*abs(v)*z**L)


def center(n,k):
    a=A(n-1)/2;b=A(n)/2;h=A('.5');al=A(n-1)/n
    c=((k-1)/(n*(k+1)).sqrt()).mid()
    for i in range(5):
        d=1-c*c
        M=d.beta_lower(b,h)/2
        H=d**b/(n*M);G=H-c
        F=1-al*c/H
        slope=al*(1-n*c*G/d)/H
        if i!=4:c=(c+(F-1/k)/slope).mid()
    v=(1/(slope*k*k)).mid()
    I=d.beta_lower(a,h)/2
    return c,v,I,M,(A.pi().sqrt()*a.gamma()/b.gamma())


def concentration(p,k,w):
    n=p.n;al=A(n-1)/n;t=A(1)/n;N=A(n)
    c0,v,I0,J0,Itot=center(n,k)
    v*=w;d0=1-c0*c0
    c=P([c0,v]);K=P([k,w]);d=1-c*c;u=P([0,-2*c0*v/d0,-v*v/d0])
    assert c0-v>0 and c0+v<A('.75')
    def build(e,I):
        f=d0**e/((2*e)*I)
        B=1-(2*e*f*v/d0)*normalized(e-1,u).integral()
        return f*normalized(e,u),B
    a,b=build(A(n-1)/2,I0);f,g=build(N/2,J0)
    E=f-al*c*g;den=g*t-c*E
    R=a-c*b;S=f-c*g
    assert all(y[0].is_finite() and y[0]>0 for y in (a,b,f,g,E,den,R,S))
    poly=K-p.k
    assert abs(bern(poly))<p.half
    p0=p.a(poly)+p.err;p1=p.b(poly)+p.err
    price0=(n*p0+p.ratio*p1)*(I0/Itot)*b
    common=K*den*b
    numerator=(price0-n*p0)*common+n*p0*a*(f-K*E)
    denominator=p0*common
    Delta=quotient(numerator,denominator).upper()
    h=quotient(a,b);H=quotient(f,g);gap=quotient(R,b)
    ell=quotient(a*E,b*f)
    L=quotient(f*R,a*g*d)
    k1=quotient(b*g*d*t-f*R,b*g*d)
    k2=quotient(b*g*t-a*E,b*g)
    slope=k2/(H*gap);C=quotient(f*b,den*a)
    assert all(x.is_finite() and x>0 for x in (h,H,gap,ell,L,k1,k2,slope,C,Delta))
    assert 1/gap>C*(n+1)/(2*n*n*h)
    Q=C*h*h*slope
    eta=(Delta/Q).sqrt();assert eta<1
    loss=eta
    for _ in range(2):loss=loss.min(Delta/(4*Q*(1-loss)))
    fac=(Delta/(1-loss)).sqrt();assert fac**2/Q+eta<1
    el=(slope*Delta/C).sqrt();nu=(2*al).sqrt()
    disp=(((Delta/C).sqrt()+N.sqrt()*el)/(n*ell))**2
    return (c0-v,c0+v,h,H,gap,ell,L,k1,k2,C),(fac,el,nu,disp,Delta)
