"""Balanced regular orthant integrals, n=100; see spherical-covering-upper100.txt."""
from pathlib import Path
import sys
from flint import arb as A, arb_poly as P, arb_series as S, ctx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'probe55'/'sharp'/'extended'/'solver'))
from mom import Rec
from graph3 import ALL3,COUNT3,KAPPA3
if not __debug__: raise RuntimeError('Use Python with assertions')
ctx.cap=62
ctx.prec=640
pi=A.pi()
ks=range(0,101,2)

def step(c,r,J,initial):
    """Schlaefli series in (a-c)/r for X_k, and Cauchy majorants."""
    polys=[];bounds=[]
    for k,y in zip(ks,initial):
        b=1+(k-1)*c; br=r*(k-1)
        den=(b-abs(br)).sqrt()
        m=abs(y)*b.sqrt()
        if k:
            a=1+(k-2)*c; ar=r*(k-2)
            f=k*(k-1)*r/(4*pi)
            m+=f*bounds[-1]/((a-ar)*den)
            wt=f/(a*b);geom=ar/a
        x=[y];h=A(0);slope=br/(2*b)
        for j in range(J):
            if k: h=prev[j]-geom*h
            x.append(-(slope*(2*j+1)*x[j]+(wt*h if k else 0))/(j+1))
        prev=x
        polys.append(P(x));bounds.append((m/den).upper())
    return polys,bounds

def advance(c,r,u,initial):
    J=340
    poly,M=step(c,r,J,initial)
    h=abs(u)
    assert h<A('.35')
    tail=h**(J+1)/(1-h)
    return [p(u)+A(0,m*tail) for p,m in zip(poly,M)]

def prices(start,end):
    c=A(0)
    state=[[A(1)/2**k for k in ks],[A(2*k)/2**k for k in ks]]
    for k in range(start,end):
        kc=k+A('.5');target=(kc-1)/99
        while True:
            r=(c+1/A(99))*A('.85')
            u=(target-c)/r
            last=u<A('.34')
            if not last: u=A('.30')
            state=[advance(c,r,u,vals) for vals in state]
            if last: break
            c=c+r*u
        c=target
        series=[step(c,1/A(99),ctx.cap-1,y)[0] for y in state]
        yield k,Price(kc,series)

class Price:
    def __init__(self,kc,series):
        self.k=kc
        a=S([(kc-1)/99,1/A(99)])
        mu=1-a
        # A common multiple of all raw moments retains base dimensions in Rec.
        self.d0=series[0][-1][0]
        self.d1=series[1][-1][0]-100*self.d0
        assert self.d1>self.d0>0
        self.ratio=self.d1/self.d0
        pref=(S([1,1/kc])**50)*(mu[0]/mu)**49*(mu[0]/mu).sqrt()/self.d0
        base={}
        for j in range(50,46,-1):
            y,z=[S(v[j].coeffs())*pref for v in series]
            base[2*j]=(y,z-2*j*y)
            pref*=mu/(2*pi)
        rec=Rec(100,mu,base)
        self.data=[]
        for index,raw in enumerate([rec.m0,rec.m1]):
            factor=self.ratio if index else A(1)
            def mom(p):
                return raw(p)/factor
            m22=mom((2,2));m211=mom((2,1,1));m1111=mom((1,)*4)
            E=m22-2*m211+m1111
            L=E+98*(m211-m1111)
            cube=[sum(mom(p)*v for p,v in KAPPA3[name].items())*COUNT3[name]/8 for name in ALL3]
            self.data.append([P(t.coeffs()) for t in [base[100][index]/factor,E,L,*cube]])
        self.a,self.b=[v[0] for v in self.data]
        self.ap,self.bp=self.a.derivative(),self.b.derivative()
        self.err=A(0,'1e-20')
        assert kc>=A('10.5') and kc<A(36)
        assert 2**125/(kc**ctx.cap*(1-1/kc))<A('1e-20')
    def psi(self,x):
        u=x-self.k
        a=self.a(u)+self.err;b=self.b(u)+self.err
        return 100+self.ratio*b/a
    def dpsi(self,x):
        u=x-self.k
        a=self.a(u)+self.err;b=self.b(u)+self.err
        ap=self.ap(u)+self.err;bp=self.bp(u)+self.err
        return self.ratio*(bp-a**(-1)*ap*b)/a
    def moments(self,x):
        u=x-self.k
        out=[]
        for v in self.data:
            den=v[0](u)+self.err
            assert den>0
            entries=[]
            for p in v[1:]:
                r=(p(u.mid())/v[0](u.mid())).mid()
                entries.append(r+((p-v[0]*r)(u)+(1+abs(r))*self.err)/den)
            out.append(entries)
        return out

