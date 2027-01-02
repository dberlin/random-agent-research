"""Schlaefli data on common charts for a whole block of dimensions."""
from flint import arb as A, arb_poly as P, arb_series as S, ctx
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'probe55'/'sharp'/'extended'/'solver'))
from mom import Rec
from graph3 import ALL3,COUNT3,KAPPA3
if not __debug__: raise RuntimeError('Assertions must be enabled')


def targets(n):
    return next(i for a,i in [(300,300),(200,310),(150,325),(100,340),(80,350),(60,360),(50,370),(40,380)] if n>=a)*n


def charts(dims,bands):
    # bands is a dictionary {n:[central K values in thousandths]}
    top=max(dims); mm=range(top%2,top+1,2)
    assert all(n in mm for n in dims)
    ctx.prec=top*5+120
    pi=A.pi()
    J=top*4+100
    data=sorted([((A(b)/1000-1)/(n-1),n,b) for n in dims for b in bands[n]],key=lambda z:float(z[0]))
    c=A(0);state=[[(A(2*m) if j else A(1))/2**m for m in mm] for j in [0,1]]
    while data:
        r=((c+1/A(top-1))*A('.8')).mid();step=A('.265625')
        target=(c+r*step).mid();step=(target-c)/r
        assert step<A('.27')
        q=[]
        while data and data[0][0] < c+r*A('.27'):
            a,n,b=data.pop(0);x=(a-c)/r
            assert abs(x)<A('.27')
            q.append((x,n,b,[[],[]]))
        tail=step**(J+1)/(1-step)
        for j,y in enumerate(state):
            bound=A(0)
            for idx,m in enumerate(mm):
                B=1+(m-1)*c;Br=(m-1)*r;den=(B-abs(Br)).sqrt()
                M=abs(y[idx])*B.sqrt();f=m*(m-1)*r/(4*pi)
                if m>=2:
                    u=B-c;ur=Br-r
                    M+=f*bound/((u-ur)*den)
                    g=ur/u;w=f/(B*u)
                bound=(M/den).upper();assert bound.is_finite()
                slope=Br/(2*B);v=[y[idx]];h=A(0)
                if m>=2:
                    for l in range(J):
                        h=prev[l]-g*h
                        v.append(-(slope*(2*l+1)*v[l]+w*h)/(l+1))
                else:
                    for l in range(J):v.append(-slope*(2*l+1)*v[l]/(l+1))
                prev=v;poly=P(v)
                y[idx]=poly(step)+A(0,tail*bound)
                for x,n,b,res in q:
                    if m<=n:
                        z=poly(x)+A(0,bound*abs(x)**(J+1)/(1-abs(x)))
                        assert z.rel_accuracy_bits()>115,(n,m,b,j,z.rel_accuracy_bits(),c)
                        res[j].append(z)
        c=target
        for x,n,b,res in q:
            prec=ctx.prec
            yield n,b,res
            ctx.prec=prec


def taylor(n,c,data):
    # Triangular dependence: coeff at degree d requires dimensions n-2d,...,n.
    out=[];pi=A.pi()
    for row in data:
        seq=[]
        for m,y in zip(range(n+2-2*len(row),n+1,2),row):
            B=1+(m-1)*c;Br=A(m-1)/(n-1);u=1+(m-2)*c
            w=m*(m-1)/(4*pi*(n-1)*B*u);g=A(m-2)/((n-1)*u)
            slope=Br/(2*B);v=[+y];h=A(0)
            if m>=2:
                for l in range(min(ctx.cap-1,len(prev) if seq else 0)):
                    h=prev[l]-g*h
                    v.append(-(slope*(2*l+1)*v[l]+w*h)/(l+1))
            else:
                for l in range(ctx.cap-1):v.append(-slope*(2*l+1)*v[l]/(l+1))
            prev=v;seq.append(S(v))
        assert len(v)>=ctx.cap
        out.append(seq[-4:])
    return out


class Price:
    def __init__(self,n,b,data,cap,half):
        ctx.prec=160;ctx.cap=cap
        self.n=n;self.k=kc=A(b)/1000
        c=(kc-1)/(n-1);half=A(half)
        series=taylor(n,c,data)
        pi=A.pi();a=S([c,1/A(n-1)]);mu=1-a
        d0=series[0][-1][0];d1=series[1][-1][0]-n*d0
        assert d1>d0>0
        self.ratio=d1/d0
        pref=S([1,1/kc])**(n//2)*(mu[0]/mu)**((n-1)//2)/d0
        if n%2:pref*=S([1,1/kc]).sqrt()
        else:pref*=(mu[0]/mu).sqrt()
        base={}
        for j in range(4):
            y,z=[v[-j-1]*pref for v in series]
            base[n-2*j]=(y,z-(n-2*j)*y)
            pref*=mu/(2*pi)
        rec=Rec(n,mu,base);self.data=[]
        for index,raw in enumerate([rec.m0,rec.m1]):
            factor=self.ratio if index else A(1)
            def mom(p):return raw(p)/factor
            m22=mom((2,2));m211=mom((2,1,1));m1111=mom((1,)*4)
            E=m22-2*m211+m1111;L=E+(n-2)*(m211-m1111)
            cube=[sum(mom(p)*v for p,v in KAPPA3[name].items())*COUNT3[name]/8 for name in ALL3]
            self.data.append([P(t.coeffs()) for t in [base[n][index]/factor,E,L,*cube]])
        self.a,self.b=[v[0] for v in self.data]
        self.half=half
        rad=kc/2;ratio=half/rad
        assert kc<n*A('.42') and ratio<A('.5')
        error=3**(A(n)/2)*2**40*2**14*ratio**cap/(1-ratio)*(cap+2)/half
        self.err=A(0,error)
        assert error<A('1e-14'),(n,kc,cap,error)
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
