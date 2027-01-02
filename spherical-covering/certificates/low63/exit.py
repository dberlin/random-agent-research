"""Concentration constants, see spherical-covering-low63.txt."""
from price import A,pi,n,sys
from functools import lru_cache
M=n*(int(sys.argv[5]) if len(sys.argv)>5 else 26)
assert M>=10*n
half=A(1)/2
alpha=A(n-1)/n
tau=1/A(n)
over=A('.15')
om=pi.sqrt()*(half*(n-1)).gamma()/(half*n).gamma()
om1=pi.sqrt()*(half*n).gamma()/(half*(n+1)).gamma()
def segment(a,b): return a.union(b)

def point(c):
    d=1-c*c
    I=d.beta_lower(half*(n-1),A('.5'))/2
    J=d.beta_lower(half*n,A('.5'))/2
    if c<0:
        I=om-I
        J=om1-J
    p=d**((n-1)//2);q=d**(n//2);h=p*(1 if n%2 else d.sqrt())/((n-1)*I);H=q*(d.sqrt() if n%2 else 1)/(n*J);g=h-c
    L=H*g/(h*d);k1=tau-H*g/d;k2=tau-h*(H-alpha*c)
    return om/I,h,H,L,k1,k2,g,H-c

@lru_cache(None)
def node(i): return point(A(i)/M)

@lru_cache(None)
def box(i):
    left=node(i);right=node(i+1)
    mid=(A(i)+A('.5'))/M; dc=A(0,1/A(2*M));c=mid+dc
    _,_,_,Lm,km,jm,_,_=point(mid)
    psi,h,H,_,_,_,g,G=[segment(a,b) for a,b in zip(left,right)]
    d=1-c*c;hc=(n-1)*h*g/d;Hc=n*H*G/d
    r=H/h
    Lc=r/d*((n*H-(n-1)*h-c)*g/d+hc-1+2*c*g/d)
    kc=-(Hc*g+H*(hc-1)+2*c*H*g/d)/d
    jc=-hc*(H-alpha*c)-h*(Hc-alpha)
    L=Lm+dc*Lc;k1=km+dc*kc;k2=jm+dc*jc
    return (H,L,k1,k2),(Hc/hc,Lc/hc,kc/hc,jc/hc),psi/(hc*g*g)

@lru_cache(None)
def group(i,j):
    if i+1==j:return box(i)[0]
    m=(i+j)//2
    return tuple(segment(a,b) for a,b in zip(group(i,m),group(m,j)))

def costs(ref,mu,k):
    psi,h,H,L,k1,k2,g,_=node(ref)
    ell=h-alpha*(A(ref)/M)*h/H
    # -ell' is the derivative loss in h.
    slope=(tau/H-ell)/g
    C=1/(g*(ell+h*slope))
    assert slope>0 and C>0 and h>0 and L>0 and k1>0 and 1/g>C*(n+1)/(2*n*n*h)
    near=12
    vals=[box(i) for i in range(ref-near,ref+near)]
    assert all(p.is_finite() and p>0 and all(v.is_finite() for v in d) for _,d,p in vals)
    scale=(min(p.lower() for _,_,p in vals)/(2*psi)).sqrt()
    der=[segment(min(z[1][i].lower() for z in vals),max(z[1][i].upper() for z in vals)) for i in range(4)]
    def trial(q,den):
        assert den>0 and den.is_finite() and all(v.is_finite() for v in q)
        a,b,c,e=q
        return [v/den for v in (abs(b),(-c).max(0),abs(a-mu*b),abs(e-mu*c))]
    best=[t.upper() for t in trial(der,scale)]
    def bound(q,den):
        return trial([a-b for a,b in zip(q,(H,L,k1,k2))],den)
    def check(a,b):
        i=b if b<=ref else a
        f,t,T,*_=node(i)
        l=t-alpha*(A(i)/M)*t/T
        den=(f/psi-1+C*(h*l-ell*t)).sqrt()
        assert den>0
        y=bound(group(a,b),den)
        if b-a>1 and any(v.upper()>u for v,u in zip(y,best)):
            m=(a+b)//2
            check(a,m);check(m,b)
        else:
            for j,v in enumerate(y): best[j]=best[j].max(v).upper()
    tail=segment(A(0),A(1))
    den=(node(9*M//10)[0]/psi-1+C*(h/n-ell)).sqrt()
    for j,v in enumerate(bound([tail]*4,den)):best[j]=best[j].max(v).upper()
    # Blocks of fixed alignment except at each side of the window.
    a=ref-near
    while a>2*k*(M//n)-M:
        b=max(2*k*(M//n)-M,(a-1)//128*128)
        check(b,a);a=b
    a=ref+near
    while a<9*M//10:
        b=min(9*M//10,(a//128+1)*128)
        check(a,b);a=b
    return (psi,h,L,k1,ell,slope,C),best

@lru_cache(None)
def kval(i):
    _,h,H,*_=node(i)
    return h/(h-alpha*(A(i)/M)*h/H)

@lru_cache(None)
def boundary(i): return ((kval(i)+kval(i+1))/2).mid()

def concentration(price,k):
    lo=A(k);hi=A(k+1)
    mu=segment((n-hi-over)/(n-1),(n-lo)/(n-1))
    a,b=M//12,3*M//4
    assert boundary(a)<lo and boundary(b)>hi
    while b-a>1:
        m=(a+b)//2
        if boundary(m)<lo:a=m
        else:b=m
    worst=None
    nu=(2*alpha).sqrt()
    while lo<hi:
        end=boundary(b).min(hi)
        assert end>=lo
        (psi,h,L,k1,ell,slope,C),B=costs(b,mu,k)
        K=segment(lo,end);t=(lo+end)/2
        Delta=(price.psi(t)/psi-n+n*C*h*(h/t-ell)+(K-t)*(price.dpsi(K)/psi-n*C*(h/K)**2)).upper()
        Q=C*h*h*slope
        eta=(Delta/Q).sqrt();assert eta<1 and Delta>0
        loss=eta
        for _ in range(2): loss=loss.min(Delta/(4*Q*(1-loss)))
        fac=(Delta/(1-loss)).sqrt();assert fac**2/Q+eta<1
        eL,ekm,eT,eK=[v*fac for v in B]
        el=(slope*Delta/C).sqrt()
        disp=(((Delta/C).sqrt()+A(n).sqrt()*el)/(n*ell))**2
        assert n*disp<over,disp
        # Divide beta by k1 and sigma by sqrt(k1).
        row=[ekm/k1,L*ell/k1,nu*L*el/k1,nu*eL/(2*k1.sqrt()),eT/k1.sqrt(),eK/(n*k1),disp,Delta]
        row[1]=-row[1]
        assert all(v.is_finite() for v in row)
        worst=[v.upper() for v in row] if worst is None else [u.max(v).upper() for u,v in zip(worst,row)]
        b+=1;lo=end
    return worst

def radius(cost,x,y):
    a,b,c,d,e,f,*_=cost
    S=2-y*y/n
    beta=S-A(2).sqrt()*a-b*x*x-c*y
    assert beta>0
    sg=(beta+d*d).sqrt()-d
    assert sg>0
    return (e/sg+f*y/(sg*sg)).upper()

