"""Continuous K, integer dimension bands: signed cap frames, case B."""
from functools import cache
from math import comb, factorial, isqrt
from flint import arb as A, arb_poly, ctx

if not __debug__:
    raise RuntimeError('Use Python with assertions')
ctx.prec = 112
N0, top = 200, 399
D, grid, H, G = 10**12, 1500, 1280, 60000
half = A(1)/2


def floor(x):
    return int(x.lower().floor().unique_fmpz())


def ceil(x):
    return -floor(-x)


@cache
def product(i):
    z = (A(i)+A('.5 +/- .5'))/G
    R = [None]*34
    R[33] = A('16.5 +/- 16.5')
    for j in range(32,0,-1):
        R[j] = j/(1+z*R[j+1])
    S = R[2]/R[1]
    q = R[4]/R[2]
    assert q<4
    m = S.upper()**2*(S.upper()*(4+(R[3]/R[2]).lower()*(q.upper()-4))-1)
    M = [A(1),A(1),S]
    for j in range(3,7):
        M.append(M[-1]*(R[j]/R[1]))
    v = S-1
    U = [A(1),A(0),v]
    for j in range(3,7):
        U.append(sum((-1)**(j-h)*comb(j,h)*M[h] for h in range(j+1)))
    Y = [U[j+2]-2*v*U[j+1]-v*U[j] for j in range(5)]
    Y[0] = A(0)
    Q = [Y[j+2]-2*v*Y[j+1]-v*Y[j] for j in range(3)]
    s = A(0).union(A(1)/(N0-1))
    U4 = s*U[4]+3*(1-s)*v**2
    U5 = s**2*U[5]+10*s*(1-s)*v*U[3]
    U6 = s**3*U[6]+s**2*(1-s)*(15*v*U[4]+10*U[3]**2)+15*s*(1-s)*(1-2*s)*v**3
    Y3 = s*Y[3]+3*(1-s)*v*Y[1]
    Y4 = s**2*Y[4]+s*(1-s)*(4*Y[1]*U[3]+6*Y[2]*v)
    Q2 = s*Q[2]+(1-s)*(Q[0]*v+2*Y[1]**2)
    diff = (-2*S*Y[2]+S*S*U4-4*(Q[1]-2*S*Y3+S*S*U5)+4*(Q2-2*S*Y4+S*S*U6))
    assert Q[0]>0 and diff<0
    return floor(S*10**6),ceil(S*10**6),ceil(m*10**6),floor(-diff*10**6)


@cache
def bounds(i0,i1):
    assert 0<=i0<=i1<=G//4
    a,b,c,d=zip(*(product(i) for i in range(i0,i1+1)))
    return [A(j)/10**6 for j in (min(a),min(2000000,max(b)),max(c),min(d))]


@cache
def raised(i):
    z = (A(i)+A('.5 +/- .5'))/10000
    R = [None]*34
    R[33] = A('16.5 +/- 16.5')
    for j in range(32,0,-1):
        R[j] = j/(1+z*R[j+1])
    S = R[2]/R[1]
    v = S-1
    M = [A(1),A(1),S]
    for j in range(3,11):
        M.append(M[-1]*(R[j]/R[1]))
    U = [A(1),A(0),v]
    for j in range(3,11):
        U.append(sum((-1)**(j-h)*comb(j,h)*M[h] for h in range(j+1)))
    fields = []
    for j in range(5):
        if j:
            U = [U[h+2]-2*v*U[h+1]-v*U[h] for h in range(len(U)-2)]
        fields.append(arb_poly([val/(factorial(j)*factorial(h)) if j+h>1 else A(0)
                                for h,val in enumerate(U)]))
    powers = [None,fields]
    for _ in range(2,6):
        prev = powers[-1]
        powers.append([sum(prev[j]*fields[l-j] for j in range(l+1)) for l in range(5)])
    s = (A(1)/(top-1)).union(A(1)/(N0-1))
    factors = [A(1)]
    for j in range(1,6):
        factors.append(factors[-1]*(1-(j-1)*s)/j)
    def part(j,h):
        return factorial(j)*factorial(h)*sum(
            factors[r]*powers[r][j][h]*s**(j+h-2-r)
            for r in range(1,(j+h)//2+1))
    def moment(m):
        return sum(comb(m,j)*(-S)**(m-j)*sum(c*part(j,2*(m-j)+h)
                   for h,c in enumerate((1,-4,4))) for j in range(m+1))
    return floor(100*moment(3)),ceil(100*moment(4))


def regular(k,u,n):
    l,h,p = k-1,u-1,n-1
    w0,w1 = l*(top-1)/(top-k),h*p/(n-u)
    s0,s1 = A(1),A(2)
    for _ in range(3):
        s0,s1,m,reb = bounds(floor(G*(w1+s0)/w1**2),ceil(G*(w0+s1)/w0**2)-1)
    t0,t1 = w0/(w0+s1),w1/(w1+s0)
    den = ((1+t1*(s1-1))*(1-t0/2)).rsqrt()-A('2.25')*A(2).sqrt()/p
    assert den>0 and reb<12*m and m>A('1.8')
    W = (m-reb/p)/((1-A(12)/p)*den)
    v0 = s0-(W/p).sqrt()
    assert v0>A('1.5') and W<5
    # Taylor weight P(y)=1-a*y+b*y^2, y=(V-S)*Xbar^2.
    g0 = 1/(2*(1+s1/w0)*(1+s1/l))
    g1 = 1/(2*(1+s0/w1)*(1+s0/h))
    x0,y0 = 1/(w1+s1),1/(h+s1)
    x1,y1 = 1/(w0+s0),1/(l+s0)
    J0 = g0*(g0+x0+y0)/2
    J = g1*(g1+x1+y1)/2
    def third(g,x,y):
        return g*(g*g+3*g*(x+y)+(x+y)**2+x*x+y*y)/6
    a0,a1 = third(g0,x0,y0)/J,third(g1,x1,y1)/J0
    rem = A(0)
    for i in range(12):
        t,r = A(i)/12,A(i+1)/12
        v = (1-r)*s0+r
        g = 1/(2*(1+v/w1)*(1+v/h))
        x,y = 1/(w0+v),1/(l+v)
        d,e,f = x+y,x*x+y*y,x**3+y**3
        fourth = g*(g**3+6*g*g*d+g*(7*d*d+4*e)+d**3+3*d*e+2*f)
        rem += ((1-t)**4-(1-r)**4)*(r/2).exp()*fourth/24
    b = (rem/J0).max(4*a1**2/3)
    i0,i1 = floor(10000*(w1+s0)/w1**2),ceil(10000*(w0+s1)/w0**2)-1
    cubic,quartic = zip(*(raised(i) for i in range(i0,i1+1)))
    assert min(cubic)>0
    credit = reb+(a0*min(cubic)-b*max(quartic))/100
    assert credit<15*m
    W1 = (m-credit/p)/((1-A(15)/p)*den)
    lead = J*W1
    g2 = 1/(2*(1+2/w0)*(1+2/l))
    loss = (-half).exp()*g2*g2/2
    sig = 3/(8*k*k)
    delta = (lead+(A('.65')*lead)**2/(4*loss*p)+sig*W)/(p-sig*W)
    return delta,v0-W/(7*p)


@cache
def gaussian(i):
    x = (A(i)/100000/A(2).sqrt()).erf()/2
    return floor(D*x),ceil(D*x)


@cache
def terms(b100):
    b = A(b100)/100
    B = b*b
    out = []
    for j in range(H):
        y = B*(j+1)/H
        w = 1-y/N0
        f = (-y/2).exp()*(1-(y/2+(1+A(1)/N0)*y*y/(4*w))/N0)
        assert f>0
        out.append((floor(D*f),floor(D*w.sqrt()),ceil(D*b*(H-j)/H),
                    floor(D*b*(H-j-1)/H),floor(D*B*j/H),ceil(D*y)))
    return out


@cache
def integral(i,b100,prob,charge):
    B = b100*b100*(D//10000)
    lo = isqrt(D*D+i*B*D//grid)
    hi = isqrt(D*D+(i+1)*B*D//grid)+1
    a = charge*(D//1000)
    total = 0
    for f,rw,x,y,s,t in terms(b100):
        left = isqrt(D*D+i*s*D//grid)
        right = isqrt(D*D+(i+1)*t*D//grid)+1
        u = 100000*x*D//((lo+left)*rw)+1
        v = 100000*y//(hi+right)
        cov = min((100-prob)*(D//2-gaussian(u)[1])//100,
                  prob*(100*N0-152)*gaussian(v)[0]//(10000*N0))
        loss = cov if 2*cov<=a else a-(a*a+4*cov-1)//(4*cov)
        total += f*loss//right
    return A(total)/(D*H)*B/(2*D)


def frame(k,u,n,v0,b100,prob,charge):
    r = 1/A(n)
    W = (k-1)/(k+1)
    first = floor(grid*(1-u*r)*(u-1+v0)/(u-1)**2)
    last = ceil(grid*(1-k/top)*(k+1)/(k-1)**2)-1
    assert 0<=first<=last and b100<=255
    P,a,B = A(prob)/100,A(charge)/1000,(A(b100)/100)**2
    rate = (1-3*r)/2
    tail = (-rate*B).exp()
    clip = 1+(1+2*r)*(3*r+(B-1+1/rate)*tail)
    h0 = (1-r)**2*u/(u-1)
    ratio = 1+(k-1)*v0/((k-1+v0)*top)
    best = A(1)
    for i in range(first,last+1):
        L = A(i)/grid
        H0 = 1/(1+B*L)
        T = (1+2*r)*(2+B*H0-(H0-r)*W)
        C = A('.246')/(1-4*r)*(1+2*r)*(B*H0*(1+L/(1-3*r))*(1+B*r+A(2)/(n-1))+A('.246')*tail)
        J = integral(i,b100,prob,charge)*h0*ratio
        best = best.min((J-r*((1-P)*T+C+a*clip))/(1+a))
    return best,(1-P+a)/(1+a)


def gate(k,u,n,params):
    delta,v0 = regular(k,u,n)
    F,penalty = frame(k,u,n,v0,*params)
    r = A(1)/n
    alpha = 1-r
    t2 = (k-1)**2/(k+1+r)
    t = t2.sqrt()
    HL = alpha**2*k/(k+1+r)
    beta = 1/(2-1/(alpha*HL))
    mu = beta*delta
    assert delta<A('.002') and mu<A('.002') and v0>A('1.45')
    A0 = k/2
    b0 = (2*(1+A0)).sqrt()/A0
    c0 = (b0+(b0*b0+4*(1+HL.rsqrt())/A0).sqrt())/2
    h = (1/((1-2*r)*A0)+21*k/(A0*(n-2))).max(A('1.05')*c0*c0*beta)
    x = h*delta
    gamma = (u+1-2*u*r)/(u-1)
    nu = (1+1/(A('.795')*t)-1/t2+r+u.sqrt()*r/A('.795')).max(gamma*A('1.16'))
    assert nu<2
    ratio = nu/gamma
    m = (half-r)*k+half
    assert A('.795')*(ratio*m*k/(k-1)-1)-k.sqrt()>(ratio+A('2.03')*r)/t
    assert A('.795')*ratio*m-k.sqrt()>(ratio+A('2.03')*r)/t
    def Z(z):
        return (1+11*r/t2)*z/(alpha**2*gamma)+A('2.3')*r*r
    def score(z):
        s = 2*z/alpha**2
        return 2*(1+2*r)**2*(1+6/t2+2*s.sqrt()/t2+s/t2**2)
    M = score(A('.15'))
    assert M+nu*A('1.335')*(24*M).sqrt()<36 and 36*Z(A('.15'))>4
    miss = (mu+(mu*mu+8*mu*(1+delta/2)).sqrt())/4
    assert penalty>half+F
    T = 2*(F*(1+delta)-(penalty-half)*delta-miss-(half+1/(k-1))*x)
    if not T>0:
        return A(-1),delta,F
    V = 2*(x.sqrt()+(x+2*T).sqrt())**2+108*Z(mu)+4*r*T
    M = score(mu)
    base = score(A(0))+2*(1+2*r)**2/t2
    err = M-score(A(0))+2*(1+2*r)**2*((u-1)/(n-1)+T/2+x+x.sqrt())/t2
    mixed = 2*T*base.sqrt()+(V*err).sqrt().min(3*err/base.sqrt())
    margin = T*T-Z(mu)*(M+nu*A('1.335')*mixed)
    return margin,delta,F


def radial_check():
    # Bound E_x (nY_t-1)^2 by prefix averages of a piecewise majorant.
    lam = A('.492')
    steps = 40
    a = (-lam/steps).exp()
    tail = sum(A((1,4,12,24,24)[i])*40**(4-i)/lam**i for i in range(5))*(-40*lam).exp()
    assert tail<A('.01')
    bands = [7,10,15,20,30,40,60,80,100,120]
    least = A(10)
    for k,u in zip(bands,bands[1:]):
        lo = (1-A(u)/N0)*(u-1+A('1.45'))/(u-1)**2
        hi = (1-A(k)/top)*(k+1)/(k-1)**2
        for theta in [A('1.45')*(k-1)/(k-1+A('1.45')),A(2)]:
            e,total = A(1),A(0)
            for i in range(40*steps):
                x,y = A(i)/steps,A(i+1)/steps
                j,J = 1/(1+(1+hi*y).sqrt()),1/(1+(1+lo*x).sqrt())
                v = 1/(1+(1-y/N0).sqrt())
                d,b = A('.99')*j/2,((1-A(u)/N0)*J+A(u)/N0*v)*v
                L = theta-b*y
                R = theta-d*x
                low,high = (j*x*L).min(J*y*L),(j*x*R).max(J*y*R)
                cost = (low-1)**2
                cost = cost.max((high-1)**2)
                total += (1-a)*e*cost
                e *= a
                assert total<A('1.95')*(1-e)
            least = least.min(A('1.95')*(1-e)-total-tail)
    assert least>0
    print('radial prefix terminal slack 1e6',floor(least*10**6))


def auxiliary():
    r,p = A(1)/N0,N0-1
    assert A('.56')*(-A('1.1')).exp()*(1-A(p).rsqrt())**6>A('.1')
    assert A('.1')*A('.7')**6*(p*A('.75')*A('.045')).exp()>2
    assert (1+A(5)/p)/2<A('.514')
    assert A('1.5')+3*A('.514')+4*(A(8)/7)**3<A('9.1')
    assert (1-A('9.1')/p).log()>-A('9.4')/p
    assert 1/(1-A('.15')-7*A('.15')**2-A('9.1')/p)<A('1.55')
    assert A('9.4')+A(1)/6+A('1.55')**2/(2*(A('.75')-A('21.7')/p))<12
    assert (1-A('12.1')/p).log()>-A('12.5')/p
    assert 1/(1-A('.15')-7*A('.15')**2-A('12.1')/p)<A('1.59')
    assert A('12.5')+A(1)/6+A('1.59')**2/(2*(A('.75')-A('22.26')/p))<15
    assert (p*A('.75')*A('.15')**2/2).exp()*A('.7')**4*A('1.6')**2*(A('.7')-A('12.1')/p)>1
    assert half.exp()<A('1.65')
    assert 3*(A(3)/14).exp()/28<A(1)/7
    assert (1-3*r).sqrt()>1-A('1.52')*r
    assert (2*A.pi()*A(1).exp()*(1-5*r)).rsqrt()<A('.246')
    y = A('1.275')**2
    assert (2*y*r).exp()<A('1.02') and A('1.02')*(2*y/3-A('.245')*y*y/5)<1
    assert (8+14*r)/(1-3*r)<12
    assert (1-2*r)/2>A('.494') and 1/A('.495')<A('2.03')
    assert (1-3*r)/2>A('.492')
    assert A('1.95').sqrt()*3<A('4.2') and A('1.95')/A('.85')<A('2.3')
    assert 2*N0*A('.15')**2*A('4.49')/(2+A('.30')*A('4.49'))>A('7.8')-A('2.3')
    assert A('.795')*A('1.16')*(half-r-A(1)/36)>1/(2*A(7).sqrt())
    radial_check()


def run():
    starts = list(range(28,124))+list(range(124,202,2))+list(range(202,302,4))+list(range(302,402,8))+[406,422,438,454,470,480]
    worst,least = N0,10**9
    joins = {8:216,10:229,12:241,15:255,18:267,20:274,24:284,25:287,
             30:297,31:299,40:312,50:322,120:351}
    assert starts[0]==28 and starts[-1]==480
    for i,j in zip(starts,starts[1:]):
        k,u=A(i)/4,A(j)/4
        params = (255,46,178) if i<36 else (242,45,180) if i<52 else (233,45,184) if i<80 else (222,45,187) if i<128 else (218,45,190)
        a,b = N0-1,top
        while b-a>1:
            m=(a+b)//2
            if gate(k,u,m,params)[0]>0:
                b=m
            else:
                a=m
        margin,delta,F=gate(k,u,b,params)
        print('K*4',i,j,'N',b,'ceil(1e6 Ndelta)',ceil(10**6*b*delta),'floor(1e7 F)',floor(10**7*F),'floor(1e9 margin)',floor(10**9*margin),flush=True)
        assert margin>0 and i<j
        least=min(least,floor(10**9*margin))
        worst=max(worst,b)
        for end,n in joins.items():
            if i<4*end:
                assert worst<=n
        # For n<b there can be no uncovered part of this band below the target.
        assert b<=321 or 3*(b-1)<=5*i
        assert b<=348 or 6*(b-1)<=5*i
    print('All',len(starts)-1,'bands; max N',worst,'min floor(1e9 margin)',least)
    print('Certified through .15n from 321 and .30n from 348, both through 399')


if __name__=='__main__':
    auxiliary()
    run()
