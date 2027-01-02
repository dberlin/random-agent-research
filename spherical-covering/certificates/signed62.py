"""Outward scalar certificate for signed cap frames, case A."""
from functools import cache
from math import isqrt, comb
from flint import arb, ctx

if not __debug__:
    raise RuntimeError('Assertions required')
ctx.prec = 112
A = arb
N = 400
p = N - 1
r = A(1)/N
alpha = 1-r
scale = 10**12
rows = (6,7,8,10,12,15,20,30,50,100)
prices = (2010,2120,2310,2460,2640,2870,3160,3460,3750,4006)
rebates = (4,4,4,4,4,4,7,7,9,9)


def floor(x):
    return int(x.lower().floor().unique_fmpz())


@cache
def gaussian(i):
    x = (A(i)/100000/ A(2).sqrt()).erf()/2
    return floor(scale*x), -floor(-scale*x)


def diagonal(k, upper, b100, prob):
    # Strict lower bound on (diagonal - positive trace and covariance costs)/(1+a).
    steps, grid = 2048, 500
    D = scale
    b, P = A(b100)/100, A(prob)/100
    B, W = b*b, 1-2*r-A(2)/(k+1)
    first = (grid*(N-upper))//(N*(upper-1)) if upper else 0
    stop = 1+floor(grid/(W*(k-1)))
    assert (stop*W)*(k-1)>grid
    rate = (1-3*r)/2
    tail = (-rate*B).exp()
    clip = 1+(1+2*r)*(3*r+(B-A(5)/6+1/rate)*tail)
    a = (185 if k>=30 else 170)*D//1000
    assert (1-P+A(a)/D)/(1+A(a)/D)<A('.65')
    table = []
    for j in range(steps):
        y = B*(j+1)/steps
        w = 1-r*y
        f = (-y/2).exp()*(1-r*(y/2+(1+r)*y*y/(4*w)))
        assert f>0
        table.append((floor(D*f), floor(D*w.sqrt()), floor(D*b*(steps-j)/steps),
                      floor(D*b*(steps-j-1)/steps), floor(D*B*j/steps),floor(D*y)))
    least = D
    for i in range(first,stop):
        L = A(i)/grid
        H = 1/(1+B*L)
        T = (1+2*r)*(2+B*H-(H-r)*W)
        C = A('.244')/(1-4*r)*(1+2*r)*(B*H*(1+L/(1-3*r))*(1+B*r+A(2)/p)+A('.244')*tail)
        lo = isqrt(D*D+i*floor(B*D)*D//grid)
        hi = isqrt(D*D+(i+1)*(floor(B*D)+1)*D//grid)+1
        total = 0
        for f,rw,x,y,s,t in table:
            left = isqrt(D*D+i*s*D//grid)
            right = isqrt(D*D+(i+1)*(t+1)*D//grid)+1
            u = 100000*(x+1)*D//((lo+left)*rw)+1
            v = 100000*y//(hi+right)
            cov = min((100-prob)*(D//2-gaussian(u)[1])//100,
                      prob*(100*N-151)*gaussian(v)[0]//(10000*N))
            loss = cov if 2*cov<=a else a-(a*a+4*cov-1)//(4*cov)
            total += f*loss//right
        J = A(total)/(D*steps)*B/2*alpha*(1+W*L)
        bound = (J-r*((1-P)*T+C+A(a)*clip/D))/(1+A(a)/D)
        least = min(least,floor(bound*10**7))
    print('frame',k,first,stop-1,least)
    return A(least)/10**7


def moment_checks():
    # One-dimensional tilted exponential moments and weighted finite-sample correction.
    grid = 40000
    starts = [0]
    for U in reversed(rows[1:]):
        w = A(p)*(U-1)/(N-U)
        starts.append(floor(grid*(1+w)/w**2))
    rho = A(0).union(A(1)/p)
    index = len(rows)-1
    for i in range(28*grid//100):
        if index and i>=starts[len(rows)-index]:
            index -= 1
        z = (A(i)+A('0.5 +/- 0.5'))/grid
        R = [None]*34
        R[33] = A('16.5 +/- 16.5')
        for j in range(32,0,-1):
            R[j] = j/(1+z*R[j+1])
        S = R[2]/R[1]
        q = R[4]/R[2]
        assert q<4
        y2 = S.upper()**2*(S.upper()*(4+(R[3]/R[2]).lower()*(q.upper()-4))-1)
        assert 1000*y2 < prices[index], (i,index,y2)
        M = [A(1),A(1),S]
        for j in range(3,9):
            M.append(M[-1]*(R[j]/R[1]))
        def power(h):
            return sum(comb(h,j)*comb(j,l)*S**(h-l)*(-2)**(j-l)*M[j+l]
                       for j in range(h+1) for l in range(j+1))
        assert power(3)>0 and power(4)<6500
        v = S-1
        U = [A(1),A(0),v]
        for j in range(3,7):
            U.append(sum((-1)**(j-h)*comb(j,h)*M[h] for h in range(j+1)))
        Y = [U[j+2]-2*v*U[j+1]-v*U[j] for j in range(5)]
        Y[0] = A(0)
        Q = [Y[j+2]-2*v*Y[j+1]-v*Y[j] for j in range(3)]
        s = rho
        U4 = s*U[4]+3*(1-s)*v**2
        U5 = s**2*U[5]+10*s*(1-s)*v*U[3]
        U6 = s**3*U[6]+s**2*(1-s)*(15*v*U[4]+10*U[3]**2)+15*s*(1-s)*(1-2*s)*v**3
        Y3 = s*Y[3]+3*(1-s)*v*Y[1]
        Y4 = s**2*Y[4]+s*(1-s)*(4*Y[1]*U[3]+6*Y[2]*v)
        Q2 = s*Q[2]+(1-s)*(Q[0]*v+2*Y[1]**2)
        diff = (-2*S*Y[2]+S*S*U4-4*(Q[1]-2*S*Y3+S*S*U5)+4*(Q2-2*S*Y4+S*S*U6))
        # Different rows can overlap in z. Test the largest possible rebate.
        latest = max(h for h,k in enumerate(rows) if i*(k-1)**2<=grid*(k+1))
        assert diff < -rebates[latest]*Q[0], (i,latest,diff,Q[0])
    print('product',i+1,'cells; starts',starts)


def auxiliary():
    assert alpha**2*6/(7+r)>A('.852')
    assert (7+12*r)/(1-3*r)<10 and (1+A('.0015')/2+A('.72')*A('.0015').sqrt())<2*A('.72')**2
    assert A('.795')*A('1.155')*(A('.5')-r-A(1)/25)>1/(2*A(6).sqrt())
    assert A('4.8').sqrt()/A('.4')<A('5.5') and A('4.8')/A('.9')<A('5.6')
    assert 5*N*A('.01')*A('1.88')**2/(2+A('.2')*A('1.88')**2)>A('19.2')-A('5.6')
    assert (1-3*r).sqrt()>1-A('1.51')*r
    assert (2*A.pi()*A(1).exp()*(1-5*r)).rsqrt()<A('.244')
    y = A('1.25')**2
    assert 1-4*r>A('.247')*4 and (2*y*r).exp()<A('1.008')
    assert A('1.008')*(2*y/3-A('.247')*y*y/5)<1
    assert (1-2*r)/2>A('.497') and (1+A('.9').sqrt())**-2<A('.265')
    lam, d = A('.496'),A('.265')
    assert (1-3*r)/2 >= lam
    tail = sum(A((1,4,12,24,24)[j])*40**(4-j)/lam**j for j in range(5))*(-40*lam).exp()/4
    assert tail<A('.002')
    for th in [A('.83'),A(2)]:
        b = th/d
        e = (-lam*b).exp()
        neg = d*d/4*e*(24/lam**4+12*b/lam**3+2*b*b/lam**2)+tail
        assert d/2*e*(2/lam**2+b/lam)+tail<A('.41') and neg<3
        assert (th**2/(4*A('.497')))**2+neg<A('4.8')
    assert (A(1)/2).exp()-A('1.625')<A('.024')
    assert A('.56')*(-A('1.1')).exp()*(1-A(p).rsqrt())**6>A('.08')
    assert (1+A(5)/p)/2<A('.51')
    assert A('.08')*A('.8')**6*(p*A(5)/7*A('.02')).exp()>2
    assert (1-A('11.2')/p).log()>-A('11.4')/p
    assert 1/(A('.52')-A('11.2')/p)<A('2.04')
    assert A('11.4')+A(1)/6+A('2.04')**2/(2*(A(5)/7-A('28.56')/p))<15
    assert 6*A('.8').log()>-A('6.70')/5
    assert (1-A('4.03')/p).log()>-A('4.1')/p
    assert 1/(A('.8')-A('4.03')/p)<A('1.27')
    assert A('4.1')+A(1)/6+A('7.97')**2/(2*A(5)/7)<49
    assert (-A(49)/p).exp()*(A(49).sqrt()/A(54).sqrt()-A('5.4')*A(2).sqrt()/p)>A('.8')
    assert A(721)/p**2+A(175)/p+15<16
    # Shifted exponential extremal constant.
    a,b = A('.66353'), A('.66355')
    def deriv(x):
        return 4*x-x*x-2-4*(-x).exp()*(x*x+x-1)
    assert deriv(a)>0>deriv(b) and deriv(A(2))<0
    assert 12*(-a).exp()+(b-1)**3+3*(b-1)-2 < A('2.67')*(1+(b-1)**2)**A('1.5')


def gate(i,frame):
    k = rows[i]
    U = rows[i+1] if i+1<len(rows) else None
    t = (k-1)/(k+1+r).sqrt()
    beta = 1/(2-alpha**-3*(1+(1+r)/k))
    gamma = (U+1-2*U*r)/(U-1) if U else A(1)
    ratio = A('1.20' if k<50 else '1.175' if k==50 else '1.155')
    nu = ratio*gamma
    def chord(u):
        return 1/(A('.795')*u)-1/u**2+r+u*r/A('.795')
    assert 1+chord(t)<nu and 1+chord(A(U or N).sqrt())<nu<2
    assert 1+2*r.sqrt()/A('.795')+r < A('1.155')
    L = (A('.5')-r)*k+A('.5')
    assert A('.795')*(ratio*L*k/(k-1)-1)-A(k).sqrt()>(ratio+A('2.02')*r)/t
    assert A('.795')*ratio*L-A(k).sqrt()>(ratio+A('2.02')*r)/t
    # W(p) <= W(infinity) times the radial correction. Keep the rebate until dividing by p.
    T = A(k-1)/(k+1)
    den = (1-A(15)/p)*(((1+T)*(1-T/2)).rsqrt()-A('5.4')*A(2).sqrt()/p)
    W = A(prices[i])/1000*(1-A(rebates[i])/p)/den
    assert W>2 and W<A('4.9') and W/p<A('.012')
    m = A(prices[i])/1000
    root = (m*(3*m*m+A(6500)/p)).sqrt()/2
    third = (root.root(3)+2*A(16).root(3)/A(p).sqrt())**3/(A('.8')*A(p).sqrt())
    cost = A('.125')*W+A('.024')*third+A('.072')**2*2*W**2/p
    sigma = A(3)/(8*k*k)
    delta = (cost+sigma*W)/(p-sigma*W)
    mu = beta*delta
    assert delta<A('.0015') and mu<A('.0015')
    F = t*t/2
    a = (2*(1+F)).sqrt()/F
    c = (a+(a*a+4*(1+A('.852').rsqrt())/F).sqrt())/2
    h = 1/((1-2*r)*F)+((k/(F*(N-2))).sqrt()+c*beta.sqrt())**2
    x = h*delta
    def Z(z):
        return (1+16*r/t**2)*z/(alpha**2*gamma)+A('5.6')*r*r
    def score(z):
        s = 2*z/alpha**2
        return 2*(1+2*r)**2*(1+6/t**2+2*s.sqrt()/t**2+s/t**4)
    M = score(A('.15'))
    assert M+nu*A('2.67')/2*(24*M).sqrt() < 36 and 36*Z(A('.15'))>4
    T0 = 2*(frame*(1+delta)-A('.15')*delta-A('.72')*mu.sqrt()-(A('.5')+A(1)/(k-1))*x)
    assert T0>0
    V = 2*(x.sqrt()+(x+2*T0).sqrt())**2+108*Z(mu)+4*r*T0
    M = score(mu)
    base = score(A(0))
    error = M-base+2*(1+2*r)**2/t**2
    mixed = 2*T0*base.sqrt()+min((V*error).sqrt().upper(),(3*error/base.sqrt()).upper())
    margin = T0*T0-Z(mu)*(M+nu*A('2.67')/2*mixed)
    print('gate',k,'ceil(1e6 N delta)',-floor(-delta*N*10**6),'floor(1e7 margin)',floor(margin*10**7))
    return margin>0


if __name__ == '__main__':
    auxiliary()
    moment_checks()
    frames = {k:diagonal(k,u,b,P) for k,u,b,P in [(6,8,250,43),(8,15,245,43),(15,30,235,43),(30,50,226,43),(50,None,220,44)]}
    assert all([gate(i,frames[max(j for j in frames if j<=k)]) for i,k in enumerate(rows)])
