"""Angular polynomial synthesis, independent of the soundness of the checks."""
from flint import arb as A, arb_mat as Mat, arb_poly as Poly, ctx
from functools import lru_cache
from math import comb, factorial
from multiprocessing import Pool
if not __debug__:
    raise RuntimeError('Assertions required')
import sys
klo, khi, nlo, nhi, D, T, K = map(int, sys.argv[1:8])
wide=klo>=18
ctx.prec = 540 if wide else 432
km, kw = A(klo+khi)/2, A(khi-klo)/2
U = A(sys.argv[8])
Z = A(0)
X = Poly([0,1])
TL, TH = 1/A(nhi), 1/A(nlo)
TC, TW = (TL+TH)/2,(TH-TL)/2
R = (khi-1)/A(khi).sqrt()/(1-TH)+A('.005')
assert 46<=nlo<nhi<=399 and 7<=klo<khi<=60 and R<U and U>=A('3.5')

@lru_cache(None)
def nodes(n):
    return [(A(2*i+1)/(2*n)).cos_pi() for i in range(n)]

@lru_cache(None)
def dct(n):
    return Mat([[(A((2*i+1)*k)/(2*n)).cos_pi()*(1 if not k else 2)/n for i in range(n)] for k in range(n)])

@lru_cache(None)
def chebs(n):
    p = [Poly([1]),X]
    for _ in range(2,n):p.append(2*X*p[-1]-p[-2])
    return p[:n]

def centers(t):
    n = 1/t
    m = (n*A.pi()).sqrt()*((n-1)/2).gamma()/(2*(n/2).gamma())
    return m, n*A.pi()/(2*(n-1)*m)

def moment_power(t, a, L):
    v = [a, A(-1)]
    w = [A.pi()/(2*(1-t)*a), A(-1)]
    for k in range(L-1):
        v.append(v[k]*(1+(k-1)*t)/(k+2)); w.append(w[k]*(1+k*t)/(k+2))
    return Poly(v),Poly(w)

def propose(ti):
    ctx.prec=960 if wide else 640
    t = (TC+TW*nodes(T)[ti]).mid()
    M,N = moment_power(t,centers(t)[0],510)
    out = []
    grid = []
    for q in (D+2,D+1):
        row = []
        for p in nodes(q):
            x = ((p+1)*R/2).mid(); lam = 1-t*x*x
            row.append((x,lam,M(x).mid(),N(x).mid(),(lam**((1-1/t)/2)).mid()))
        grid.append(row)
    for z in nodes(K):
        xi = (km-1+kw*z).mid(); a = xi*t/(1-t)
        for mode,pts in enumerate(grid):
            rows = []
            for x,lam,m,n,g in pts:
                b = (1-a)*x; j0,j1,last0,last1 = m,n,Z,Z
                H,C,Y,B = [],[],[],[]; power = A(1); prev = derprev = Z
                for k in range(D+1):
                    e = 1+(k-1)*t; f = 1+k*t
                    y = (power+k*a*last0)/e - x*j1
                    if not mode:
                        H.append((x*j1-xi*y).mid())
                    else:
                        # derivative of J_{1,k}, using J_{2,k-1} and J_{3,k}
                        j2prev = prev
                        j3 = (j1+k*t*b*j2prev-t*x*power)/((f+t)*lam)
                        dj1 = (f+t)*x*j3-power-k*a*j2prev
                        dy = k*a*derprev/e-j1-x*dj1
                        H.append((x*dj1-xi*dy).mid()); C.append(j1.mid()); Y.append(y.mid()); B.append(j0.mid())
                    prev = ((1-t)*j0+k*t*b*last1-t*x*power)/(f*lam)
                    derprev = f*x*prev-power-k*a*last1
                    j0,j1,last0,last1 = b*j1+a*(power+k*a*last0)/e,b*prev+a*(power+k*a*last1)/f,j0,j1
                    power *= x
                rows.append((H,C,Y,B,g,m,lam,x))
            if not mode:
                sol = Mat([h+[-g] for h,c,y,p,g,m,l,x in rows]).solve(Mat([[-m]for h,c,y,p,g,m,l,x in rows]))
                h = [x.mid() for x in sol.entries()]; s = h.pop()
            else:
                rhs = Mat([[((s*(1-t)*x*g-(1-t)*x*m+1)/l).mid()]for _,_,_,_,g,m,l,x in rows])
                hm,cm,ym,bm = [Mat([r[i] for r in rows]) for i in range(4)]
                c = [v.mid() for v in cm.solve(rhs-hm*Mat([[e] for e in h])).entries()]
                B = [v.mid() for v in bm.solve(ym*Mat([[e] for e in c])).entries()]
                out.append([s]+h+c+B)
    return [str(v.mid())for v in (dct(K)*Mat(out)).entries()]

def fit(pool):
    raw = pool.map(propose,range(T))
    mat = dct(T)*Mat([[A(x) for x in row]for row in raw])
    return [[v.mid() for v in row] for row in mat.tolist()]

