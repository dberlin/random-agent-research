"""Uniform angular certificate. See spherical-covering-uniform62.txt for proof."""
from fit import *
N, L = 88, 158
P = 3*D+4
A1, A2, A3 = 15, 30, 72  # retained lambda,r,x orders (counts)
XI = Poly([A(11)/2,A(1)/2])
THETA = A('.22')
ZERO = Poly([])

def norm(seq):return sum((v.abs_upper() for v in seq), Z)

def maxabs(seq):
    a=Z
    for v in seq:a=a.max(v.abs_upper())
    return a.upper()

def approx_bound(coeff):
    # t interpolation, complex t on ellipse; x interpolation at real t;
    # and Lipschitz cost for replacing M(0) by the Stirling surrogate.
    for mode in range(3):
        rho = [A(5),A('2.6'),A(1)][mode]
        t = TC+TW*(rho+1/rho)/2 if not mode else TH
        tlo = TC-TW*(rho+1/rho)/2 if not mode else TL
        r = A('2.34'); u = U*(rho+1/rho)/2 if mode==1 else A('3.51')
        a = t*6/(1-t); z = r+u*a; lam = 1-t*u*u
        assert t<A('.04') and tlo> -A('.015') and lam>0
        # Coefficientwise majorant for calibrations in the t ellipse.
        vals = [sum(norm(row[j::P])*(rho**i if not mode else 1) for i,row in enumerate(coeff))for j in range(P)]
        G = lam**(-1/(2*t)); m = w = 12*G; m0 = w0 = Z
        total = (1+vals[0])*G + 40*m
        for k in range(D+1):
            e = 1+(k-1)*(t if k==0 else tlo); f = 1+k*tlo
            y = (r**k+k*a*m0)/e + u*w
            total += vals[1+k]*(r*w+6*y) + vals[2+D+k]*(y+2*(u+r)*w)+vals[3+2*D+k]*m
            p = ((1+t)*m+k*t*z*w0+t*u*r**k)/(f*lam)
            m,w,m0,w0 = z*w+a*(r**k+k*a*m0)/e,z*p+a*(r**k+k*a*w0)/f,m,w
        if mode==0:cost = total*4*rho**(1-N)/(rho-1)*20000
        elif mode==1:cost = total*100*L**4*rho**(-L)
        else:cost = total*A('1e-55')*20000
        print('analytic',mode,float(total),float(cost),flush=True)
        assert cost < A('1e-20')

def encode(vals):return [[tuple(map(int,v.mid().man_exp())) for v in row] for row in vals]

def tensor(coeff):
    # Exact dyadic inputs; retain Arb errors in every subsequent evaluation.
    return [[A(v)for v in row]for row in coeff]

def tables(coeff,i):
    q = nodes(N)[i]; t = TC+TW*q
    raw = (Mat([[(q.acos()*k).cos() for k in range(T)]])*Mat(coeff)).entries()
    vals = [sum((a*p for a,p in zip(raw[j::P],chebs(K))),ZERO) for j in range(P)]
    return t,vals[0],vals[1:D+2],vals[D+2:2*D+3],vals[2*D+3:]

def moments(t):
    M,W = moment_power(t,centers(t)[0],470)
    xs = [U*v for v in nodes(L)]
    mat = []
    inv = [1/(1+(j-2)*t) for j in range(D+2)]
    for x in xs:
        lam = 1-t*x*x; g = lam**((1-1/t)/2)
        row = [[M(x)+A(0,'1e-100')],[W(x)+A(0,'1e-100')]]
        for m in range(1,D+2):
            if m>1:row.append([((1+(m-3)*t)*row[m-2][0]-t*x)*inv[m]/lam])
            v = row[m]; v.append(inv[m]-x*v[0])
            for j in range(2,m+1):v.append((j-1)*row[m-2][j-2]*inv[m]-x*v[-1])
        mat.append([g]+[v for ww in row for v in ww])
    arr = (Mat(mat).transpose()*dct(L).transpose()).tolist()
    return arr[0], {(m,j):arr[1+m*(m+1)//2+j] for m in range(D+2)for j in range(m+1)}

def mulx(a):
    # Exact multiplication in Chebyshev basis, including top degree.
    v = [U*(b+c)/2 for b,c in zip([Z]+a,a[1:]+[Z,Z])]; v[1]+=U*a[0]/2
    return v

def raw(t,s,h,c,B):
    g,mu = moments(t); co = XI*(t/(1-t))
    terms = [[]for _ in range(D+2)]
    terms[0] = [(s,ZERO,g),(-Poly([1]),ZERO,mu[0,0])]
    powers = [co**j for j in range(D+1)]
    for k in range(D+1):
        for j in range(k+1):
            w = powers[j]*comb(k,j); a = mu[k+1,j]; l = k-j
            v = w*c[k]; u = w*h[k]
            terms[l+1].append((v-u,-v*THETA,a))
            terms[l].extend([(u*XI,v,mu[k+1,j+1]),(ZERO,-w*B[k],mu[k,j]),(-v,v*THETA,mulx(a))])
    tab = [[]for _ in range(2*(D+K+1))]
    for l,tt in enumerate(terms):
        v = Mat([p+([Z]if len(p)==L else [])for _,_,p in tt]); a = R**l
        w = Mat([[t[q][k]*a for t in tt]for k in range(D+K+1-l) for q in range(2)])
        for row,dst in zip((w*v).tolist(),tab):dst.append(row)
    return tab,mu[0,0],mu[1,0]

@lru_cache(None)
def kernel(d):
    fac = [A(factorial(i))for i in range(d+1)]
    return fac,Poly([1/a for a in fac])

def bern(p,d):
    assert p.degree()<=d
    f,u = kernel(d); v = Poly([a*f[d-i]for i,a in enumerate(p.coeffs())])*u
    return [v[i]*f[i]/f[-1] for i in range(d+1)]

def divide(row):
    # Divide by x-r, r=R q, x=U z. Entries in q powers and Chebyshev z.
    b,c = ZERO,ZERO; out = []
    for v in row[:0:-1]:
        b,c = (v+b.left_shift(1)*R)*(2/U)-c,b
        out.append(b)
    out[-1]=b*A('.5')
    return row[0]+out[-1].left_shift(1)*R-c*(U/2),out[::-1]

def bound_diag(rem,n):
    res = []; d = L+D+2
    for _ in range(n):
        res.append(maxabs(bern(rem,d)));rem=rem.derivative()*(1/R)
    return res

@lru_cache(None)
def q_to_cheb(n):
    return Mat([[A(comb(2*j,j-i)*(2 if i else 1))/(1<<(2*j)) if j>=i else Z for j in range(n)] for i in range(n)])

def reduce_row(row,price):
    v = [Poly(list(p))for p in zip(*row)]
    f,b = divide(v); res = bound_diag(f,3 if price else 2)
    if price:
        g,b=divide(b);res.extend(bound_diag(g,2))
    # q^j in T_i(2q-1); discard the highest terms by their absolute sum.
    n = 124
    lost = sum(norm(p.coeffs()[n:] if i<A3 else p.coeffs()) for i,p in enumerate(b))
    all_lost=lost+sum(norm(p.coeffs()[:n])for p in b[:A3])
    if all_lost < A('1e-13'):
        return res,all_lost,[Z]*(A2*A3)
    grid = (q_to_cheb(n)*Mat([[p[j]for j in range(n)]for p in b[:A3]]).transpose()).tolist()
    lost += sum(norm(row) for row in grid[A2:])
    return res,lost,[a for row in grid[:A2]for a in row]

def check_slice(i,coeff):
    t,s,h,c,B = tables(coeff,i)
    a,m,z = raw(t,s,h,c,B)
    diag = [Z]*7; err = Z; out = []
    for k in range(0,len(a),2):
        f,x,p = reduce_row(a[k],True); g,y,q = reduce_row(a[k+1],False)
        diag = [v+w for v,w in zip(diag,f+g)];err+=x+y
        if k<2*A1:out.extend(p);out.extend(q)
        else:err+=norm(p)+norm(q)
    q0=[-6*v for v in mulx(z)]; q0[0]+=5/(1-t)
    for row in (m,z,q0):
        err+=norm(row[A3:]);out.extend(row[:A3])
    return diag,err,out

def quant(v,bits):
    w = int((v.mid()*(1<<bits)).floor().unique_fmpz())
    assert (v-A((w,-bits))).abs_upper()<A((2,-bits))
    return w

def slice_task(i):
    diag,err,out=check_slice(i,cal)
    assert err<A('5e-9'),(i,err)
    return [str(a.upper()) for a in diag], [quant(a,72) for a in out]

def init(packed):
    global cal
    cal=tensor(packed)

def run(coeff,threads):
    from flint import fmpz_mat
    with Pool(threads,initializer=init,initargs=(encode(coeff),))as pool:
        data=pool.map(slice_task,range(N),1)
    diag=[maxabs(A(a)for a in col)for col in zip(*(d for d,v in data))]
    print('node residual',*[float(a)for a in diag],flush=True)
    # Tensor Chebyshev interpolation in t; induced norm <= sqrt(2 N).
    limits=['3e-19','3e-17','4e-15','8e-18','1e-15','2e-18','3e-16']
    assert all(v<A(lim)for v,lim in zip(diag,limits))
    assert all(sum(map(abs,v))<1<<100 for d,v in data)
    transform=fmpz_mat([[quant(x,100) for x in row]for row in dct(N).tolist()])
    mat=transform*fmpz_mat([v for d,v in data])
    keep=[];lost=0
    for i in range(N):
        dst=[]
        for j in range(mat.ncols()):
            a=int(mat[i,j]); b=a>>104
            lost+=abs(a-(b<<104))
            dst.append(b)
        if sum(map(abs,dst))<(1<<34):lost+=sum(map(abs,dst))<<104
        else:keep.append((i,dst))
    print('t orders',len(keep),'loss',lost/2**172,flush=True)
    assert lost<1<<148
    return keep

