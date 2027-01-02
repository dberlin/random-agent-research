"""High-band cone test: map q to the tangent envelope, polynomially in lambda."""
from middle import *
from flint import fmpz_poly
from math import lcm

J=A1+A2-2
QDEG=A2+8
QBITS=232
H=lcm(*(comb(J,i)for i in range(J+1)))
G=lcm(*(comb(QDEG,i)for i in range(QDEG+1)))
TOTAL=H*G*(1<<(68+2*BITS+QBITS))
ALLOW=TOTAL//1000000+1

@lru_cache(None)
def basis(lo,hi,h):
    top=TC+TW*A(hi);bottom=TC+TW*A(lo)
    ref=A(23)
    slope=(1+1/ref)/2
    e=Poly([ref-1+(km-ref)*slope,kw*slope])*(1/((1-top)*ref.sqrt()*R))
    if A(h)<A(klo).sqrt():e*=1-bottom*(A(klo).sqrt()-A(h))**2/2
    assert e(-1)>0 and e(1)<A('1.01')
    # Integer transform to q powers, then substitute q=s e(lambda).
    a=fmpz_poly([1]);b=fmpz_poly([-1,2]);ps=[a,b]
    for i in range(2,A2):ps.append(2*b*ps[-1]-ps[-2])
    qpow=FM([[p[i] for p in ps]for i in range(A2)])
    bs=[];c=fmpz_poly([-1,1]);d=fmpz_poly([1,1])
    for i in range(A2):
        p=e**i
        v=sum((quant(p[j],QBITS)*(c**j)*(d**(i-j))for j in range(i+1)),fmpz_poly())
        polys=[v*c**r*d**(J-i-r) for r in range(A1)]
        bs.append(FM([[p[l]*(H//comb(J,l))for p in polys]for l in range(J+1)]))
    qs=FM([[comb(i,j)*(G//comb(QDEG,j)) if i>=j else 0 for j in range(A2)]for i in range(QDEG+1)])
    return qpow,bs,qs

def coupled(args):
    a,x0,x1,ti,lo,hi=args
    xr=transform(A3,A3-1,x0,x1,True)
    qb,lam,qs=basis(lo,hi,x1)
    m,z,y=(FM([a[-3*A3+i*A3:-3*A3+(i+1)*A3 or None]for i in range(3)])*xr).tolist()
    fac=G*H*(1<<QBITS)
    w=[int(c if A(x0)>=A('3.5') else 450*b//100-c)*fac-ALLOW for b,c in zip(y,m)]
    z=[abs(int(c))*fac+ALLOW for c in z]
    assert min(w)>0,(x0,x1,ti,min(w)/TOTAL)
    xx=FM(A1*2*A2,A3,a[:-3*A3])*xr
    tab=xx.tolist()
    qp=(qb*FM([sum(tab[j::A2],[])for j in range(A2)])).tolist()
    coeff=FM([(b*FM(A1,2*A3,v)).entries()for b,v in zip(lam,qp)])
    mat=qs*coeff
    for i,row in enumerate(mat.tolist()):
        for l in range(J+1):
            offset=l*2*A3
            for j in range(A3):
                du=int(row[offset+j])-ALLOW;ev=abs(int(row[offset+j+A3]))+ALLOW
                if not cone(du,ev,w[j],z[j]):
                    print('refusal',lo,hi,x0,x1,ti,i,l,j,du/TOTAL,ev/TOTAL,w[j]/TOTAL,z[j]/TOTAL,flush=True)
                    return 1
    return 0

def check_wide(keep,threads):
    assert sum(sum(map(abs,v))for i,v in keep)<1<<110
    n=keep[-1][0]+1; raw=FM([v for i,v in keep])
    def jobs():
        for lo,hi,sides in [('-1','1',[('0','3.5'),('3.5','5.55'),('-2.95','0')])]:
            tf=transform(n,n+8,lo,hi).tolist()
            mat=FM([tf[i]for i,v in keep]).transpose()*raw
            for i in range(mat.nrows()):
                row=[int(mat[i,j])for j in range(mat.ncols())]
                for x0,x1 in sides:yield row,x0,x1,i,lo,hi
    with Pool(threads)as pool:bad=sum(pool.imap_unordered(coupled,jobs()))
    assert not bad,bad
    print('coupled PASS',flush=True)
