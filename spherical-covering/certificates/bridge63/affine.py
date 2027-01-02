"""Scale q by a product of affine bounds before conversion to a common basis."""
from check import *
from flint import fmpz_mat as FM
from math import comb
B=100
C=246
KLO,KHI=12,18
NL=A1+A2-1
NR=A2+42
side_boxes=[('-3.5','-2.4'),('-2.4','0'),('0','2.5'),('2.5','3.8'),('3.8','4.6'),('4.6','4.95')]

@lru_cache(None)
def change(n,d,lo,hi,axis):
    a,b=A(lo),A(hi)
    if axis=='x':a,b=(a-XC)/XW,(b-XC)/XW
    q=Poly([a,b-a])
    return FM([[quant(v,B)for v in bern(p(q),d)]for p in chebs(n)])

@lru_cache(None)
def powers():
    p=[v(2*X-1)for v in chebs(A2)]
    return FM([[int(v[i].unique_fmpz()) for v in p]for i in range(A2)])

@lru_cache(None)
def mix(side,wl,wh):
    k=A(KLO+KHI)/2; b=(k-1)/k.sqrt(); slope=A(KHI-KLO)*(k+1)/(4*k*k.sqrt())
    tl=TC+TW*A(wl);th=TC+TW*A(wh);h=A(side_boxes[side][1])
    fac=1 if side>=2 else 1-tl*(KLO/2+h*h/2-A(KLO).sqrt()*h)
    val=fac/((1-th)*R)
    assert (b+slope)*val<1 and (b-slope)*val>0
    arg=2*X-1;top=(b+arg*slope)*val
    pq=[arg**j for j in range(A1)]
    mats=[]
    for i in range(A2):
        p=top**i
        mats.append(FM([[quant(v,C)for v in bern(p*r,NL-1)]for r in pq]).transpose())
    return mats

@lru_cache(None)
def qbern():
    return FM([[quant(A(comb(i,j))/comb(NR-1,j),C)for j in range(A2)]for i in range(NR)])


def task(arg):
    a,side,ti,tl,th=arg
    x0,x1=side_boxes[side]
    xr=change(A3,A3-1,x0,x1,'x')
    m,z,y=(FM([a[-3*A3+i*A3:-3*A3+(i+1)*A3 or None]for i in range(3)])*xr).tolist()
    scale=1<<(68+2*B+2*C);err=scale//500000+1
    w=[(int(38*b//10-c if side<2 else c)<<(2*C))-err for b,c in zip(y,m)]
    z=[(abs(int(c))<<(2*C))+err for c in z]
    mats=mix(side,tl,th)
    def field(off):
        arr=FM(A1*A2,A3,[v for k in range(off,2*A1,2) for v in a[k*A2*A3:(k+1)*A2*A3]])*xr
        # q coefficients to ascending powers, then multiply by top(lambda)^i.
        entries=arr.entries()
        raw=[FM(A2,A3,entries[k*A2*A3:(k+1)*A2*A3])for k in range(A1)]
        rows=[(powers()*r).tolist() for r in raw]
        scaled=[(mats[i]*FM(list(v))).entries()for i,v in enumerate(zip(*rows))]
        return (qbern()*FM(scaled)).entries()
    d,e=field(0),field(1)
    bad=0; worst=0
    for i,(p,q) in enumerate(zip(d,e)):
        j=i%A3;dd=int(p)-err;ee=abs(int(q))+err
        if not(dd>0 and w[j]>0 and KHI*z[j]**2<2500*dd*w[j] and 100*ee**2<15*dd*w[j]):
            bad+=1
            score=ee**2/(dd*w[j])if dd>0 and w[j]>0 else 1000.
            if score>worst:
                worst=score;ex=(i//(NL*A3),(i//A3)%NL,j,dd/scale,ee/scale,w[j]/scale,score)
    if bad:print('bad',side,ti,tl,th,bad,ex,flush=True)
    return bad

def middle(keep,threads):
    assert sum(sum(map(abs,v))for i,v in keep)<1<<116
    n=keep[-1][0]+1
    raw=FM([v for i,v in keep])
    def jobs():
        for lo,hi,start,end in [('-1','-.5',0,2),('-.5','0',0,2),('0','.5',0,2),('.5','1',0,2),('-1','0',2,3),('0','1',2,3),('-1','1',3,6)]:
            tform=change(n,n+8,lo,hi,'w').tolist()
            mat=FM([tform[i]for i,v in keep]).transpose()*raw
            for i in range(mat.nrows()):
                row=[int(mat[i,j])for j in range(mat.ncols())]
                for side in range(start,end):yield row,side,i,lo,hi
    with Pool(threads)as pool:bad=sum(pool.imap_unordered(task,jobs()))
    assert not bad,bad
    print('middle PASS',flush=True)
