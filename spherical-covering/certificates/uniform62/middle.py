"""Convert Chebyshev coefficient arrays to a common positive basis."""
from check import *
from flint import fmpz_mat as FM
BITS=88

@lru_cache(None)
def transform(n,d,lo,hi):
    q=Poly([A(lo),A(hi)-A(lo)])
    return FM([[quant(v,BITS)for v in bern(p(q),d)]for p in chebs(n)])

def task(args):
    a,side,ti,low=args
    x0,x1=[('-1','-.75'),('-.5','0'),('0','1'),('-.75','-.5')][side]
    xr=transform(A3,A3-1,x0,x1)
    end=1
    if side in (0,3):
        h=A(x1)*U; t=TC+TW*A(low)
        end=(int(((1-2*t*(3+h*h/2-A(6).sqrt()*h))*32768).upper().ceil().unique_fmpz()),-15)
    rr=transform(A2,48,'-1',end).transpose()
    m,z,y=(FM([a[-3*A3+i*A3:-3*A3+(i+1)*A3 or None]for i in range(3)])*xr).tolist()
    scale=1<<(68+3*BITS);err=scale//1000000+1
    w=[int(267*b//100-c if side!=2 else c)<<BITS for b,c in zip(y,m)]
    z=[(abs(int(c))<<BITS)+err for c in z]
    grids=[]
    for k in range(2*A1):
        A0=FM(A2,A3,a[k*A2*A3:(k+1)*A2*A3]); grids.append((rr*A0*xr).entries())
    bad=[]
    for i,row in enumerate(zip(*grids)):
        j=i%A3
        d=int(row[0])-sum(map(abs,row[2::2]))-err
        e=sum(map(abs,row[1::2]))+err
        ww=w[j]-err
        if d>0 and ww>0 and 7*z[j]**2<500*d*ww and 100*e**2<18*d*ww:continue
        for sign in (-1,1):
            v=[int(y)*sign**(k//2)for k,y in enumerate(row)]
            d=v[0]+sum(min(y,0)for y in v[2::2])-err
            e=max(sum(max(y,0)for y in v[1::2]),-sum(min(y,0)for y in v[1::2]))+err
            if not(d>0 and ww>0 and 7*z[j]**2<500*d*ww and 100*e**2<18*d*ww):
                bad.append((i//A3,j,sign,float(d/scale),float(e/scale),float(ww/scale),float(z[j]/scale)))
                break
    if bad:print('refusal',side,ti,len(bad),bad[0],bad[-1],flush=True)
    return len(bad)

def middle(keep,threads):
    assert sum(sum(map(abs,v))for i,v in keep)<1<<110
    n=keep[-1][0]+1
    raw=FM([v for i,v in keep])
    def jobs():
        for lo,hi,sides in [('-1','1',(1,2)),('-1','-.25',(0,3)),('-.25','.25',(0,3)),('.25','.625',(0,3)),('.625','1',(0,3))]:
            tform=transform(n,n+8,lo,hi).tolist()
            mat=FM([tform[i]for i,v in keep]).transpose()*raw
            for i in range(mat.nrows()):
                row=[int(mat[i,j])for j in range(mat.ncols())]
                for side in sides:yield row,side,i,lo
    with Pool(threads)as pool:bad=sum(pool.imap_unordered(task,jobs()))
    assert not bad,bad
    print('middle PASS',flush=True)

