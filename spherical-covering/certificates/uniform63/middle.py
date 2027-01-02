"""Exact integer basis changes and positive cone tests."""
from check import *
from flint import fmpz_mat as FM
BITS=88
SCALE=1<<(68+3*BITS)
ERR=SCALE//1000000+1

@lru_cache(None)
def transform(n,d,lo,hi,xaxis=False):
    q=Poly([A(lo),A(hi)-A(lo)])
    if xaxis:q=(q-XC)*(1/XW)
    return FM([[quant(v,BITS)for v in bern(p(q),d)]for p in chebs(n)])

@lru_cache(None)
def powers(i,j,den):
    # Closed dyadic interval [i,j]/den; i*j>=0. Return extrema scaled by den^(A1-1).
    return [tuple(sorted((i**k*den**(A1-1-k),j**k*den**(A1-1-k))))for k in range(1,A1)]

def cone(d,e,w,z):
    return d>0 and w>0 and khi*z*z<2000*d*w and 100*e*e<15*d*w

def test(row,w,z,lo,hi,den):
    d=(row[0]-ERR)*den**(A1-1);a=b=row[1]*den**(A1-1)
    for u,v,(l,h) in zip(row[2::2],row[3::2],powers(lo,hi,den)):
        d+=u*(l if u>0 else h);a+=v*(h if v>0 else l);b+=v*(l if v>0 else h)
    e=max(a,-b)+ERR*den**(A1-1)
    if cone(d,e,w*den**(A1-1),z*den**(A1-1)):return True
    if den==64:return False
    return test(row,w,z,2*lo,lo+hi,den*2) and test(row,w,z,lo+hi,2*hi,den*2)

def task(args):
    a,x0,x1,ti,low,high=args
    xr=transform(A3,A3-1,x0,x1,True)
    bottom=TC+TW*A(low);top=TC+TW*A(high)
    positive=A(x0)>=0
    assert positive or A(x1)<=0
    m,z,y=(FM([a[-3*A3+i*A3:-3*A3+(i+1)*A3 or None]for i in range(3)])*xr).tolist()
    alpha=450 if wide else (290 if klo==7 else 330)
    assert A(alpha)/100<=A('1.1')*A(klo).sqrt() or klo==9 and alpha==330
    w=[(int(c) if positive else int(alpha*b//100-c))<<BITS for b,c in zip(y,m)]
    z=[(abs(int(c))<<BITS)+ERR for c in z]
    mats=[FM(A2,A3,a[k*A2*A3:(k+1)*A2*A3])*xr for k in range(2*A1)]
    def part(u,v,den):
        kl=km+kw*u/den;kh=km+kw*v/den
        end=(kh-1)/(1-top)/kh.sqrt()/R
        if not positive:end*=1-bottom*(kl.sqrt()-A(x1))**2/2
        assert 0<end<1
        limit=(int(((2*end-1)*32768).upper().ceil().unique_fmpz()),-15)
        rr=transform(A2,53,'-1',limit).transpose()
        grids=[(rr*m).entries()for m in mats]
        for i,r in enumerate(zip(*grids)):
            j=i%A3;ww=w[j]-ERR;row=list(map(int,r))
            d=row[0]-sum(map(abs,row[2::2]))-ERR
            e=sum(map(abs,row[1::2]))+ERR
            if cone(d,e,ww,z[j]):continue
            if u*v>=0 and test(row,ww,z[j],u,v,den):continue
            if den==8:
                print('refusal',low,high,x0,x1,ti,u,v,i//A3,j,d/SCALE,e/SCALE,ww/SCALE,z[j]/SCALE,flush=True)
                return 1
            if u*v<0:return part(-1,0,1)+part(0,1,1)
            return part(2*u,u+v,2*den)+part(u+v,2*v,2*den)
        return 0
    return part(-1,1,1)

def middle(keep,threads):
    assert sum(sum(map(abs,v))for i,v in keep)<1<<110
    n=keep[-1][0]+1
    raw=FM([v for i,v in keep])
    def jobs():
        positive=[('0','2'),('2','4'),('4',sys.argv[8])] if wide else [('0','2'),('2',sys.argv[8])]
        for lo,hi,sides in [('-1','1',positive+[('-1.5','0')])]+[(a,b,[('-2.95','-2.225'),('-2.225','-1.5')])for a,b in zip(['-1','-.25','.25','.625'],['-.25','.25','.625','1'])]:
            tform=transform(n,n+8,lo,hi).tolist()
            mat=FM([tform[i]for i,v in keep]).transpose()*raw
            for i in range(mat.nrows()):
                row=[int(mat[i,j])for j in range(mat.ncols())]
                for x0,x1 in sides:yield row,x0,x1,i,lo,hi
    with Pool(threads)as pool:bad=sum(pool.imap_unordered(task,jobs()))
    assert not bad,bad
    print('middle PASS',flush=True)
