"""Tail rectangles and global linear support for the auxiliary price."""
from check import *

def power(n):return Mat([[p[i]for i in range(n)]for p in chebs(n)])

def berns(coeff):
    d=2*D+42
    rows=Mat([[v for j in range(K)for v in row[j*P+1:(j+1)*P]]for row in coeff])
    # Power in t,lambda; Bernstein in V on [0,R].
    weights=Mat([bern((X*R)**j,d)for j in range(D+1)])
    grid=Mat(T*K*3,D+1,(power(T).transpose()*rows).entries())*weights
    grid=Mat(T,K*3*(d+1),grid.entries()).tolist()
    out=[]
    for row in grid:
        vals=(power(K).transpose()*Mat(K,3*(d+1),row)).transpose().tolist()
        polys=[Poly(v)for v in vals]
        out.append(polys+[polys[j+1]-polys[j]for j in range(2*d+1) if j!=d])
    scale=power(T).transpose()*Mat([row[::P]for row in coeff])*power(K)
    return out,[Poly(v)for v in scale.tolist()]

def bounds(row):
    lo=hi=row[0]
    for v in row[1:]:lo=lo.min(v);hi=hi.max(v)
    return lo.lower(),hi.upper()

def tails(coeff):
    tab,scale=berns(coeff);d=2*D+42
    for i in range(1024):
        z=A(2*i+1-1024)/1024+A(0,A(1)/1024); k=27+3*z; root=k.sqrt()
        end=((k.upper()-1)/k.upper().sqrt()/(1-TH)).upper()
        assert end<R
        a=end/R
        restrict=Mat([[comb(l,h)*a**h*(1-a)**(l-h)if h<=l else Z for h in range(d+1)]for l in range(d+1)])
        fields=Mat(T*3,d+1,[p(z) for row in tab for p in row[:3*(d+1)]])
        vals=Mat(T,3*(d+1),(fields*restrict.transpose()).entries()).tolist()
        cols=[Poly(list(col))for col in zip(*vals)]
        cols.extend([Poly([p(z)for p in col])for col in list(zip(*tab))[-2*d:]])
        s=Poly([p(z)for p in scale])
        for j in range(16):
            w=A(2*j+1-16)/16+A(0,A(1)/16); t=TC+TW*w; rho=(k-1)/(1-t)
            b=((k.lower()-1)/k.lower().sqrt()).union((k.upper()-1)/k.upper().sqrt())/(1-t)
            vals=[p(w)for p in cols];hh=[a*b for a in vals[:d+1]];cc=[a/root for a in vals[d+1:2*d+2]];bb=vals[2*d+2:3*d+3]
            hm,hp=bounds(hh);cm,cp=bounds(cc);bm,bp=bounds(bb)
            assert hm>0 and cm<=0<=cp
            assert all(y>0 for y in vals[-2*d:-d]),('derivative',i,j)
            dn,dp=bounds(vals[-d:]);dn=dn.min(Z)*d*b/(R*root);dp=dp.max(Z)*d*b/(R*root)
            slope=A('.7')*k.mid()/(1-t.mid()*k.mid())**2;assert slope<A('1.7')*k
            ell=1-A('.46')/k+A('.24')*t
            assert all(v-slope*(end*l/(d*b)-ell)>A('.47')for l,v in enumerate(bb)),('support',i,j)
            ca=cp.max(-cm);ba=bp.max(-bm)
            f=s(w)*(1-2*t)*((1-t)*(U**2/2+t*U**4/4+t*t*U**6/6)).exp()
            p=f-(A('1.01')+hp)/U-(ca+A('.00001'))*root
            W=2*f-A('1.01')/U-A('1.8')*root*(1+1/U)
            a=ca*root*(1/U+THETA)+(ba+A('.005'))/U
            assert p>0 and W>0 and a*a<A('.145')*p*W and k<2500*p*W,('positive',i,j)
            W=A('1.1')*k-1/(root*UL);dmax=(hp-rho*cm).abs_upper()
            for l in range(d+2):
                h=hh[min(l,d)];c=cc[min(l,d)];g=hh[max(0,l-1)];e=cc[max(0,l-1)]
                v=A(l)/(d+1);cv=(1-v)*c+v*e;hv=(1-v)*h+v*g
                disc=(end/b*v*(rho*(e-A('1e-9'))-g)).min(Z)
                for lam in (Z,1/(root*UL)):
                    price=cv-A('1e-9')+(1-t)*hv+lam*(disc-t*(dmax+1)-A('1.01'))
                    assert price>0,('negative',i,j,l,price)
                    for m in (Z,1/(root*UL)):
                        assert (1+rho*m)**2<2500*price*W
                        fac=1-THETA*(1+rho*m)
                        a1=fac*cv+lam*((A('.09')*root*cp+t*k*dp).min(root*(A('.545')*cp-cm/2))-bm+A('.005'))
                        a2=-fac*cv+lam*(bp+(-A('.09')*root*cm-t*k*dn).min(root*(cp/2-A('.545')*cm))+A('.005'))
                        assert a1*a1<A('.15')*price*W and a2*a2<A('.15')*price*W,('negative cone',i,j,l,a1,a2,price,W)
    print('tails and support PASS',flush=True)

