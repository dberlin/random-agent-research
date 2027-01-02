"""Root and price constraints using a bivariate root proposal."""
from check import *

def root_poly(n):
    tab=[]
    for w in nodes(n):
        t=TC+TW*w;M,W=moment_power(t,centers(t)[0],320);row=[]
        for v in nodes(n):
            k=km+kw*v;x=(k-1)/(1-t)/k.sqrt();target=(1-1/k)/(1-t)
            for _ in range(7):
                z=W(x);x=(x-(x*z-target)/(z+x*(x*z-1)/(1-t*x*x))).mid()
            row.append(x)
        tab.append(row)
    return Mat([[v.mid()for v in row]for row in (dct(n)*Mat(tab)*dct(n).transpose()).tolist()])

def envelope(a):return sum(norm(row) for row in a.tolist())

def ellipse(a):return sum((1<<(i+j))*v.abs_upper()for i,row in enumerate(a.tolist())for j,v in enumerate(row))

def values(a,n):
    left=Mat([[p(x)for p in chebs(a.nrows())]for x in nodes(n)])
    right=Mat([[p(x)for p in chebs(a.ncols())]for x in nodes(n)])
    return (left*a*right.transpose()).tolist()

def center_test(coeff):
    a=root_poly(17); s=Mat([row[::P]for row in coeff]); n=160 if wide else 112
    assert ellipse(a)<(A('5.4') if wide else 4) and ellipse(s)<1
    if wide:assert envelope(s)<A('.0002')
    shift=a[0,0];a[0,0]=0; r=envelope(a);a[0,0]=shift
    assert shift-r>A('1.8') and shift+r<A('4.8' if wide else '3.4')
    fields=[]
    for w,xs,ss in zip(nodes(n),values(a,n),values(s,n)):
        t=TC+TW*w;M,W=moment_power(t,centers(t)[0],360);row=[]
        for v,x,price in zip(nodes(n),xs,ss):
            k=km+kw*v; h=(1-t); m=M(x); z=W(x);g=(1-t*x*x)**((1-1/t)/2)
            q=1-h*x*m;b=1-h*z*(x+m);d=q-k*b
            margin=A('.45')-A('.28')*t*k if wide else A('.42')
            row.append([k*h*x*z-(k-1),m-price*g,price*g-(1-A('.389' if wide else '.309')*t)*m,
                        k-(k-margin)**2*(h*m)**2,k*(h*m)**2-1,q,-b,k*b+A('1.1')*q,d,
                        (A('.99')*h*m)**2-k*(A('.55')*d)**2,k*(A('.85')*d)**2-(h*m)**2,
                        -A('.99')*k*b-2*q*d])
        fields.append(row)
    for i in range(12):
        p=dct(n)*Mat([[cell[i]for cell in row]for row in fields])*dct(n).transpose()
        if i==0:
            assert envelope(p)+A('1e-16')<A('1e-14'),envelope(p)
            continue
        d=14; tab=p.tolist(); v=sum(norm(row[d:] if j<d else row)for j,row in enumerate(tab))+A('1e-13')
        conversion=Mat([bern(r(2*X-1),d)for r in chebs(d)])
        grid=conversion.transpose()*Mat([row[:d]for row in tab[:d]])*conversion
        assert all(x-v>A('1e-5')for x in grid.entries()),(i,v,min(float(x)for x in grid.entries()))
    print('center PASS',flush=True)

