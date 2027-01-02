"""Root and price constraints using a bivariate root proposal."""
from check import *

def root_poly(n):
    tab=[]
    for w in nodes(n):
        t=TC+TW*w;M,W=moment_power(t,centers(t)[0],180);row=[]
        for v in nodes(n):
            k=15+3*v;x=A('3.6');target=(1-1/k)/(1-t)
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
    a=root_poly(20); s=Mat([row[::P]for row in coeff]); n=138
    assert ellipse(a)<5 and ellipse(s)<1
    shift=a[0,0];a[0,0]=0; r=envelope(a);a[0,0]=shift
    assert shift-r>A('2.9') and shift+r<A('4.09')
    fields=[]
    for w,xs,ss in zip(nodes(n),values(a,n),values(s,n)):
        t=TC+TW*w;M,W=moment_power(t,centers(t)[0],400);row=[]
        for v,x,price in zip(nodes(n),xs,ss):
            k=15+3*v; h=(1-t); m=M(x); z=W(x);g=(1-t*x*x)**((1-1/t)/2)
            q=1-h*x*m;b=1-h*z*(x+m);d=q-k*b
            row.append([k*h*x*z-(k-1),m-price*g,price*g-(1-A('.395')*t)*m,
                        k-(k-A('.44')+A('.32')*t*k)**2*(h*m)**2,k*(h*m)**2-1,q,-b,k*b+A('1.1')*q,d,
                        (A('.995')*h*m)**2-k*(A('.55')*d)**2,k*(A('.85')*d)**2-(h*m)**2,
                        -A('.995')*k*b-2*q*d])
        fields.append(row)
    for i in range(12):
        p=dct(n)*Mat([[cell[i]for cell in row]for row in fields])*dct(n).transpose()
        if i==0:
            assert envelope(p)+A('1e-17')<A('1e-14')
            continue
        d=24; tab=p.tolist(); v=sum(norm(row[d:] if j<d else row)for j,row in enumerate(tab))+A('1e-17')
        conversion=Mat([bern(r(2*X-1),d)for r in chebs(d)])
        grid=conversion.transpose()*Mat([row[:d]for row in tab[:d]])*conversion
        assert all(x-v>A('1e-6')for x in grid.entries()),(i,v)
    print('center PASS',flush=True)

