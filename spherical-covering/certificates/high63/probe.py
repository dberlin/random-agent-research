"""Isolated endpoint checks, separate from the dimension-interval theorem."""
from jet import A,Price,charts,targets
from chart import price,concentration
from envelope import Envelope
from terminal import comparison


def probe(n,b,p):
    k=A(b)/1000
    state,pars=concentration(p,k,A(0))
    cost=Envelope(n).bound(k,A(0),state,pars,1)
    top=k+n*cost[-2]
    assert abs(top-p.k)<p.half and abs(k-p.k)<p.half
    F=p.moments(k.union(top))
    v=comparison(n,k,top,cost,F,240,[A('.81'),A('1.33')])
    assert v[0]>0
    print('PASS n,K,margin,index,R,lead,cubic,quartic,pair',n,b/1000,*(float(z) for z in v))


for n in (46,75,200,399):
    values=[max(8000,150*n),targets(n)]
    if n<100:
        for _,b,y in charts([n],{n:values}):
            probe(n,b,Price(n,b,y,64,'.1'))
    else:
        for b in values:
            i=round((b-1000)/(4*(n-1)))
            probe(n,b,price(n,i))
