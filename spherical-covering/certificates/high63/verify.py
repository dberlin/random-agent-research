"""Certify uninterrupted K intervals by adaptive shared-a charts."""
import sys
from multiprocessing import Pool
from chart import price,concentration,A,targets,ctx
from envelope import Envelope
from terminal import comparison,contracts


def start(n):
    return next(v for m,v in [(343,50),(336,40),(251,30),(181,24),(101,18)] if n>=m)


def run(n):
    assert 101<=n<=365
    ctx.prec=160
    e=Envelope(n)
    low=1000*start(n);high=targets(n)
    total=charts=leaves=0;worst=None;failed=[]
    def check(u,v,d):
        nonlocal total,worst,leaves
        k=(u+v)/2;w=(v-u)/2
        state,pars=concentration(p,k,w)
        cost=e.bound(k,w,state,pars,d)
        top=v+n*cost[-2]
        assert abs(top-p.k)<p.half and abs(u-p.k)<p.half
        F=p.moments(u.union(top))
        N=[92,152,220,320][d]
        nodes=[A('.81'),A('1.33')] if d<2 else [A('.68'),A('.90'),A('1.18'),A('1.52')]
        q=comparison(n,u,top,cost,F,N,nodes)
        if q[0]>0:
            total+=N;leaves+=1
            if worst is None or q[0]<worst[0]:worst=q[0],i,d
        elif d==3:failed.append((float(u),float(v),float(q[0])))
        else:check(u,k,d+1);check(k,v,d+1)
    covered=low
    for i in range(12,86):
        l=1000+(4*i-2)*(n-1);h=l+4*(n-1)
        if l>=high:break
        if h<=low:continue
        assert max(l,low)==covered
        covered=min(h,high)
        p=price(n,i);charts+=1
        check(A(max(l,low))/1000,A(covered)/1000,0)
    assert covered==high
    contracts.cache_clear()
    return n,low,high,charts,leaves,total,float(worst[0]),worst[1],worst[2],failed


def main(ns):
    ok=True
    with Pool(min(len(ns),2)) as pool:
        for line in pool.imap(run,ns):
            print('PASS' if not line[-1] else 'REFUSED',*line,flush=True)
            if line[-1]:ok=False
    assert ok
    print('PASS dimensions',len(ns))
if __name__=='__main__':
    a=list(map(int,sys.argv[1:]))
    main(range(a[0],a[1]+1) if len(a)==2 else a)
