from exits import Grid,A

class Envelope(Grid):
    def __init__(self,n):
        super().__init__(n);self.N=4096;self.top=self.N*7//8
        self.wide={}

    def wide_der(self,i,j):
        if (i,j) in self.wide:return self.wide[i,j]
        if j-i==1:q=self.grp(i,j)[1]
        else:
            k=(i+j)//2
            q=tuple(x.union(y) for x,y in zip(self.wide_der(i,k),self.wide_der(k,j)))
        self.wide[i,j]=q;return q

    def bound(self,k,w,r,pars,depth):
        n=self.n;cmin,cmax,h0,H0,g0,ell,L0,k1,k2,C=r
        fac,el,nu,disp,Delta=pars
        mu=(n-k+A(0,w+disp*n))/(n-1)
        lo=(int(float((2*(k-w)/n-1)*self.N))-1)
        assert lo>(-self.N) and A(lo)/self.N<2*(k-w)/n-1
        i=int(float(cmin*self.N))-1;j=int(float(cmax*self.N))+1
        assert A(i)/self.N<cmin and cmax<A(j)/self.N
        def direct(a,b):
            left=self.node(a);right=self.node(b)
            h=left[1].union(right[1]);H=left[2].union(right[2]);g=left[6].union(right[6]);c=(A(a).union(A(b)))/self.N
            if b<=0:
                d=1-c*c
                LL=A(0).union((g/d.sqrt()).upper());kk=A(1)/n-H*g/d
                q=H,LL,kk,A(0).union(1/A(n))
            else:q=self.grp(a,b)[0]
            if b<=i:
                z=h0-right[1]
                den=C*(h0*right[-1]-ell*right[1])-1
                if z>0:den=den.max(z*z/(g0*(2*g0+z)))
            elif a>=j:
                z=((left[1]-h0)/g0).lower()
                den=z.exp()-1-z if z>0 else A(0)
            else:return None
            if not den>0:return None
            t,u,v,x=[m-y for m,y in zip(q,(H0,L0,k1,k2))]
            return abs(u),(-v).max(0),abs(t-mu*u),abs(x-mu*v),den.sqrt()
        # target values are only pruning suggestions
        q=direct(lo,lo+1)
        best=[(e/q[4]).upper() for e in q[:4]]
        best[1]=best[1].max(A('.08' if depth else '.10')*k1/fac).upper()
        best[3]=best[3].max(A('.22' if depth else '.42')/n).upper()
        best[2]=best[2].max(A('.93' if depth else '1.03')*H0/(C*h0*self.node(0)[-1]).sqrt()).upper()
        best=[(x*A('1.01' if depth else '1.025')).upper() for x in best]
        assert all(v.is_finite() and v>=0 for v in best)
        def update(m,z):
            assert z.is_finite()
            if not z<=best[m]:
                best[m]=best[m].max(z*A('1.02' if depth else '1.04')).upper()
                assert best[m].is_finite()
        def test(a,b):
            t=direct(a,b)
            if t is not None:
                assert all(z.is_finite() for z in t)
                if all(z<=m*t[4] for z,m in zip(t,best)):return
            if t is None or (a>=0 and max(i-b,a-j)<210 and b-a<=16):
                if b-a>16:
                    m=(a+b)//2;test(a,m);test(m,b);return
                der=self.wide_der(min(i,a),max(j,b))
                s=(g0*(2*g0+(h0-self.node(a)[1]).max(0))).sqrt()
                h,l,u,v=der
                alt=[abs(l)*s,abs(u)*s,abs(h-mu*l)*s,abs(v-mu*u)*s]
                assert all(z.is_finite() for z in alt)
                if t is None or all(z<=m for z,m in zip(alt,best)):
                    for m,z in enumerate(alt):update(m,z)
                    return
                vals=[z.min(t[m]/t[4]) for m,z in enumerate(alt)]
                if b-a==1 or all(z<=m for z,m in zip(vals,best)):
                    for m,z in enumerate(vals):update(m,z)
                    return
            if b-a>1:
                m=(a+b)//2;test(a,m);test(m,b)
            else:
                assert t is not None
                for m,z in enumerate(t[:4]):update(m,z/t[4])
        for a in range(lo//256*256,self.top,256):test(max(lo,a),a+256)
        z=((A(self.top)/self.N-h0)/g0).lower()
        sc=(z.exp()-1-z).sqrt();assert z>0 and sc>0 and mu>0 and mu<1
        for m,x in enumerate([1,1,2,2]):best[m]=best[m].max(x/sc).upper()
        eL,ekm,eT,eK=[v*fac for v in best]
        return [z.upper() for z in (ekm/k1,-L0*ell/k1,nu*L0*el/k1,nu*eL/(2*k1.sqrt()),eT/k1.sqrt(),eK/(n*k1),disp,Delta)]
