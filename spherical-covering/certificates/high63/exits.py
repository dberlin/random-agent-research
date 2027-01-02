"""Exit bounds on an adaptive dyadic grid."""
from flint import arb as A

class Grid:
    def __init__(self,n):
        self.n=n;self.w=A(1)/n;self.al=1-self.w
        self.ah=A(n-1)/2;self.aH=A(n)/2;self.half=A('.5');self.sqrt=A(n).sqrt()
        self.I=A.pi().sqrt()*self.ah.gamma()/self.aH.gamma()
        self.J=A.pi()/self.ah/self.I
        self.cache={};self.groups={}
        self.N=2**16;self.top=7*self.N//8

    def node(self,i):
        if i in self.cache:return self.cache[i]
        c=A(i)/self.N;n=self.n;d=1-c*c
        I=d.beta_lower(self.ah,self.half)/2
        J=d.beta_lower(self.aH,self.half)/2
        if i<0:I=self.I-I;J=self.J-J
        h=d**self.ah/((n-1)*I);H=d**self.aH/(n*J);g=h-c
        L=H*g/(h*d);k1=self.w-H*g/d;ell=h*(1-self.al*c/H)
        k2=self.w-H*ell
        ans=self.I/I,h,H,L,k1,k2,g,H-c,ell
        self.cache[i]=ans
        return ans

    def grp(self,a,b):
        key=a,b
        if key in self.groups:return self.groups[key]
        n=self.n;left=self.node(a);right=self.node(b)
        c=A(a).union(A(b))/self.N;d=1-c*c
        psi,h,H,_,_,_,g,G,_=[x.union(y) for x,y in zip(left,right)]
        hc=(n-1)*h*g/d;Hc=n*H*G/d
        r=H/h
        Lc=r/d*((n*H-(n-1)*h-c)*g/d+hc-1+2*c*g/d)
        kc=-(Hc*g+H*(hc-1)+2*c*H*g/d)/d
        jc=-hc*(H-self.al*c)-h*(Hc-self.al)
        dc=A(0,A(b-a)/(2*self.N));mid=self.node((a+b)//2)
        if (b-a)%2:dc=A(0,A((b-a+1)//2)/self.N)
        L=mid[3]+dc*Lc;k1=mid[4]+dc*kc;k2=mid[5]+dc*jc
        ans=(H,L,k1,k2),(Hc/hc,Lc/hc,kc/hc,jc/hc),psi/(hc*g*g)
        self.groups[key]=ans
        return ans

