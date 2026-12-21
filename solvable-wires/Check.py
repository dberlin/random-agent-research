import itertools, math, random
# ---------- F4 and S4 ----------
# elements 0,1,2,3 = 0,1,w,w^2 ; addition = xor on (a,b) coding: 0=00,1=01,w=10,w^2=11
code={0:0,1:1,2:2,3:3}  # as bit pairs: w=2 (10), w^2=3 (11)=w+1
def add(x,y): return x^y
def mulw(x,c):  # multiply by w^c
    for _ in range(c%3):
        x={0:0,1:2,2:3,3:1}[x]
    return x
def frob(x,s): return x if s%2==0 else {0:0,1:1,2:3,3:2}[x]
def perm(u,c,s): return tuple(add(u,mulw(frob(z,s),c)) for z in range(4))
G={}
for u in range(4):
    for c in range(3):
        for s in range(2):
            G[(u,c,s)]=perm(u,c,s)
assert len(set(G.values()))==24
inv={p:k for k,p in G.items()}
def comp(p,q): return tuple(p[q[z]] for z in range(4))
# composition law
for (u1,c1,s1),p in G.items():
    for (u2,c2,s2),q in G.items():
        u,c,s=inv[comp(p,q)]
        assert u==add(u1,mulw(frob(u2,s1),c1)) and c==(c1+(-1)**s1*c2)%3 and s==(s1+s2)%2
print("semilinear description: 24 distinct permutations, composition law ok")
def pibit(p): return 1 if p[0] in (1,3) else 0
# ---------- upper circuit of the paper (n^2+3n) ----------
def lg(u): return {1:0,2:1,3:2}.get(u,0)
def upper(word):
    n=len(word); wires=0
    par=[(inv[p]) for p in word]
    bot=[]
    for i in range(n):
        r=0
        for j in range(i):
            u,c,s=par[j]; r+=3*s; wires+=1
            if j==i-1: r+= 2*(((-1)**s)*(c-lg(u)))   # same wire
        u,c,s=par[i]; r+=2*lg(u); wires+=1
        bot.append(r%6)
    def phi(r): return (2*((-1)**(r%2))*((r*2)%3 if False else ((r%3)*2%3)))%6  # r=3p+2t -> t = 2r mod 3
    mid=[]
    for i in range(n):
        m=0
        for j in range(i+1):
            m+=phi(bot[j]); wires+=1
        m+=3*(1 if par[i][0]!=0 else 0); wires+=1
        mid.append(m%6)
    top=0
    for i in range(n):
        x=mid[i]; e=(2*x)%3
        top+= 3 if (x%2==1 and e!=1) else 0; wires+=1
    return (1 if top%6!=0 else 0), wires
perms=list(G.values())
for n in range(1,4):
    for word in itertools.product(perms,repeat=n):
        prod=(0,1,2,3)
        for p in word: prod=comp(prod,p)
        o,wc=upper(word)
        assert o==pibit(prod) and wc==n*n+3*n,(n,word)
random.seed(1)
for n in range(4,12):
    for _ in range(3000):
        word=[random.choice(perms) for _ in range(n)]
        prod=(0,1,2,3)
        for p in word: prod=comp(prod,p)
        o,wc=upper(word); assert o==pibit(prod) and wc==n*n+3*n
print("upper circuit: exhaustive n<=3, random n<=11, wires n^2+3n ok")
# ---------- S3 circuit, all 64 predicates ----------
def s3circuit(word,f,beta):
    # word: list of (x,t); f: dict (r,T)->0/1 ; returns output, wires
    n=len(word); wires=0
    blocks=[list(range(a,min(a+beta,n))) for a in range(0,n,beta)]
    sp=len(blocks)
    Gres={}
    for bl in blocks:
        for j in bl:
            r=4*word[j][0]; wires+=1
            for jj in bl:
                if jj<j: r+=3*word[jj][1]; wires+=1
            Gres[j]=r%6
    Pres=[]
    for i,bl in enumerate(blocks):
        r=0
        for j in range(bl[0]): r+=3*word[j][1]; wires+=1
        Pres.append(r%6)
    Pall=0
    for j in range(n): Pall+=3*word[j][1]; wires+=1
    Pall%=6
    def gout(res,mult=1):  # 4*((-1)^v x)
        x=(res*4*4)%6//2 if False else None
    def gval(res):
        x=res%3   # 4x+3v mod 3 = x
        v=res%2
        return (4*(((-1)**v)*x)*1)%6
    inv2=2
    al={T:[f[(0,T)], ((f[(1,T)]-f[(2,T)])*inv2)%3, ((f[(1,T)]+f[(2,T)]-2*f[(0,T)])*inv2)%3] for T in (0,1)}
    be=[((al[0][k]+al[1][k])*inv2)%3 for k in range(3)]
    ga=[((al[0][k]-al[1][k])*inv2)%3 for k in range(3)]
    terms=[]  # (kappa, e, list of blocks (with multiplicity), list of prefix blocks, useT)
    for useT,co in ((0,be),(1,ga)):
        terms.append((co[0],0,[],[],useT))
        for i in range(sp): terms.append((co[1],1,[i],[i],useT))
        for i in range(sp):
            for i2 in range(sp):
                terms.append((co[2]*2,2,[i,i2],[i,i2],useT))
                terms.append((-co[2]*2,2,[i],[i,i2],useT))
                terms.append((-co[2]*2,2,[i2],[i,i2],useT))
    top=0
    for kappa,e,bls,pref,useT in terms:
        res=0
        for i in bls:
            for j in blocks[i]: res+=gval(Gres[j]); wires+=1
        for i in pref: res+=Pres[i]; wires+=1
        if useT: res+=Pall; wires+=1
        res%=6
        L=(res*4)%6//2 if False else None
        Lm=(res%3)  # residue = 4L+3sigma -> mod 3 = L
        sg=(-1)**(res%2)
        val=(kappa*sg*(Lm**e))%3
        top+=4*val; wires+=1
    return (1 if top%6!=0 else 0), wires, len(terms)
def s3prod(word):
    r=0;T=0
    for x,t in word:
        r=(r+((-1)**T)*x)%3; T=(T+t)%2
    return r,T
letters=[(x,t) for x in range(3) for t in range(2)]
keys=[(r,T) for r in range(3) for T in range(2)]
cnt=0
for n in range(1,5):
    for beta in (1,2,3):
        words=list(itertools.product(letters,repeat=n))
        for mask in range(64):
            f={k:(mask>>i)&1 for i,k in enumerate(keys)}
            for w in words:
                o,_,_=s3circuit(w,f,beta); cnt+=1
                assert o==f[s3prod(w)],(n,beta,mask,w)
random.seed(2)
for n in (7,10):
    for _ in range(300):
        w=[random.choice(letters) for _ in range(n)]
        mask=random.randrange(64); f={k:(mask>>i)&1 for i,k in enumerate(keys)}
        for beta in (2,3,4):
            o,wc,nt=s3circuit(w,f,beta)
            sp=-(-n//beta)
            assert o==f[s3prod(w)] and nt==2+2*sp+6*sp*sp and wc<=n*beta+n*sp+n+nt*(2*beta+4)
print("S3 circuit: all 64 predicates, n<=4 exhaustive (%d runs), random n=7,10; wire bound ok"%cnt)
# quotient S4 -> S3 is (u,c,s)->(c,s): check homomorphism onto affine maps of F3
for (u1,c1,s1),p in G.items():
    for (u2,c2,s2),q in G.items():
        u,c,s=inv[comp(p,q)]
        assert (c,s)==((c1+(-1)**s1*c2)%3,(s1+s2)%2)
print("quotient map ok")
# ---------- parameters ----------
def P(b): return 2+3**b*(1+2*b*(1+4*2**b))
def params(m,d):
    l=math.ceil(math.log2(m)); Q=3*2**d-2; A=(2**(d+1)-1)*2**d*l*(d+1)+d
    K=16*Q*A*d+2*l*m
    first=None; superlin=None
    for e in range(4,4000):
        n=2**e; b=math.isqrt(2*e-1)+1 if (math.isqrt(2*e))**2!=2*e else math.isqrt(2*e)
        assert b*b>=2*e and (b-1)**2<2*e
        A0=(2**(d+1)-1)*(2**d*2*b*2**b+1)
        ok= P(b)*Q*2*A0<=n and 4*l<=n*n
        if ok and first is None: first=e
        if ok and n*n>K*P(b)**2*n and superlin is None: superlin=e
        if first and superlin: break
    return K,first,superlin
for m,d in ((6,1),(6,2),(6,3),(15,1)):
    print("m,d",m,d,"K, log2 n where hypotheses first hold, log2 n where bound exceeds n:",params(m,d))
for e in (100,200,400,1000,10**4,10**6):
    b=math.isqrt(2*e-1)+1
    print("log2 n",e,"b",b,"log2 P^2 / sqrt(log2 n) =",2*math.log2(P(b))/math.sqrt(e))
print("limit constant 2*sqrt2*log2(6) =",2*math.sqrt(2)*math.log2(6))
