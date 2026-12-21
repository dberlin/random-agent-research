# Search for a "GoodClass" (the group hypothesis of DepthThree.core in the Lean project) in finite groups.
# GoodClass G C: C closed under inverse and conjugation; every u in C is [b a b^-1, a] with a, b in C;
# every u in C is v*w with v, w involutions-or-1, each a commutator; C generates G.
import sys, itertools, time
def mul(p, q): return tuple(p[i] for i in q)          # (p*q)(i) = p(q(i))
def inv(p):
    r = [0]*len(p)
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
def closure(gens):
    n = len(gens[0]); e = tuple(range(n)); seen = {e}; fr = [e]
    while fr:
        nx = []
        for g in fr:
            for s in gens:
                h = mul(s, g)
                if h not in seen: seen.add(h); nx.append(h)
        fr = nx
    return seen
def order(p):
    e = tuple(range(len(p))); k = 1; q = p
    while q != e: q = mul(q, p); k += 1
    return k
def analyse(name, gens):
    t0 = time.time()
    G = closure(gens); n = len(gens[0]); e = tuple(range(n))
    ginv = [inv(s) for s in gens]
    cls = {}; reps = []
    for g in G:
        if g in cls: continue
        cid = len(reps); reps.append(g); cls[g] = cid; fr = [g]
        while fr:
            nx = []
            for x in fr:
                for s, si in zip(gens, ginv):
                    y = mul(mul(s, x), si)
                    if y not in cls: cls[y] = cid; nx.append(y)
            fr = nx
    members = [[] for _ in reps]
    for g, c in cls.items(): members[c].append(g)
    # commutator classes
    comm = set()
    for a in reps:
        ai = inv(a)
        for b in G:
            comm.add(cls[mul(mul(a, b), mul(ai, inv(b)))])
    invol = [g for g in G if g != e and mul(g, g) == e and cls[g] in comm] + [e]
    invreps = [r for r in reps if (r == e or mul(r, r) == e) and cls[r] in comm]
    S = set()
    for v in invreps:
        for w in invol: S.add(cls[mul(v, w)])
    S.discard(cls[e])
    X = set(S); rounds = 0
    while True:
        rounds += 1
        Xel = [g for c in X for g in members[c]]
        hit = set()
        for c in X:
            a = reps[c]; ai = inv(a)
            for b in Xel:
                ap = mul(mul(b, a), inv(b))
                u = mul(mul(ap, a), mul(inv(ap), ai))
                cu = cls[u]
                if cu in X: hit.add(cu)
            if hit == X: break
        if hit == X: break
        X = hit
        if not X: break
    Xel = [g for c in X for g in members[c]]
    gen_ok = bool(Xel) and len(closure(Xel[:1] + [members[c][-1] for c in X] + Xel[:40])) == len(G) if Xel else False
    if Xel and not gen_ok: gen_ok = len(closure(Xel)) == len(G)
    inv_ok = all(cls[inv(reps[c])] in X for c in X)
    desc = sorted((order(reps[c]), len(members[c])) for c in X)
    sr = sorted((order(reps[c]), len(members[c])) for c in S)
    print(f"{name}: |G|={len(G)} classes={len(reps)} all-commutators={len(comm)==len(reps)} "
          f"strongly-real-split classes={len(S)} -> GoodClass {'FOUND' if (X and gen_ok and inv_ok) else 'NONE'} "
          f"(largest: {len(X)} classes, {len(Xel)} elements, orders/sizes {desc}; generates={gen_ok}; inverse-closed={inv_ok}; rounds={rounds}; {time.time()-t0:.1f}s)")
    sys.stdout.flush()
def cyc(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for i in range(len(c)): p[c[i]] = c[(i+1) % len(c)]
    return tuple(p)
def alt(n): return [cyc(n, (0, 1, i)) for i in range(2, n)]
def psl2p(p):
    t = tuple([(x+1) % p for x in range(p)] + [p])
    s = [0]*(p+1)
    for x in range(1, p): s[x] = (-pow(x, p-2, p)) % p
    s[0] = p; s[p] = 0
    return [t, tuple(s)]
def gf2k(k, poly):
    def m(a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            a <<= 1
            if a >> k: a ^= poly
            b >>= 1
        return r
    return m
def psl2_2k(k, poly):
    q = 1 << k; m = gf2k(k, poly)
    def invq(a):
        for b in range(1, q):
            if m(a, b) == 1: return b
    gens = [tuple([x ^ (1 << i) for x in range(q)] + [q]) for i in range(k)]
    s = [0]*(q+1); s[0] = q; s[q] = 0
    for x in range(1, q): s[x] = invq(x)
    return gens + [tuple(s)]
def matgroup_points(p, d, mats, projective):
    vecs = [v for v in itertools.product(range(p), repeat=d) if any(v)]
    if projective:
        def norm(v):
            for x in v:
                if x: c = pow(x, p-2, p); return tuple((c*y) % p for y in v)
        pts = sorted(set(norm(v) for v in vecs))
    else:
        norm = lambda v: v; pts = vecs
    idx = {v: i for i, v in enumerate(pts)}
    gens = []
    for M in mats:
        gens.append(tuple(idx[norm(tuple(sum(M[i][j]*v[j] for j in range(d)) % p for i in range(d)))] for v in pts))
    return gens
def elem(d, i, j, p):
    M = [[1 if a == b else 0 for b in range(d)] for a in range(d)]; M[i][j] = 1; return M
