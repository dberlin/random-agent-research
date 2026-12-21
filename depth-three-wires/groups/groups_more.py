# Finite fields and further permutation groups for label_class_search.py: PSL(2,q), PSL(3,q), PSU(3,q), Sz(8).
# and more "minimal simple" groups (all proper subgroups solvable): PSL(2,27), PSL(2,32), PSL(2,37), PSL(2,43), PSL(2,47), Sz(8).
import sys, os
import itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from grplib import analyse, mul, inv, psl2p
class GF:
    def __init__(s, p, k, poly):            # poly: low-to-high coefficients of the monic modulus, length k+1
        s.p, s.k, s.q = p, k, p**k
        def dec(a):
            r = []
            for _ in range(k): r.append(a % p); a //= p
            return r
        def enc(c):
            a = 0
            for x in reversed(c): a = a*p + x
            return a
        s.add = [[enc([(x+y) % p for x, y in zip(dec(a), dec(b))]) for b in range(s.q)] for a in range(s.q)]
        s.neg = [enc([(-x) % p for x in dec(a)]) for a in range(s.q)]
        def m(a, b):
            A, B = dec(a), dec(b); c = [0]*(2*k-1)
            for i, x in enumerate(A):
                for j, y in enumerate(B): c[i+j] = (c[i+j] + x*y) % p
            for d in range(2*k-2, k-1, -1):
                t = c[d]; c[d] = 0
                for j in range(k): c[d-k+j] = (c[d-k+j] - t*poly[j]) % p
            return enc(c[:k])
        s.mul = [[m(a, b) for b in range(s.q)] for a in range(s.q)]
        s.inv = [0]*s.q
        for a in range(1, s.q):
            for b in range(1, s.q):
                if s.mul[a][b] == 1: s.inv[a] = b; break
        assert all(s.inv[a] for a in range(1, s.q)), "modulus not irreducible"
        s.gen = [p**i for i in range(k)]      # additive basis
    def pw(s, a, e):
        r = 1
        for _ in range(e): r = s.mul[r][a]
        return r
def psl2q(F):
    q = F.q
    gens = [tuple([F.add[x][b] for x in range(q)] + [q]) for b in F.gen]
    sgm = [0]*(q+1); sgm[0] = q; sgm[q] = 0
    for x in range(1, q): sgm[x] = F.neg[F.inv[x]]
    return gens + [tuple(sgm)]
def proj_points(F, d):
    pts = []
    for v in itertools.product(range(F.q), repeat=d):
        lead = next((x for x in v if x), 0)
        if lead == 1: pts.append(v)
    return pts
def normalise(F, v):
    lead = next(x for x in v if x); c = F.inv[lead]
    return tuple(F.mul[c][x] for x in v)
def matvec(F, M, v):
    out = []
    for row in M:
        a = 0
        for mij, x in zip(row, v): a = F.add[a][F.mul[mij][x]]
        out.append(a)
    return tuple(out)
def mat_perm(F, M, pts, idx): return tuple(idx[normalise(F, matvec(F, M, v))] for v in pts)
def psl3(F):
    pts = proj_points(F, 3); idx = {v: i for i, v in enumerate(pts)}; gens = []
    for i in range(3):
        for j in range(3):
            if i == j: continue
            for a in F.gen:
                M = [[1 if r == c else 0 for c in range(3)] for r in range(3)]; M[i][j] = a
                gens.append(mat_perm(F, M, pts, idx))
    return gens
def psu3(F, q0):                             # F = GF(q0^2); form h(x,y) = x1*y3^q0 + x2*y2^q0 + x3*y1^q0
    bar = [F.pw(a, q0) for a in range(F.q)]
    def h(x, y):
        a = 0
        for xi, yi in ((x[0], y[2]), (x[1], y[1]), (x[2], y[0])): a = F.add[a][F.mul[xi][bar[yi]]]
        return a
    pts = proj_points(F, 3); idx = {v: i for i, v in enumerate(pts)}
    iso = [v for v in pts if h(v, v) == 0]
    a0 = next(a for a in range(1, F.q) if F.add[a][bar[a]] == 0)   # trace zero
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]; gens = []
    for v in iso:
        cols = []
        for e in basis:
            c = F.mul[a0][h(e, v)]
            cols.append(tuple(F.add[ei][F.mul[c][vi]] for ei, vi in zip(e, v)))
        M = [[cols[c][r] for c in range(3)] for r in range(3)]
        gens.append(mat_perm(F, M, pts, idx))
    return gens, len(iso)
def closure_cap(gens, cap):
    e = tuple(range(len(gens[0]))); seen = {e}; fr = [e]
    while fr:
        nx = []
        for g in fr:
            for s in gens:
                h = mul(s, g)
                if h not in seen:
                    seen.add(h); nx.append(h)
                    if len(seen) > cap: return None
        fr = nx
    return seen
def suzuki8(variant):
    F = GF(2, 3, [1, 1, 0, 1]); th = lambda a: F.pw(a, 4); A, Mu = F.add, F.mul
    def S(a, b):
        t = A[A[F.mul[F.pw(a, 2)][th(a)]][Mu[a][b]]][th(b)]      # a^(2+theta) + a b + b^theta
        u = A[Mu[a][th(a)]][b]                                      # a^(1+theta) + b
        if variant == 0: return [[1, 0, 0, 0], [a, 1, 0, 0], [u, th(a), 1, 0], [t, b, a, 1]]
        return [[1, 0, 0, 0], [a, 1, 0, 0], [b, th(a), 1, 0], [t, u, a, 1]]
    T = [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]
    pts = proj_points(F, 4); idx = {v: i for i, v in enumerate(pts)}
    full = [mat_perm(F, S(a, b), pts, idx) for a, b in ((1, 0), (2, 0), (4, 0), (0, 1), (0, 2), (0, 4))] + [mat_perm(F, T, pts, idx)]
    orb = {idx[(1, 0, 0, 0)]}; fr = list(orb)
    while fr:
        nx = []
        for x in fr:
            for g in full:
                if g[x] not in orb: orb.add(g[x]); nx.append(g[x])
        fr = nx
    orb = sorted(orb)
    if len(orb) > 200: return None, len(orb)
    pos = {x: i for i, x in enumerate(orb)}
    return [tuple(pos[g[x]] for x in orb) for g in full], len(orb)
jobs = sys.argv[1:] if __name__ == "__main__" else ["none"]
def want(n): return not jobs or n in jobs
if want("PSL(2,25)"): analyse("PSL(2,25)", psl2q(GF(5, 2, [3, 0, 1])))          # x^2 - 2
if want("PSL(2,27)"): analyse("PSL(2,27) [minimal simple]", psl2q(GF(3, 3, [1, 2, 0, 1])))
if want("PSL(3,4)"):  analyse("PSL(3,4)", psl3(GF(2, 2, [1, 1, 1])))
if want("PSU(3,3)"):
    g, niso = psu3(GF(3, 2, [1, 0, 1]), 3); print("PSU(3,3): isotropic points =", niso); analyse("PSU(3,3)", g)
if want("PSL(2,32)"): analyse("PSL(2,32) [minimal simple]", psl2q(GF(2, 5, [1, 0, 1, 0, 0, 1])))
for p in (37, 43, 47):
    if want(f"PSL(2,{p})"): analyse(f"PSL(2,{p}) [minimal simple]", psl2p(p))
if want("Sz(8)"):
    for variant in (0, 1):
        g, orb = suzuki8(variant)
        if g is None: print(f"Sz(8) variant {variant}: orbit of size {orb}, not the 65-point ovoid; skipped"); continue
        G = closure_cap(g, 60000)
        print(f"Sz(8) variant {variant}: orbit size {orb}, group order {'>60000' if G is None else len(G)}")
        if G is not None and len(G) == 29120: analyse("Sz(8) [minimal simple]", g); break
