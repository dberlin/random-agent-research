"""Finite checks for the paper (standard library only).

Exact rational arithmetic is used for the Walsh computations and the dual functional;
floating point with a tolerance of 1e-9 is used where square roots enter (protocol vectors).

Checks:
  * Theorem 1 on random weighted protocol trees with input-dependent orthogonal splits:
    conservation, the energy identity, and the explicit factorization of the induction
    (product identity and both row bounds).
  * Theorem 2: the two-round protocol built and verified for equality on n = 1..4 bits (Walsh
    factorization, g = 3 - 4/2^n), for equality on [D] (factorization of J - 2I with g <= 3, with
    h = 10 and h = 11 messages) and for the inner-product (Hadamard) sign matrices on n = 1, 2, 3.
  * Theorem 3: the joint completion on random total relations with four labels: the inequality
    d^T H d <= P^2 d^T C d, the Gram matrix diag(p) of Bob's family, its sum, and the leaf entries
    B_i/h.
  * Theorem 4: the dual functional on a small code satisfying the stack condition (t = 1):
    uniqueness of descriptions of weight <= 2, the four-translate sums, inequality (7.2) on random
    tables; the union-bound arithmetic of the code existence for 256 <= d <= 4096; the ordinary
    KW protocol and the monotone separation on a small total code.
  * Section 5: the Walsh norm 3 - 4/2^n and the sparsity 2^n of the equality sign table.
None of this is part of a proof.
"""

import itertools
import math
import random
import time
from fractions import Fraction as Q

TOL = 1e-9


# ---------------------------------------------------------------- vectors

def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def add(u, v):
    return [a + b for a, b in zip(u, v)]


def sub(u, v):
    return [a - b for a, b in zip(u, v)]


def scale(c, u):
    return [c * a for a in u]


def close(a, b, tol=TOL):
    return abs(a - b) <= tol


def vclose(u, v, tol=TOL):
    return all(abs(a - b) <= tol for a, b in zip(u, v))


def gauss_vec(rng, n):
    return [rng.gauss(0, 1) for _ in range(n)]


# ---------------------------------------------------------------- Theorem 1

class Node:
    def __init__(self, a, b, kind, children=(), c=None):
        self.a, self.b, self.kind, self.children, self.c = a, b, kind, list(children), c


def split(rng, vec):
    """An orthogonal split vec = v0 + v1 (input dependent: called once per input)."""
    r = rng.random()
    if r < 0.2:
        return vec[:], [0.0] * len(vec)
    if r < 0.3:
        return [0.0] * len(vec), vec[:]
    w = gauss_vec(rng, len(vec))
    ww = dot(w, w)
    v0 = scale(dot(vec, w) / ww, w)
    return v0, sub(vec, v0)


def random_tree(rng, a, b, X, Y, depth):
    if depth == 0 or (depth < 4 and rng.random() < 0.25):
        return Node(a, b, "leaf", c=rng.choice([0.0, rng.uniform(-2, 2), 1.0, -1.0]))
    if rng.random() < 0.5:
        a0, a1 = {}, {}
        for x in X:
            a0[x], a1[x] = split(rng, a[x])
        kids = [random_tree(rng, a0, b, X, Y, depth - 1), random_tree(rng, a1, b, X, Y, depth - 1)]
        return Node(a, b, "alice", kids)
    b0, b1 = {}, {}
    for y in Y:
        b0[y], b1[y] = split(rng, b[y])
    kids = [random_tree(rng, a, b0, X, Y, depth - 1), random_tree(rng, a, b1, X, Y, depth - 1)]
    return Node(a, b, "bob", kids)


def leaves_of(t):
    if t.kind == "leaf":
        return [t]
    return [l for k in t.children for l in leaves_of(k)]


def factor(t, X, Y):
    """The factorization of the induction: returns (U, V, s) with sum_l c_l M_l = U V^T,
    |U(x)|^2 <= |a(x)|^2 and |V(y)|^2 <= s |b(y)|^2."""
    if t.kind == "leaf":
        return {x: t.a[x][:] for x in X}, {y: scale(t.c, t.b[y]) for y in Y}, t.c ** 2
    parts = [factor(k, X, Y) for k in t.children]
    s = sum(p[2] for p in parts)
    U = {x: [] for x in X}
    V = {y: [] for y in Y}
    for (Uk, Vk, sk) in parts:
        if t.kind == "alice":
            lu, lv = 1.0, 1.0
        else:
            if sk == 0:
                continue                       # zero matrix: omitted
            lu, lv = math.sqrt(sk / s), math.sqrt(s / sk)
        for x in X:
            U[x] += scale(lu, Uk[x])
        for y in Y:
            V[y] += scale(lv, Vk[y])
    for x in X:
        U[x] = U[x] or [0.0]
    for y in Y:
        V[y] = V[y] or [0.0]
    return U, V, s


def check_theorem1(rng):
    trees = 0
    for _ in range(300):
        X, Y, D = range(rng.randint(1, 4)), range(rng.randint(1, 4)), rng.randint(1, 5)
        e = [1.0] + [0.0] * (D - 1)
        t = random_tree(rng, {x: e[:] for x in X}, {y: e[:] for y in Y}, X, Y, 6)
        L = leaves_of(t)
        # conservation: the leaf matrices sum to the all-ones matrix
        for x in X:
            for y in Y:
                assert close(sum(dot(l.a[x], l.b[y]) for l in L), 1.0)
        # energy identity under random laws
        mu = [rng.random() for _ in X]
        nu = [rng.random() for _ in Y]
        en = sum(sum(mu[x] * dot(l.a[x], l.a[x]) for x in X) *
                 sum(nu[y] * dot(l.b[y], l.b[y]) for y in Y) for l in L)
        assert close(en, sum(mu) * sum(nu))
        # the factorization of the weighted leaf sum
        U, V, s = factor(t, X, Y)
        assert close(s, sum(l.c ** 2 for l in L))
        for x in X:
            assert dot(U[x], U[x]) <= 1 + TOL
            for y in Y:
                T = sum(l.c * dot(l.a[x], l.b[y]) for l in L)
                assert close(dot(U[x], V[y]), T)
        for y in Y:
            assert dot(V[y], V[y]) <= s + TOL
        trees += 1
    return f"Theorem 1: {trees} random trees (depth <= 6): conservation, energy, factorization ok"


# ---------------------------------------------------------------- Walsh helpers

def chi(u, x):
    return -1 if bin(u & x).count("1") % 2 else 1


def walsh(table):
    """Normalized Walsh coefficients (exact; fast Walsh-Hadamard transform)."""
    a = [Q(v) for v in table]
    N = len(a)
    h = 1
    while h < N:
        for i in range(0, N, 2 * h):
            for j in range(i, i + h):
                a[j], a[j + h] = a[j] + a[j + h], a[j] - a[j + h]
        h *= 2
    return [c / N for c in a]


# ---------------------------------------------------------------- Theorem 2

def simplex(h):
    c = math.sqrt(h / (h - 1))
    return [[c * ((1.0 if i == j else 0.0) - 1.0 / h) for i in range(h)] for j in range(h)]


def two_round(S, U, V, g2, h=None):
    """Build and verify the two-round protocol for the sign matrix S from a factorization
    S = U V^T; g2 = (max|U|^2)(max|V|^2). Returns (h, number of leaves, depth)."""
    X, Y = range(len(U)), range(len(V))
    al = max(dot(u, u) for u in U)
    be = max(dot(v, v) for v in V)
    g = math.sqrt(float(g2))
    if h is None:
        h = 1 + math.ceil(g2)
    assert h - 1 >= g2
    k = len(U[0]) + 2
    u = [scale(1 / math.sqrt(al), U[x]) for x in X]
    v = [scale(1 / math.sqrt(be), V[y]) for y in Y]
    u = [ux + [math.sqrt(max(0.0, 1 - dot(ux, ux))), 0.0] for ux in u]
    v = [vy + [0.0, math.sqrt(max(0.0, 1 - dot(vy, vy)))] for vy in v]
    for x in X:
        assert close(dot(u[x], u[x]), 1.0)
        for y in Y:
            assert close(dot(u[x], v[y]), S[x][y] / g)
    rho = simplex(h)
    lam = g / math.sqrt(h - 1)
    assert lam <= 1 + TOL

    def tensor(r, w):
        return [ri * wk for ri in r for wk in w]

    e = [1.0, 0.0] + [0.0] * (h * k)
    ep = [0.0, 1.0] + [0.0] * (h * k)

    def alice(j, x):
        return scale(1 / h, add(e, [0.0, 0.0] + scale(math.sqrt(h - 1), tensor(rho[j], u[x]))))

    def bob(j, c, y):
        br = add([0.0, 0.0] + scale(lam, tensor(rho[j], v[y])),
                 scale(math.sqrt(max(0.0, 1 - lam * lam)), ep))
        return scale(0.5, add(e, scale((-1) ** c, br)))

    for x in X:
        A = [alice(j, x) for j in range(h)]
        tot = [0.0] * len(e)
        for a in A:
            tot = add(tot, a)
        assert vclose(tot, e)
        for j in range(h):
            for l in range(j + 1, h):
                assert close(dot(A[j], A[l]), 0.0)
    for y in Y:
        for j in range(h):
            b0, b1 = bob(j, 0, y), bob(j, 1, y)
            assert vclose(add(b0, b1), e)
            assert close(dot(b0, b1), 0.0)
            for x in X:
                f = 0 if S[x][y] == 1 else 1
                for c in (0, 1):
                    assert close(dot(alice(j, x), bob(j, c, y)), (1.0 if f == c else 0.0) / h)
    leaves = 2 * h
    depth = 1 + math.ceil(math.log2(h))
    assert g2 <= leaves
    return h, leaves, depth


def check_theorem2():
    out = []
    for n in (1, 2, 3, 4):                        # equality on n bits: S(x,y) = F(x+y)
        N = 2 ** n
        F = [-1 if z == 0 else 1 for z in range(N)]
        Fh = walsh(F)
        A = sum(abs(c) for c in Fh)
        assert A == 3 - Q(4, N)
        U = [[math.sqrt(abs(Fh[w])) * chi(w, x) for w in range(N)] for x in range(N)]
        V = [[(1 if Fh[w] > 0 else -1) * math.sqrt(abs(Fh[w])) * chi(w, y) for w in range(N)]
             for y in range(N)]
        S = [[F[x ^ y] for y in range(N)] for x in range(N)]
        h, L, D = two_round(S, U, V, A * A)
        out.append(f"EQ_{n}: g^2={float(A * A):.4f} h={h} leaves={L} depth={D}")
    for Dsz in (3, 5):                             # equality on [D]: J - 2I = [1, sqrt2 e_x][1, -sqrt2 e_y]
        S = [[-1 if x == y else 1 for y in range(Dsz)] for x in range(Dsz)]
        U = [[1.0] + [math.sqrt(2) if i == x else 0.0 for i in range(Dsz)] for x in range(Dsz)]
        V = [[1.0] + [-math.sqrt(2) if i == y else 0.0 for i in range(Dsz)] for y in range(Dsz)]
        for h in (10, 11):
            two_round(S, U, V, 9, h)
        out.append(f"EQ[{Dsz}] with h=10,11 ok")
    for n in (1, 2, 3):                            # inner product: S = Hadamard, g^2 = 2^n
        N = 2 ** n
        S = [[chi(x, y) for y in range(N)] for x in range(N)]
        U = [[float(S[x][y]) for y in range(N)] for x in range(N)]
        V = [[1.0 if i == y else 0.0 for i in range(N)] for y in range(N)]
        h, L, D = two_round(S, U, V, N)
        out.append(f"IP_{n}: h={h} leaves={L} depth={D}")
    return "Theorem 2: " + "; ".join(out)


# ---------------------------------------------------------------- Theorem 3

def cholesky_psd(M, tol=1e-10):
    """Rows z_i with <z_i, z_k> = M[i][k] for a positive semidefinite M."""
    n = len(M)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = M[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                assert s >= -1e-8, "not PSD"
                L[i][i] = math.sqrt(max(s, 0.0))
            else:
                L[i][j] = s / L[j][j] if L[j][j] > tol else 0.0
    return L


def check_theorem3(rng):
    cases = 0
    for _ in range(40):
        nx, ny, q = rng.randint(2, 4), rng.randint(2, 4), 4
        legal = {(x, y): set(i for i in range(q) if rng.random() < 0.5) or {rng.randrange(q)}
                 for x in range(nx) for y in range(ny)}
        choice = {xy: rng.choice(sorted(s)) for xy, s in legal.items()}
        B = [[[1.0 if choice[(x, y)] == i else 0.0 for y in range(ny)] for x in range(nx)]
             for i in range(q)]
        # factor B_i = (rows) (identity): cost gamma_i = max row norm
        gam = [max(math.sqrt(dot(row, row)) for row in B[i]) for i in range(q)]
        P = sum(gam)
        p = [gi / P for gi in gam]
        h = 2 + math.floor(P * P)                 # h - 1 >= P^2
        blk = ny
        dimW = q * blk + 1
        u, vv = [], []
        for x in range(nx):
            ux = [0.0] * dimW
            for i in range(q):
                if p[i] > 0:
                    c = math.sqrt(p[i]) / gam[i]
                    for yy in range(ny):
                        ux[i * blk + yy] = c * B[i][x][yy]
            ux[-1] = math.sqrt(max(0.0, 1 - dot(ux, ux)))
            u.append(ux)
        for y in range(ny):
            vy = []
            for i in range(q):
                w = [0.0] * dimW
                if p[i] > 0:
                    w[i * blk + y] = gam[i] / math.sqrt(p[i])
                    assert dot(w, w) <= P * P * p[i] + TOL
                vy.append(w)
            vv.append(vy)
        for x in range(nx):
            assert close(dot(u[x], u[x]), 1.0)
            for y in range(ny):
                for i in range(q):
                    assert close(dot(u[x], vv[y][i]), B[i][x][y])
        rho = simplex(h)
        C = [[(p[i] if i == k else 0.0) - p[i] * p[k] for k in range(q)] for i in range(q)]
        for y in range(ny):
            Vsum = [0.0] * dimW
            for i in range(q):
                Vsum = add(Vsum, vv[y][i])
            vp = [sub(vv[y][i], scale(p[i], Vsum)) for i in range(q)]
            H = [[dot(vp[i], vp[k]) for k in range(q)] for i in range(q)]
            for _r in range(20):
                d = gauss_vec(rng, q)
                dHd = sum(d[i] * d[k] * H[i][k] for i in range(q) for k in range(q))
                dCd = sum(d[i] * d[k] * C[i][k] for i in range(q) for k in range(q))
                assert dHd <= P * P * dCd + 1e-9
            M = [[C[i][k] - H[i][k] / (h - 1) for k in range(q)] for i in range(q)]
            z = cholesky_psd(M)
            for i in range(q):
                for k in range(q):
                    assert close(dot(z[i], z[k]), M[i][k], 1e-7)

            def bobv(j, i):
                return [p[i]] + [rho[j][a] * w / math.sqrt(h - 1) for a in range(h) for w in vp[i]] \
                    + z[i]

            for j in range(h):
                fam = [bobv(j, i) for i in range(q)]
                for i in range(q):
                    for k in range(q):
                        assert close(dot(fam[i], fam[k]), p[i] if i == k else 0.0, 1e-7)
                tot = [0.0] * len(fam[0])
                for f in fam:
                    tot = add(tot, f)
                assert vclose(tot, [1.0] + [0.0] * (len(tot) - 1), 1e-7)
                for x in range(nx):
                    a = [1.0 / h] + [math.sqrt(h - 1) / h * rho[j][aa] * w
                                     for aa in range(h) for w in u[x]] + [0.0] * q
                    for i in range(q):
                        val = dot(a, fam[i])
                        assert close(val, B[i][x][y] / h, 1e-7)
                        if i not in legal[(x, y)]:
                            assert close(val, 0.0, 1e-7)
        cases += 1
    return f"Theorem 3: {cases} random total relations (q = 4): completion verified"


# ---------------------------------------------------------------- Theorem 4

def gf2_rank(rows):
    rows = [r for r in rows]
    rank = 0
    for bit in range(64):
        piv = next((i for i in range(rank, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i] >> bit & 1:
                rows[i] ^= rows[rank]
        rank += 1
    return rank


def check_dual_functional(rng):
    d, t, m = 8, 1, 5
    N = 2 ** d
    K = 2 * t + 2
    while True:
        A = [(rng.randrange(1, N), rng.randrange(1, N)) for _ in range(m)]
        if all(gf2_rank([r for i in S for r in A[i]]) == 2 * len(S)
               for k in range(1, K + 1) for S in itertools.combinations(range(m), k)):
            break

    def col(i, c):                 # A_i^T c for c in F_2^2 encoded 0..3
        return (A[i][0] if c & 1 else 0) ^ (A[i][1] if c & 2 else 0)

    # descriptions of weight <= t+1 and their uniqueness
    descs = {}
    for w in range(t + 2):
        for S in itertools.combinations(range(m), w):
            for cs in itertools.product((1, 2, 3), repeat=w):
                val = 0
                for i, c in zip(S, cs):
                    val ^= col(i, c)
                assert val not in descs, "non-unique description"
                descs[val] = w
    phi = [Q(-1, 3) ** descs[a] if a in descs and descs[a] <= t else Q(0) for a in range(N)]
    assert phi[0] == 1
    # four-translate sums
    for a in range(N):
        for i in range(m):
            s4 = sum(phi[a ^ col(i, c)] for c in range(4))
            assert s4 in (0, Q(-1, 3) ** t)
    # inequality (7.2) on random tables

    def ker(i, z):
        return bin(A[i][0] & z).count("1") % 2 == 0 and bin(A[i][1] & z).count("1") % 2 == 0

    worst = Q(0)
    for _ in range(12):
        T = [Q(rng.randint(-5, 5)) for _ in range(N)]
        That = walsh(T)
        AT = sum(abs(c) for c in That)
        for i in range(m):
            TE = [T[z] if ker(i, z) else 0 for z in range(N)]
            Fv = sum(c * f for c, f in zip(walsh(TE), phi))
            bound = Q(1, 4) * Q(1, 3) ** t * AT
            assert abs(Fv) <= bound
            if bound:
                worst = max(worst, abs(Fv) / bound)
    # equality in (7.2) for a character with a weight-t description avoiding block i
    a = col(1, 3)
    T = [chi(a, z) for z in range(N)]
    TE = [T[z] if ker(0, z) else 0 for z in range(N)]
    assert abs(sum(c * f for c, f in zip(walsh(TE), phi))) == Q(1, 4) * Q(1, 3) ** t
    return (f"Theorem 4 functional: d={d}, m={m}, t={t}: uniqueness through weight {t + 1}, "
            f"translate sums, (7.2) ok (random max ratio {float(worst):.3f}; equality attained)")


def log2_binom(n, k):
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)


def check_union_bound():
    worst = -1e9
    for d in range(256, 4097, 8):
        m = 2 ** math.ceil(math.log2(64 * d))
        assert 64 * d <= m < 128 * d
        t = d // 256
        K = 2 * t + 2
        terms = [log2_binom(m, j) + j * math.log2(3) - d for j in range(1, K + 1)]
        mx = max(terms)
        l1 = mx + math.log2(sum(2 ** (x - mx) for x in terms))
        assert l1 <= -95 * d / 128 + 1e-9
        l2 = d - 2 * m
        l3 = d + m * math.log2(0.75)
        top = max(l1, l2, l3)
        assert top < -math.log2(3)              # three terms, each below 1/3
        worst = max(worst, top)
    return (f"code existence: union bound < 1 for 256 <= d <= 4096 "
            f"(largest log2 term {worst:.1f})")


def check_kw(rng):
    d, m = 4, 24
    N = 2 ** d
    while True:
        A = [(rng.randrange(N), rng.randrange(N)) for _ in range(m)]

        def sym(i, x):
            return (bin(A[i][0] & x).count("1") % 2) | ((bin(A[i][1] & x).count("1") % 2) << 1)

        if all(any(sym(i, x) == sym(i, y) for i in range(m)) for x in range(N) for y in range(N)):
            break

    def onehot(x):
        return [1 if sym(i, x) == s else 0 for i in range(m) for s in range(4)]

    for x in range(N):
        for y in range(N):
            px, qy = onehot(x), [1 - b for b in onehot(y)]
            assert any(a == 1 and b == 0 for a, b in zip(px, qy))      # monotone separation
            s = min(set(range(4)) - {sym(0, x), sym(0, y)})            # the ordinary protocol
            k = 0 * 4 + s
            assert px[k] == 0 and qy[k] == 1
    bits = 2 + math.ceil(math.log2(4 * m))
    return f"KW: monotone separation and the ordinary protocol ({bits} bits) on a total code, m={m}"


# ---------------------------------------------------------------- Section 5

def check_equality_norm():
    for n in range(1, 9):
        N = 2 ** n
        F = [-1 if z == 0 else 1 for z in range(N)]
        Fh = walsh(F)
        assert sum(abs(c) for c in Fh) == 3 - Q(4, N)
        if n >= 2:
            assert sum(1 for c in Fh if c != 0) == N
    return "equality: A(F) = 3 - 4/2^n for n = 1..8, full sparsity for n >= 2"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    rng = random.Random(20261222)
    start = time.time()
    for fn in (lambda: check_theorem1(rng), check_theorem2, lambda: check_theorem3(rng),
               lambda: check_dual_functional(rng), check_union_bound, lambda: check_kw(rng),
               check_equality_norm):
        t0 = time.time()
        msg = fn()
        print(f"{msg}  [{time.time() - t0:.1f}s]")
    print(f"all checks passed in {time.time() - start:.1f}s")
