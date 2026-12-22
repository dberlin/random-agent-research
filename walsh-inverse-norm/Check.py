"""Finite checks for the paper (standard library only; exact rational arithmetic where possible).

Checks, on small exhaustive or seeded random instances:
  * Autocorrelation identities: hat g_X = hat(1_X)^2 / alpha >= 0, A(g_X) = g_X(0) = 1, mean alpha.
  * Above one half: A(1/g) <= 1/(2 hat g(0) - A(g)) <= 1/(2 delta - 1), and the Parseval bound.
  * The entropy chain at delta = 1/2 on random admissible g on up to five bits.
  * Exact reciprocal norms on all masks on three bits with g_X >= 1/2.
  * The dual bound on random admissible tables (several floors and lambdas): the identity
    delta v + (1 - delta) S v = e_0, positivity of S, the charge budget b <= q - a, the Hoelder
    step, the two-point maximum, the pairing and the final bound.
  * The parameter arithmetic of the dual bound (lambda = 1/n, and the window choice).
  * The level-tracking chain on random admissible tables near one half.
  * The geometric profile sums against Phi(c) for large n (pure arithmetic), and the effect of
    the density shift of the lower construction (multiprecision).
  * The shell recurrence: ratio bounds and the tapered one-step bound.
  * The algebra of the restricted sharpness inequality above one half.
  * The product-weight inequality on small instances (b = 2 and the ball b = 4).
  * The ball building block of Theorem B.
  * The rank inequality A(f g_X) <= sqrt(r) and A(f) <= sqrt(r) A(1/g_X) on random cases.
None of this is part of a proof.
"""

import itertools
import math
import random
import time
from fractions import Fraction as Q


# ---------------------------------------------------------------- Walsh primitives

def fwht(table):
    """Unnormalized Walsh transform (exact for int / Fraction entries)."""
    a = list(table)
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, 2 * h):
            for j in range(i, i + h):
                x, y = a[j], a[j + h]
                a[j], a[j + h] = x + y, x - y
        h *= 2
    return a


def coeffs(table):
    """Normalized coefficients hat g(a) = E_x g(x) chi_a(x)."""
    n = len(table)
    return [Q(c) / n for c in fwht(table)]


def A(table):
    return sum(abs(c) for c in coeffs(table))


def par(x):
    return bin(x).count("1") & 1


def rank(rows):
    m = [[Q(v) for v in r] for r in rows]
    if not m:
        return 0
    rk, ncol = 0, len(m[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c] / m[rk][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk


def gf2_rank(vecs):
    basis = []
    for v in vecs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def autocorr(X, N):
    """g_X(z) = |X cap (X+z)| / |X| as exact Fractions (via the transform of 1_X)."""
    W = fwht([1 if x in X else 0 for x in range(N)])
    corr = fwht([w * w for w in W])          # N * |X cap (X+z)|
    return [Q(c, N * len(X)) for c in corr]


def is_psd_exact(M):
    """Exact test of positive semidefiniteness by symmetric pivoted elimination."""
    m = [row[:] for row in M]
    idx = list(range(len(m)))
    while idx:
        k = max(idx, key=lambda i: m[i][i])
        p = m[k][k]
        if p < 0:
            return False
        if p == 0:
            return all(m[i][j] == 0 for i in idx for j in idx)
        idx.remove(k)
        for i in idx:
            f = m[i][k] / p
            for j in idx:
                m[i][j] -= f * m[k][j]
    return True


def H(p):
    return -sum(x * math.log2(x) for x in p if x > 0)


# ---------------------------------------------------------------- checks

def check_autocorr(rng):
    cases = 0
    for n in (3, 4, 5):
        N = 2 ** n
        for _ in range(40):
            X = {x for x in range(N) if rng.random() < rng.uniform(0.1, 0.9)} or {0}
            g = autocorr(X, N)
            alpha = Q(len(X), N)
            hg = coeffs(g)
            h1 = coeffs([1 if x in X else 0 for x in range(N)])
            assert all(hg[a] == h1[a] ** 2 / alpha for a in range(N))
            assert all(c >= 0 for c in hg)
            assert sum(hg) == g[0] == 1 and hg[0] == alpha
            cases += 1
    return f"autocorrelation identities: {cases} masks"


def check_neumann(rng):
    cases = 0
    for n in (3, 4, 5):
        N = 2 ** n
        for _ in range(25):
            delta = Q(rng.randint(11, 19), 20)
            Y = {x for x in range(N) if rng.random() < 0.5} or {0}
            gy = autocorr(Y, N)
            g = [delta + (1 - delta) * v for v in gy]       # g >= delta, A(g) <= 1
            a, Ag = coeffs(g)[0], A(g)
            assert min(g) >= delta and Ag <= 1 and 2 * a > Ag
            inv = A([1 / v for v in g])
            assert inv <= 1 / (2 * a - Ag) <= 1 / (2 * delta - 1)
            assert inv ** 2 <= N / delta ** 2                # Parseval bound
            cases += 1
    return f"bound above one half and Parseval bound: {cases} cases"


def random_admissible(n, rng):
    """A random real g >= 1/2 with A(g) <= 1, of the form (1 + k)/2 with k >= 0, A(k) <= 1."""
    N = 2 ** n
    kind = rng.randrange(4)
    if kind == 0:
        Y = {x for x in range(N) if rng.random() < rng.uniform(0.05, 0.9)} or {0}
        k = autocorr(Y, N)
    elif kind == 1:
        f = [Q(rng.randint(0, 6)) for _ in range(N)]
        if not any(f):
            f[0] = Q(1)
        k = [v / A(f) for v in f]
    elif kind == 2:
        ks = [autocorr({x for x in range(N) if rng.random() < 0.4} or {0}, N) for _ in range(3)]
        w = [Q(rng.randint(1, 5)) for _ in ks]
        k = [sum(wi * ki[x] for wi, ki in zip(w, ks)) / sum(w) for x in range(N)]
    else:   # indicator of a subgroup of codimension one or two: k = 1_H, A(1_H) = 1
        a1, a2 = rng.randrange(1, N), rng.randrange(N)
        k = [Q(1 if par(a1 & x) == 0 and par(a2 & x) == 0 else 0) for x in range(N)]
    g = [(1 + v) / 2 for v in k]
    assert min(g) >= Q(1, 2) and A(g) <= 1
    return g


def check_endpoint(rng):
    cases, worst = 0, 0.0
    for n in (2, 3, 4, 5):
        N = 2 ** n
        for _ in range(30 if n < 5 else 12):
            g = random_admissible(n, rng)
            v = coeffs([1 / x for x in g])
            c2 = coeffs([2 * x - 1 for x in g])
            S = [[c2[i ^ j] for j in range(N)] for i in range(N)]
            # (I + S) v = 2 e_0, exactly
            for i in range(N):
                assert v[i] + sum(S[i][j] * v[j] for j in range(N)) == (2 if i == 0 else 0)
            assert is_psd_exact(S)
            q = 2 * A(g) - 1
            assert all(sum(abs(S[i][j]) for i in range(N)) == q for j in range(N))
            B = [[abs(S[i][j]) + ((1 - q) if i == j else 0) for j in range(N)] for i in range(N)]
            L = sum(abs(x) for x in v)
            P = [abs(x) / L for x in v]
            s = [1 if x >= 0 else -1 for x in v]
            C = [[B[i][j] + s[i] * s[j] * S[i][j] for j in range(N)] for i in range(N)]
            assert all(C[i][j] >= 0 for i in range(N) for j in range(N))
            Qv = [sum(B[i][j] * P[j] for j in range(N)) for i in range(N)]
            eta = sum(max(P[i] - Qv[i], 0) for i in range(N))
            assert eta <= 2 / L                                         # exact
            assert sum(C[i][j] * P[j] for i in range(N) for j in range(N)) == 2 / L
            # floating-point part
            u = [math.sqrt(p) for p in P]
            Lf = float(L)
            uBu = sum(float(B[i][j]) * u[i] * u[j] for i in range(N) for j in range(N))
            uCu = sum(float(C[i][j]) * u[i] * u[j] for i in range(N) for j in range(N))
            assert uBu <= uCu + 1e-12 and uCu <= 2 / Lf + 1e-12
            b = [float(B[t][0]) for t in range(N)]
            Qf = [float(x) for x in Qv]
            Pf = [float(x) for x in P]
            aff = sum(b[t] * sum(math.sqrt(Pf[i ^ t] * Qf[i]) for i in range(N))
                      for t in range(N) if b[t] > 0)
            assert aff <= 2 / Lf + 2 / math.sqrt(Lf) + 1e-12
            div = 0.0
            for t in range(N):
                if b[t] > 0:
                    R = [Pf[i ^ t] for i in range(N)]
                    assert all(Qf[i] >= b[t] * R[i] - 1e-15 for i in range(N))
                    dR = sum(R[i] * math.log2(R[i] / Qf[i]) for i in range(N) if R[i] > 0)
                    affR = sum(math.sqrt(R[i] * Qf[i]) for i in range(N))
                    assert dR >= -2 * math.log2(affR) - 1e-9
                    div += b[t] * dR
            dH = H(Qf) - H(Pf)
            assert abs(div - dH) < 1e-9
            assert math.log2(Lf) - 4 <= dH + 1e-9 and dH <= 1 + float(eta) * n + 1e-9
            assert Lf * (math.log2(Lf) - 5) <= 2 * n
            worst = max(worst, Lf)
            cases += 1
    return f"endpoint chain: {cases} admissible tables on 2..5 bits, largest L = {worst:.4f}"


def check_small_masks():
    """All masks on three bits with g_X >= 1/2: exact reciprocal norms."""
    N, best, cnt = 8, Q(0), 0
    for bits in range(1, 2 ** N):
        X = {x for x in range(N) if bits >> x & 1}
        g = autocorr(X, N)
        if min(g) >= Q(1, 2):
            inv = A([1 / v for v in g])
            assert inv <= 2 ** 1.5 * 2      # Parseval bound with delta = 1/2
            best = max(best, inv)
            cnt += 1
    return f"three-bit masks with g_X >= 1/2: {cnt}, max A(1/g_X) = {best}"


# ---- descriptions and dual functionals

def short_descriptions(At, t):
    """Map value -> (length, blocks) over descriptions of length <= t+1; assert uniqueness,
    which is the stack condition through 2t+2."""
    m, nb = len(At), len(At[0])
    table = {}
    for ell in range(t + 2):
        for tags in itertools.combinations(range(m), ell):
            for cs in itertools.product(range(1, nb), repeat=ell):
                val = 0
                for i, c in zip(tags, cs):
                    val ^= At[i][c]
                assert val not in table, "stack condition fails"
                table[val] = (ell, tuple(zip(tags, cs)))
    return table


def transposes(rows_per_tag, b):
    """At_i(v) = XOR of the rows selected by v, for each tag."""
    out = []
    for rows in rows_per_tag:
        out.append([
            (lambda v: _xor([rows[k] for k in range(b) if v >> k & 1]))(v) for v in range(2 ** b)])
    return out


def _xor(xs):
    r = 0
    for x in xs:
        r ^= x
    return r


def apply_map(rows, x):
    return sum(par(r & x) << k for k, r in enumerate(rows))


def stack_ok(rows_per_tag, t):
    for blocks in itertools.combinations(range(len(rows_per_tag)), min(2 * t + 2, len(rows_per_tag))):
        vecs = [r for i in blocks for r in rows_per_tag[i]]
        if gf2_rank(vecs) < len(vecs):
            return False
    return True


def dual_values(table, t, weight):
    return {val: weight(ell, blocks) for val, (ell, blocks) in table.items() if ell <= t}


def dual_apply(F, P):
    c = coeffs(P)
    return sum(c[xi] * w for xi, w in F.items())


def ball(b, radius):
    return [v for v in range(2 ** b) if bin(v).count("1") <= radius]


def check_subcritical_dual(rng):
    out = []
    for b, d, m in ((2, 8, 4), (4, 16, 4)):
        t = 1
        B = 2 ** b
        S0 = ball(b, b // 2 - 1)
        sums = {x ^ y for x in S0 for y in S0}
        bad = [v for v in range(B) if v not in sums]
        nu = {v: Q(1, len(bad)) for v in bad}
        psi = [sum(w * (-1) ** par(c & y) for y, w in nu.items()) for c in range(B)]
        rho = max(abs(x) for x in psi[1:])
        for _ in range(200):
            rows = [[rng.randrange(2 ** d) for _ in range(b)] for _ in range(m)]
            if stack_ok(rows, t):
                break
        else:
            raise AssertionError("no stack")
        At = transposes(rows, b)
        table = short_descriptions(At, t)

        def wprod(ell, blocks):
            r = Q(1)
            for _, c in blocks:
                r *= psi[c]
            return r
        F = dual_values(table, t, wprod)
        u = [Q(sum(1 for s in S0 if s ^ v in S0), B) for v in range(B)]
        hu = coeffs(u)
        a0 = Q(len(S0), B)
        assert sum(abs(c) for c in hu) == a0
        Hs = [Q(1 if v in sums else 0) for v in range(B)]
        # coset bound for every public frequency (only short-reachable cosets are nonzero)
        reach = set()
        for xi in F:
            for k in range(m):
                for v in range(B):
                    reach.add((k, xi ^ At[k][v]))
        for h in (u, Hs, [Q(rng.randint(-3, 3)) if v in sums else Q(0) for v in range(B)]):
            hh = coeffs(h)
            Ah = sum(abs(c) for c in hh)
            for k, a in reach:
                s = sum(hh[v] * F.get(a ^ At[k][v], 0) for v in range(B))
                assert abs(s) <= rho ** t * Ah
        if d <= 8:
            # inequality (1) for random P
            D = 2 ** d
            for _ in range(10):
                Pr = [Q(rng.randint(-4, 4)) for _ in range(D)]
                k = rng.randrange(m)
                prod = [Pr[x] * u[apply_map(rows[k], x)] for x in range(D)]
                assert abs(dual_apply(F, prod)) <= rho ** t * a0 * A(Pr)
        out.append(f"b={b}: rho={rho}, a0={a0}, {len(F)} short frequencies, {len(reach)} cosets")
    return "product-weight inequality: " + "; ".join(out)


def check_building_block():
    out = []
    for b in (4, 6, 8, 10):
        S0 = ball(b, b // 2 - 1)
        a0 = Q(len(S0), 2 ** b)
        assert a0 == Q(1, 2) * (1 - Q(math.comb(b, b // 2), 2 ** b))
        if b <= 8:
            sums = {x ^ y for x in S0 for y in S0}
            assert sums == set(ball(b, b - 2))
        comp = [v for v in range(2 ** b) if bin(v).count("1") >= b - 1]
        assert len(comp) == b + 1
        for c in range(2 ** b):
            psi = Q(sum((-1) ** par(c & y) for y in comp), b + 1)
            w = bin(c).count("1")
            assert psi == (-1) ** w * (1 - Q(2 * w, b + 1))
        rho = max(abs(Q(sum((-1) ** par(c & y) for y in comp), b + 1)) for c in range(1, 2 ** b))
        assert rho == Q(b - 1, b + 1)
        u = [Q(sum(1 for s in S0 if s ^ v in S0), 2 ** b) for v in range(2 ** b)]
        assert A(u) == a0 and u[0] == a0
        out.append(f"b={b}: a0={float(a0):.4f}, rho={rho}")
    return "ball building block: " + "; ".join(out)


def check_rank(rng):
    cases = 0
    for n in (3, 4):
        N = 2 ** n
        for _ in range(60):
            X = {x for x in range(N) if rng.random() < 0.7} or {0}
            g = autocorr(X, N)
            if min(g) == 0:
                continue
            f = [rng.choice((-1, 1)) for _ in range(N)]
            Xs = sorted(X)
            r = rank([[f[x ^ y] for y in Xs] for x in Xs])
            fg = [f[z] * g[z] for z in range(N)]
            # Walsh diagonal identity: (U M U^T)_{aa} = |X| (f g_X)^(a)
            cf = coeffs(fg)
            for a in range(N):
                diag = Q(sum((-1) ** par(a & (x ^ y)) * f[x ^ y] for x in Xs for y in Xs), N)
                assert diag == len(X) * cf[a]
            Afg = A(fg)
            assert Afg ** 2 <= r
            assert A(f) ** 2 <= r * A([1 / v for v in g]) ** 2
            cases += 1
    return f"rank inequality: {cases} random (mask, sign) pairs on 3 and 4 bits"


def floor_table(n, delta, rng):
    """A random real g >= delta with A(g) <= 1: g = delta + (1 - delta) k, k >= 0, A(k) <= 1."""
    k = [2 * x - 1 for x in random_admissible(n, rng)]
    g = [delta + (1 - delta) * x for x in k]
    assert min(g) >= delta and A(g) <= 1
    return g


def phi(lam):
    return (1 - 2 * lam) ** (1 - 2 * lam) * (2 * lam) ** (2 * lam)


def check_dual(rng):
    """Every step of the dual bound on random admissible tables, for several floors and lambdas."""
    cases, used = 0, 0
    for n in (2, 3, 4, 5):
        N = 2 ** n
        for _ in range(6 if n < 5 else 3):
            for delta in (Q(3, 10), Q(2, 5), Q(9, 20), Q(1, 2), Q(3, 5), Q(4, 5)):
                g = floor_table(n, delta, rng)
                v = coeffs([1 / x for x in g])
                h = [(x - delta) / (1 - delta) for x in g]
                ch = coeffs(h)
                S = [[ch[i ^ j] for j in range(N)] for i in range(N)]
                q = A(h)
                assert q == (A(g) - delta) / (1 - delta) <= 1
                for i in range(N):                                         # exact (2.1)
                    assert delta * v[i] + (1 - delta) * sum(S[i][j] * v[j] for j in range(N)) \
                        == (1 if i == 0 else 0)
                assert is_psd_exact(S)
                s = [1 if x >= 0 else -1 for x in v]
                T = [[float(s[i] * S[i][j] * s[j]) for j in range(N)] for i in range(N)]
                vf = [abs(float(x)) for x in v]
                L = sum(vf)
                for lam in (0.02, 0.1, 0.2, 0.25, 0.4):
                    p = 1 / (1 - lam)
                    norm_p = sum(x ** p for x in vf) ** (1 / p)
                    P = [x ** p / norm_p ** p for x in vf]
                    pairs = [(i, j) for i in range(N) for j in range(N)]
                    a = sum(-T[i][j] * P[j] for i, j in pairs if T[i][j] < 0)
                    b = sum(-T[i][j] * math.sqrt(P[i] * P[j]) for i, j in pairs if T[i][j] < 0)
                    pos_sqrt = sum(T[i][j] * math.sqrt(P[i] * P[j]) for i, j in pairs if T[i][j] > 0)
                    pos_lin = sum(T[i][j] * P[j] for i, j in pairs if T[i][j] > 0)
                    assert b <= pos_sqrt + 1e-12 <= pos_lin + 2e-12
                    assert abs(pos_lin - (float(q) - a)) < 1e-9
                    neg = sum(-T[i][j] * P[i] ** lam * P[j] ** (1 - lam) for i, j in pairs
                              if T[i][j] < 0)
                    assert neg <= a ** (1 - 2 * lam) * b ** (2 * lam) + 1e-12 <= phi(lam) + 2e-12
                    full = sum(T[i][j] * P[i] ** lam * P[j] ** (1 - lam) for i, j in pairs)
                    lhs = float(delta) * norm_p + (1 - float(delta)) * norm_p * full
                    assert abs(lhs - P[0] ** lam) < 1e-9                  # the pairing
                    den = float(delta) - (1 - float(delta)) * phi(lam)
                    if den > 0:
                        assert norm_p <= 1 / den + 1e-9
                        assert L <= N ** lam / den + 1e-9
                        used += 1
                    cases += 1
    return f"dual bound chain: {cases} (table, floor, lambda) cases on 2..5 bits, {used} with " \
           f"positive denominator"


def check_dual_arith():
    """The parameter arithmetic of Section 2: lambda = 1/n and the window choice."""
    for n in list(range(16, 3000)) + [10 ** k for k in range(4, 13)]:
        lam = 1 / n
        x = 2 * lam * math.log(1 / (2 * lam))
        assert phi(lam) <= math.exp(-x) + 1e-15 and x <= 1 / 3
        assert 1 - phi(lam) >= 1.5 * lam * math.log(1 / (2 * lam)) - 1e-15
        assert 2 / ((1 - phi(lam)) / 2) <= 8 * n / (3 * math.log(n / 2)) + 1e-9
    worst = 0.0
    for n in (16, 64, 1000, 10 ** 5, 10 ** 8):
        D = n / math.log2(n)
        for k in range(1, 400):
            eps = (1 / 64) * 0.97 ** k
            u, ell = math.log(1 / eps), math.log2(1 / eps)
            lam = max(1 / n, 8 * eps / u)
            assert 8 * eps / u < 1 / 16
            one_m = 1 - phi(lam)
            assert one_m >= 6 * eps - 1e-15 and one_m >= 1.5 / n * math.log(n / 2) - 1e-15
            delta = 0.5 - eps
            den = delta - (1 - delta) * phi(lam)
            assert den >= one_m / 6 - 1e-15 >= math.log(n / 2) / (4 * n) - 2e-15
            log_bound = lam * n * math.log(2) - math.log(den)
            assert log_bound <= math.log(24 * D) + 24 * eps * n / ell + 1e-12
            worst = max(worst, log_bound - math.log(D) - 8 * eps * n / ell)
    return f"dual-bound arithmetic: lambda = 1/n for 16 <= n < 3000 and 10^4..10^12; window " \
           f"choice on a grid, max ratio to D exp(8 eps n / l) = {math.exp(worst):.2f}"


def check_levels(rng):
    """The level-tracking chain of Section 6 on random admissible tables near the half floor."""
    cases = 0
    for n in (3, 4, 5):
        N = 2 ** n
        for _ in range(12):
            for delta in (Q(9, 20), Q(1, 2), Q(11, 20)):
                g = floor_table(n, delta, rng)
                v = coeffs([1 / x for x in g])
                h = [(x - delta) / (1 - delta) for x in g]
                ch = coeffs(h)
                S = [[ch[i ^ j] for j in range(N)] for i in range(N)]
                q = A(h)
                B = [[abs(S[i][j]) + ((1 - q) if i == j else 0) for j in range(N)] for i in range(N)]
                L = sum(abs(x) for x in v)
                P = [abs(x) / L for x in v]
                r = (1 - delta) / delta
                Qv = [sum(B[i][j] * P[j] for j in range(N)) for i in range(N)]
                for i in range(N):                                         # (6.3), exact
                    assert P[i] <= r * Qv[i] + (Q(1) / (delta * L) if i == 0 else 0)
                s = [1 if x >= 0 else -1 for x in v]
                T = [[s[i] * S[i][j] * s[j] for j in range(N)] for i in range(N)]
                val = sum((B[i][j] + T[i][j]) * P[j] for i in range(N) for j in range(N))
                assert val == 1 - 1 / r + 1 / ((1 - delta) * L)           # exact
                Pf = [float(x) for x in P]
                u = [math.sqrt(x) for x in Pf]
                uBu = sum(float(B[i][j]) * u[i] * u[j] for i in range(N) for j in range(N))
                assert uBu <= float(val) + 1e-12
                Z = [(-math.log2(x) if x > 0 else math.inf) for x in Pf]
                rf, cf = float(r), 1 / (float(delta) * float(L))
                for w in (2.0, 2.5, 3.0):
                    K = math.ceil((n + 2) / w) + 1
                    U = [sum(Pf[j] for j in range(N) if Z[j] <= k * w) for k in range(K + 1)]
                    bk = [0.0] + [sum(Pf[j] * float(B[i][j]) for i in range(N) for j in range(N)
                                      if Z[i] <= k * w and Z[j] > (k - 1) * w)
                                  for k in range(1, K + 1)]
                    for k in range(1, K + 1):
                        assert U[k] <= cf + rf * (U[k - 1] + bk[k]) + 1e-12
                    assert sum(bk) <= 3 * 2 ** (w / 2) * uBu + 1e-12
                    if U[0] == 0:
                        tot = cf * sum(rf ** j for j in range(K)) + \
                            sum(rf ** (K - k + 1) * bk[k] for k in range(1, K + 1))
                        assert U[K] <= tot + 1e-12
                cases += 1
    return f"level tracking: {cases} (table, floor) cases on 3..5 bits, three level widths"


def check_profile():
    """Pure arithmetic for (6.2): the scaled geometric sums (1/(delta D)) sum_{j<J} r^j with
    r = (1 - delta)/delta, delta = 1/2 + c/D, against 2 int_0^{J/D} exp(-4cx) dx, at both cutoffs
    of Sections 6 and 7; and the ratios J/D, which tend to 1/2 (slowly)."""
    def Psi(c, y):
        return 2 * y if c == 0 else -math.expm1(-4 * c * y) / (2 * c)

    def scaled_sum(n, c, J):
        D = n / math.log2(n)
        delta = 0.5 + c / D
        if c == 0:
            return J / (delta * D)
        lr = math.log1p(-2 * c / D) - math.log1p(2 * c / D)              # log r
        return (-math.expm1(J * lr)) / (-math.expm1(lr)) / (delta * D)

    rows = []
    cs = (-2, -1, -0.5, 0, 0.5, 1, 2)
    for k in (20, 30, 40, 60, 100, 200):
        n = 2.0 ** k
        Nn = math.log2(n)
        D = n / Nn
        w = 2 * Nn - 6 * math.log2(Nn)
        Kup = math.ceil((n + Nn) / w)
        rho = Nn ** (-1 / 3)
        kminus = math.floor((1 - rho) * D / 2)
        dev = max(abs(scaled_sum(n, c, J) - Psi(c, J / D)) for c in cs for J in (Kup, kminus))
        assert dev <= 100 / D + 1e-12
        rows.append((k, dev, Kup / D, kminus / D))
    return "profile sums: max |sum - integral| over |c| <= 2 and both cutoffs, and the cutoffs " \
           "J/D (upper, lower): " + \
        ", ".join(f"n=2^{k}: {e:.0e} ({u:.3f}, {l:.3f})" for k, e, u, l in rows)


def check_profile_lower_shift():
    """The density shift a - delta = 10000/n of the lower construction (Section 8.2) at c = 0:
    the lower sum (1/(aD)) sum_{j<k_-} r_a^j as a fraction of Phi(0) = 1. Multiprecision
    (decimal, enough digits to resolve 1/n) for n = 2^1000 and 2^3000; a closed form in floating
    point, accurate to relative order 1/D, for all listed n."""
    from decimal import Decimal as Dm, getcontext, ROUND_FLOOR

    def exact(N, shift=10000):
        getcontext().prec = int(N * 0.302) + 60
        n = Dm(2) ** N
        D = n / N
        rho = Dm(N) ** (Dm(-1) / 3)
        J = int(((1 - rho) * D / 2).to_integral_value(rounding=ROUND_FLOOR))
        a = Dm(1) / 2 + Dm(shift) / n
        z = 2 * a - 1
        lr = (1 - z).ln() - (1 + z).ln()
        return float((1 - (J * lr).exp()) / (1 - lr.exp()) / (a * D))

    def closed(N, shift=10000):
        jd = (1 - N ** (-1 / 3)) / 2                 # k_-/D up to O(1/D)
        x = 4 * shift * jd / N                       # -k_- log r_a up to relative O(1/n)
        return 2 * jd * (-math.expm1(-x)) / x

    vals = {N: closed(N) for N in (1000, 3000, 10000, 30000, 100000)}
    for N in (1000, 3000):
        assert abs(exact(N) - vals[N]) < 1e-9
    assert abs(vals[1000] - 0.05) < 0.001 and abs(vals[3000] - 0.15) < 0.001
    assert abs(vals[10000] - 0.43) < 0.01
    return "profile lower bound with the shift 10000/n, fraction of Phi(0) (exact for 2^1000, " \
        "2^3000): " + ", ".join(f"n=2^{N}: {v:.3f}" for N, v in vals.items())


def check_shell():
    """The shell recurrence (5.1): ratio bounds and the tapered one-step bound, plus the exact
    facts about the flat symbol set E_0."""
    # exact facts for E_0 on small b
    for v in (1, 2, 3):
        b = 2 * v
        E0 = [x for x in range(2 ** b) if par((x >> v) & x & (2 ** v - 1)) == 1]
        a0 = Q(len(E0), 2 ** b)
        assert a0 == Q(1, 2) * (1 - Q(1, 2 ** v))
        c = coeffs([Q(1 if x in E0 else 0) for x in range(2 ** b)])
        assert all(abs(c[u]) == Q(1, 2 ** (v + 1)) for u in range(1, 2 ** b))
        gE = autocorr(set(E0), 2 ** b)
        Bn = 2 ** b - 1
        assert all(gE[y] == a0 - (1 - a0) / Bn for y in range(1, 2 ** b))
    out = []
    for b in (14, 16, 18, 20):
        eta = 2.0 ** (-1 - b / 2)
        Bn = 2 ** b - 1
        a = 0.5 - eta
        ra = a / (1 - a)
        assert 1 / Bn <= eta and 1 - 4 * eta <= ra <= 1 - 3 * eta
        assert a - (1 - a) / Bn >= 0.5 - 2 * eta                     # floor of g_E
        for m, t in ((2 ** 22, 64), (2 ** 24, 400), (2 ** 26, 2000)):
            if t / m > eta / 8:
                continue
            u = [0.0, 1.0]                                             # u_{-1}, u_0
            for j in range(t):
                x = j / m
                nxt = ((ra + x * (1 - 1 / Bn)) * u[-1] - x / Bn * u[-2]) / (1 - x)
                assert 0.5 * u[-1] <= nxt <= (1 - eta) * u[-1] * (1 + 1e-12)
                u.append(nxt)
            U = u[1:]                                                  # U[j] = u_j
            w = [1.0 if 2 * j <= t else 2 * (t - j) / t for j in range(t + 1)]
            ph = [(-1) ** j * U[j] * w[j] for j in range(t + 1)] + [0.0]
            K0 = (1 - a) * (2 / t) * (1 - eta) ** (t // 2 - 1)
            worst = 0.0
            for j in range(t + 1):
                x = j / m
                prev = ph[j - 1] if j >= 1 else 0.0
                E = a * ph[j] + (1 - a) * ((1 - x) * ph[j + 1] + x * (1 - 1 / Bn) * ph[j] +
                                           x / Bn * prev)
                assert abs(E) <= K0 * (1 + 1e-9)
                worst = max(worst, abs(E) / K0)
            out.append((b, t, worst))
    return f"shell recurrence: E_0 facts for b = 2, 4, 6; ratio bounds and tapered one-step " \
        f"bound for {len(out)} (b, m, t) cases with b = 14..20, max |E|/K0 = {max(w for _, _, w in out):.2f}"


def check_above(rng):
    """The algebra of the restricted sharpness inequality, exactly."""
    cases = 0
    for _ in range(200):
        a = Q(rng.randint(51, 99), 100)
        t, m = rng.randint(0, 12), Q(rng.randint(1, 50))
        r = (1 - a) / a
        lhs = (1 / a) * ((1 - 2 * r ** (t + 1)) / (1 - r) - 2 * r ** 2 / (m * (1 - r) ** 3))
        rhs = (1 - 2 * r ** (t + 1)) / (2 * a - 1) - 2 * (1 - a) ** 2 / (m * (2 * a - 1) ** 3)
        assert lhs == rhs
        S = sum(Q(j * (j - 1)) * r ** j for j in range(t + 1))
        R = r ** (t + 1) * (2 * r ** 2 + 2 * (t + 1) * r * (1 - r) + t * (t + 1) * (1 - r) ** 2)
        assert (1 - r) ** 3 * S + R == 2 * r ** 2 and R >= 0
        # worst admissible sequence: f_j = 1 - j(j-1)/m up to t, then -1 (series in closed form)
        head = sum(r ** j * (1 - Q(j * (j - 1)) / m) for j in range(t + 1))
        tail = -r ** (t + 1) / (1 - r)
        assert head + tail >= (1 - 2 * r ** (t + 1)) / (1 - r) - 2 * r ** 2 / (m * (1 - r) ** 3)
        cases += 1
    return f"restricted sharpness algebra: {cases} exact cases"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    rng = random.Random(20261222)
    start = time.time()
    for fn in (lambda: check_autocorr(rng), lambda: check_neumann(rng),
               lambda: check_endpoint(rng), check_small_masks, lambda: check_dual(rng),
               check_dual_arith, lambda: check_levels(rng), check_profile,
               check_profile_lower_shift, check_shell,
               lambda: check_above(rng), lambda: check_subcritical_dual(rng),
               check_building_block, lambda: check_rank(rng)):
        t0 = time.time()
        msg = fn()
        print(f"{msg}  [{time.time() - t0:.1f}s]")
    print(f"all checks passed in {time.time() - start:.1f}s")
