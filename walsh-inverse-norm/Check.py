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
  * The improved dual bound: facts about Psi (Psi < phi, monotonicity, Psi(1/6) = 1/4 with the
    exact polynomial identity, the window estimates, lambda*), every step of the proof on random
    tables (floors down to 1/10), and the tree configurations.
  * The lifting lemma (exact, random small instances) and the exact integral formula (exact).
  * The ratio lemma, the exponents E_q(delta) against lambda*(delta), and the window constants.
  * The floor one half for all n: the bound of Proposition 10 and the exact values I_n(1/2),
    n <= 4, over all sets; the Reed-Solomon certificates (exact) and their stack condition.
  * The rank statements: tight family, Sidon signings, the character statement on three bits.
The exhaustive computation of I_n(1/2) for n <= 4 is the proof of Proposition 10(b), and the
exact certificate values are the values stated in Remark 11.5; nothing else here is part of a
proof.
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
                    assert sum(bk) <= 2 ** (w / 2) * uBu + 1e-12           # constant one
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


# ---------------------------------------------------------------- the improved dual bound

def psi_value(lam):
    """Psi(lam) = sup_{u >= 0} (cosh((1 - 2 lam) u) - 1) / (cosh u + 1) (floating point: a coarse
    scan followed by golden-section refinement)."""
    th = 1 - 2 * lam

    def f(u):
        return (math.cosh(th * u) - 1) / (math.cosh(u) + 1)
    u0 = max((k * 0.02 for k in range(3001)), key=f)
    lo, hi = max(0.0, u0 - 0.02), u0 + 0.02
    gr = (math.sqrt(5) - 1) / 2
    for _ in range(100):
        a, b = hi - gr * (hi - lo), lo + gr * (hi - lo)
        if f(a) < f(b):
            lo = a
        else:
            hi = b
    return max(f(lo), f(u0))


def lam_star(delta):
    """The root of (1 - delta) Psi(lam) = delta (bisection; Psi is decreasing)."""
    lo, hi = 1e-9, 0.5 - 1e-12
    for _ in range(60):
        mid = (lo + hi) / 2
        if (1 - delta) * psi_value(mid) > delta:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def check_psi():
    """Facts about Psi: the two forms agree, Psi < phi, Psi decreases, Psi <= (1-2l)/(2 l e),
    Psi(1/6) = 1/4 with the exact polynomial identity, the window estimates near lambda = 0, and
    the exponents lambda*(delta)."""
    grid = [0.001, 0.01, 0.05, 0.1, 1 / 6, 0.2, 0.25, 0.3, 0.4, 0.45, 0.49]
    vals = [psi_value(lam) for lam in grid]
    for lam, ps in zip(grid, vals):
        assert ps < phi(lam)
        assert ps <= (1 - 2 * lam) / (2 * lam * math.e) + 1e-15
        # the t-form at sample points t >= 1 (17.944 is near the maximizer for lambda = 1/6)
        # does not exceed the value computed from the cosh-form
        for t in (1.0, 2.0, 5.0, 17.944, 100.0):
            assert ((t ** (1 - lam) - t ** lam) / (1 + t)) ** 2 <= ps + 1e-12
    assert all(x > y for x, y in zip(vals, vals[1:]))
    # Psi(1/6) = 1/4: u^6 - 2u^5 + 2u + 1 = (u^2 - u - 1)^2 (u^2 + 1), equality at the golden ratio
    for u in range(-20, 21):
        u = Q(u, 3)
        assert u ** 6 - 2 * u ** 5 + 2 * u + 1 == (u * u - u - 1) ** 2 * (u * u + 1)
    t = 9 + 4 * math.sqrt(5)
    assert abs(((t ** (5 / 6) - t ** (1 / 6)) / (1 + t)) ** 2 - 0.25) < 1e-12
    assert abs(((1 + math.sqrt(5)) / 2) ** 6 - t) < 1e-9
    assert abs(psi_value(1 / 6) - 0.25) < 1e-12
    # Psi(1/4) = 1/8: (1 + u^4)^2 - 8 (u^3 - u)^2 = (u^4 - 4u^2 + 1)^2, equality at u^2 = 2 + sqrt 3
    for u in range(-20, 21):
        u = Q(u, 3)
        assert (1 + u ** 4) ** 2 - 8 * (u ** 3 - u) ** 2 == (u ** 4 - 4 * u * u + 1) ** 2
    t = 7 + 4 * math.sqrt(3)
    assert abs(((t ** 0.75 - t ** 0.25) / (1 + t)) ** 2 - 0.125) < 1e-12
    assert abs(psi_value(1 / 4) - 0.125) < 1e-12
    # window: x - x^2/2 <= 1 - phi <= 1 - Psi <= 2 l ln(1/l) + 4 l + l^2, x = 2 l ln(1/(2l))
    for k in range(2, 9):
        lam = 10.0 ** (-k / 2)
        x = 2 * lam * math.log(1 / (2 * lam))
        assert x - x * x / 2 <= 1 - phi(lam) <= 1 - psi_value(lam) + 1e-15
        assert 1 - psi_value(lam) <= 2 * lam * math.log(1 / lam) + 4 * lam + lam * lam
    stars = {d: lam_star(d) for d in (0.4, 0.2, 0.01)}
    assert abs(stars[0.4] - 0.039783) < 2e-6 and abs(stars[0.2] - 1 / 6) < 1e-7
    assert abs(stars[0.01] - 0.424591) < 2e-6
    return "Psi: forms, Psi < phi, monotone, Psi(1/6) = 1/4 and Psi(1/4) = 1/8 (exact identities), " \
           "window estimates, " \
           "lambda*(0.4, 0.2, 0.01) = " + ", ".join(f"{stars[d]:.6f}" for d in (0.4, 0.2, 0.01))


def check_dual_psi(rng):
    """Every step of the proof of Theorem 1' on random admissible tables, including floors
    below 1/3 where Theorem 1 is vacuous."""
    cases, used = 0, 0
    lams = (0.05, 0.1, 1 / 6, 0.25, 0.4, 0.45)
    psis = {lam: psi_value(lam) for lam in lams}
    for n in (2, 3, 4, 5):
        N = 2 ** n
        for _ in range(5 if n < 5 else 2):
            for delta in (Q(1, 10), Q(1, 5), Q(3, 10), Q(2, 5), Q(1, 2), Q(4, 5)):
                g = floor_table(n, delta, rng)
                v = coeffs([1 / x for x in g])
                h = [(x - delta) / (1 - delta) for x in g]
                ch = coeffs(h)
                S = [[ch[i ^ j] for j in range(N)] for i in range(N)]
                q = float(A(h))
                s = [1 if x >= 0 else -1 for x in v]
                T = [[float(s[i] * S[i][j] * s[j]) for j in range(N)] for i in range(N)]
                vf = [abs(float(x)) for x in v]
                L = sum(vf)
                pairs = [(i, j) for i in range(N) for j in range(N)]
                for lam in lams:
                    ps = psis[lam]
                    p = 1 / (1 - lam)
                    norm_p = sum(x ** p for x in vf) ** (1 / p)
                    P = [x ** p / norm_p ** p for x in vf]
                    sq = {(i, j): math.sqrt(P[i] * P[j]) for i, j in pairs}
                    for i, j in pairs:                                   # pointwise lemma
                        lhs = P[i] ** lam * P[j] ** (1 - lam) + P[j] ** lam * P[i] ** (1 - lam)
                        assert lhs >= 2 * sq[i, j] - 1e-15
                        assert lhs - 2 * sq[i, j] <= ps * (P[i] + P[j] + 2 * sq[i, j]) + 1e-12
                    full = sum(T[i][j] * P[i] ** lam * P[j] ** (1 - lam) for i, j in pairs)
                    a = sum(-T[i][j] * P[j] for i, j in pairs if T[i][j] < 0)
                    b = sum(-T[i][j] * sq[i, j] for i, j in pairs if T[i][j] < 0)
                    psd = sum(T[i][j] * sq[i, j] for i, j in pairs)
                    assert psd >= -1e-12 and a + b <= q + 1e-12 <= 1 + 2e-12
                    assert full >= psd - ps * (a + b) - 1e-12 and full >= -ps - 1e-12
                    den = float(delta) - (1 - float(delta)) * ps
                    if den > 0:
                        assert L <= N ** lam / den + 1e-9
                        used += 1
                    cases += 1
    return f"improved dual bound chain: {cases} (table, floor, lambda) cases on 2..5 bits, " \
           f"{used} with positive denominator"


def check_tree():
    """The tree configurations: T = D - W on the complete k-ary tree of depth L, edge weight
    1/(1 + t)^2, t = sqrt(k), u = t^(-level), P = u^2 / sum u^2. Exact level sums give
    sum T_ij P_i^lam P_j^(1-lam) = -(L/(L+1)) ((t^(1-lam) - t^lam)/(1 + t))^2; checked against
    explicit node-by-node sums for small trees, with the column sums and T u = 0."""
    worst = 0.0
    for k in (1, 4, 9, 322):
        t = math.sqrt(k)
        w = 1 / (1 + t) ** 2
        for lam in (0.1, 1 / 6, 0.25):
            target = ((t ** (1 - lam) - t ** lam) / (1 + t)) ** 2
            for L in (1, 2, 3, 5):
                if k ** L > 20000:
                    continue
                parent, level = [-1], [0]
                for lv in range(1, L + 1):
                    for pnode in [i for i in range(len(level)) if level[i] == lv - 1]:
                        for _ in range(k):
                            parent.append(pnode)
                            level.append(lv)
                M = len(level)
                u = [t ** (-lv) for lv in level]
                nb = [[] for _ in range(M)]
                for c in range(1, M):
                    nb[c].append(parent[c])
                    nb[parent[c]].append(c)
                d = [sum(w * u[j] for j in nb[i]) / u[i] for i in range(M)]
                for i in range(M):
                    assert d[i] + w * len(nb[i]) <= 1 + 1e-12              # column sums
                    assert abs(d[i] * u[i] - sum(w * u[j] for j in nb[i])) < 1e-12   # T u = 0
                Z = sum(x * x for x in u)
                P = [x * x / Z for x in u]
                val = sum(d[i] * P[i] for i in range(M)) - sum(
                    w * (P[parent[c]] ** lam * P[c] ** (1 - lam) + P[c] ** lam * P[parent[c]] ** (1 - lam))
                    for c in range(1, M))
                assert abs(val + L / (L + 1) * target) < 1e-12
                worst = max(worst, abs(val + L / (L + 1) * target))
    gap = psi_value(1 / 6) - ((322 ** (5 / 12) - 322 ** (1 / 12)) / (1 + math.sqrt(322))) ** 2
    assert 0 <= gap < 1e-12
    return f"tree configurations: closed form matches node sums (max error {worst:.1e}); " \
           f"k = 322 is within {gap:.1e} of Psi(1/6)"


# ---------------------------------------------------------------- lifting lemma, exact formula

def flat_g(rows, b, d, a):
    """g = a + (1 - a) K on G_d, K(z) = m^{-1} sum_i k(A_i z), k(y) = (B[y = 0] - 1)/(B - 1)."""
    B, m = 2 ** b, len(rows)
    out = []
    for z in range(2 ** d):
        zeros = sum(1 for R in rows if all(par(r & z) == 0 for r in R))
        K = Q(B * zeros - m, m * (B - 1))
        out.append(a + (1 - a) * K)
    return out


def check_lift(rng):
    """Lemma 11.1 (lifting) exactly on random small instances: the identity
    Lambda(g chi_xi) = sum_j R_j nu_j(xi) at every xi and |Lambda(1)| <= A(1/g) max |Lambda(g chi)|."""
    cases = 0
    while cases < 40:
        d, b, m = rng.randint(2, 5), rng.randint(1, 2), rng.randint(2, 3)
        B, N = 2 ** b, 2 ** d
        rows = [[rng.randrange(N) for _ in range(b)] for _ in range(m)]   # A_i x = (r . x)_r
        a = Q(rng.randint(1, 19), 20) * rng.choice((1, 2))
        g = flat_g(rows, b, d, a)
        if any(x == 0 for x in g):
            continue
        # A_i^T y for a symbol y: xor of the rows selected by the bits of y
        At = [[_xor([R[k] for k in range(b) if (y >> k) & 1]) for y in range(B)] for R in rows]
        nu = [[0] * N for _ in range(m + 1)]
        for wv in itertools.product(range(B), repeat=m):
            nu[sum(1 for y in wv if y)][_xor([At[i][y] for i, y in enumerate(wv)])] += 1
        f = [Q(rng.randint(-5, 5)) for _ in range(m + 1)]
        F = lambda j: f[j] if 0 <= j <= m else Q(0)
        R = [a * F(j) + (1 - a) * ((1 - Q(j, m)) * F(j + 1)
                                   + Q(j, m) * Q(B - 2, B - 1) * F(j)
                                   + Q(j, m) / (B - 1) * F(j - 1)) for j in range(m + 1)]
        Phi = [sum(f[j] * nu[j][xi] for j in range(m + 1)) for xi in range(N)]
        gh = coeffs(g)
        lam_g = [sum(Phi[eta] * gh[eta ^ xi] for eta in range(N)) for xi in range(N)]
        for xi in range(N):
            assert lam_g[xi] == sum(R[j] * nu[j][xi] for j in range(m + 1))
        assert abs(Phi[0]) <= A([1 / x for x in g]) * max(abs(x) for x in lam_g)
        cases += 1
    return f"lifting lemma: identity and inequality exact on {cases} random instances"


def check_integral():
    """Proposition 11: A(1/g) for g = delta + (1 - delta) m^{-1} #{i : z_i = 0} on (F_2^b)^m
    equals int_0^oo e^{-tau delta} (2(1 - 1/B) - (1 - 2/B) e^{-tau (1-delta)/m})^m dtau, here
    expanded exactly as sum_k C(m,k) al^(m-k) (-be)^k / (delta + k (1 - delta)/m)."""
    cases = 0
    for b, m in ((1, 2), (1, 4), (2, 2), (2, 3), (3, 2), (2, 4), (4, 2)):
        B = 2 ** b
        for delta in (Q(1, 10), Q(3, 10), Q(1, 2), Q(7, 10)):
            g = []
            for z in range(2 ** (b * m)):
                zeros = sum(1 for i in range(m) if (z >> (b * i)) & (B - 1) == 0)
                g.append(delta + (1 - delta) * Q(zeros, m))
            exact = A([1 / x for x in g])
            al, be, ga = 2 * (1 - Q(1, B)), 1 - Q(2, B), (1 - delta) / m
            formula = sum(math.comb(m, k) * al ** (m - k) * (-be) ** k / (delta + k * ga)
                          for k in range(m + 1))
            assert exact == formula
            cases += 1
    # exponent per bit of the product family: b^-1 log2 max_t (al e^{-delta t} - be e^{-t})
    rates = []
    for delta in (0.4, 0.2, 0.01):
        best = 0.0
        for b in range(2, 30):
            B = 2 ** b
            al, be = 2 * (1 - 1 / B), 1 - 2 / B
            if delta >= (B - 2) / (2 * (B - 1)):
                continue
            t = -math.log(al * delta / be) / (1 - delta)
            best = max(best, math.log2(al * math.exp(-delta * t) - be * math.exp(-t)) / b)
        rates.append(best)
    assert abs(rates[0] - 0.0068) < 1e-4 and abs(rates[1] - 0.070) < 1e-3 and abs(rates[2] - 0.26) < 1e-2
    return f"exact integral formula: {cases} (b, m, delta) cases, exact equality; product-family " \
           f"exponents at delta = 0.4, 0.2, 0.01: " + ", ".join(f"{r:.4f}" for r in rates)


def rho_plus(c, kap, s):
    beta = c + (1 - kap) * s
    return (beta + math.sqrt(beta * beta - 4 * kap * s * (1 - s))) / (2 * (1 - s))


def check_ratio():
    """Lemma 11.2: Q(kappa, s) < 0, rho_+ increasing and < 1 below s_b, and
    c <= u_{j+1}/u_j <= rho_+(j/m) along the recurrence."""
    cases = 0
    for delta in (0.01, 0.1, 0.2, 0.33, 0.45, 0.49):
        for b in range(2, 14):
            kap = 1 / (2 ** b - 1)
            if kap >= 1 - 2 * delta:
                continue
            c = (delta + kap) / (1 - delta)
            sb = (1 - c) / (2 * (1 - kap))
            m = 4000
            r_prev, rp_prev = None, 0.0
            u_prev, u = 0.0, 1.0
            for j in range(int(0.999 * sb * m)):
                x = j / m
                assert (1 - x) * kap ** 2 - (c + (1 - kap) * x) * kap + kap * x < 0
                rp = rho_plus(c, kap, x)
                assert rp_prev <= rp < 1
                u_next = ((c + (1 - kap) * x) * u - kap * x * u_prev) / (1 - x)
                r = u_next / u
                assert c - 1e-12 <= r <= rp + 1e-12
                u_prev, u, rp_prev = u, u_next, rp
                if u < 1e-250:
                    u_prev, u = u_prev * 1e250, u * 1e250
            cases += 1
    return f"ratio lemma: {cases} (delta, b) recurrences up to s_b"


def eq_value(delta, bmax=27, grid=4000):
    """Floating-point evaluation of E_q(delta): right-endpoint (lower) Riemann sums of
    int_0^tau log2(1/rho_+) against H(tau) + tau log2(B - 1)."""
    best = (0.0, None, None)
    for b in range(2, bmax + 1):
        kap = 1 / (2 ** b - 1)
        if kap >= 1 - 2 * delta:
            continue
        c = (delta + kap) / (1 - delta)
        sb = (1 - c) / (2 * (1 - kap))
        W, prev = 0.0, 0.0
        for k in range(1, grid + 1):
            s = sb * k / (grid + 1)
            W += (s - prev) * -math.log2(rho_plus(c, kap, s))
            prev = s
            V = -s * math.log2(s) - (1 - s) * math.log2(1 - s) + s * math.log2(2 ** b - 1)
            if W / V > best[0]:
                best = (W / V, b, s)
    return best


def check_exponents():
    """Theorem 8 against Theorem 1': floating-point E_q(delta) and lambda*(delta)."""
    rows, ratios = [], []
    for delta in (0.49, 0.45, 0.4, 1 / 3, 0.25, 0.2, 0.1, 0.05, 0.01):
        e, b, tau = eq_value(delta)
        ls = lam_star(delta)
        assert e < ls
        ratios.append(e / ls)
        rows.append(f"{delta:.3f}:{e:.5f}/{ls:.5f}")
    assert 0.93 < min(ratios) and max(ratios) < 0.98
    return "exponents E_q/lambda* (floating point): " + " ".join(rows) + \
        f"; ratio in [{min(ratios):.3f}, {max(ratios):.3f}]"


def check_window_constants():
    """Theorem 9: the explicit lower bound (l ln 2 / eps) W/V >= [(4 - 2/l)/(1 + 2 eps) - 1.5/l] /
    (2 (1 + (log l + 2)/l)) at b = ceil(log(l/eps)) + 1, tau = eps/l (checked against the integral
    for moderate eps), and the upper choice lambda = 2(1 + eta) eps / ln(1/eps)."""
    out = []
    for k in (2, 3, 4, 6, 9, 12):
        eps = 10.0 ** (-k)
        ell = math.log2(1 / eps)
        b = math.ceil(math.log2(ell / eps)) + 1
        kap = 1 / (2 ** b - 1)
        delta = 0.5 - eps
        c = (delta + kap) / (1 - delta)
        tau = eps / ell
        assert kap <= eps / ell and tau < (1 - c) / 2
        n_int = 2000
        W = sum(-math.log(rho_plus(c, kap, tau * (i + 1) / n_int)) for i in range(n_int)) * tau / n_int
        V = (-tau * math.log2(tau) - (1 - tau) * math.log2(1 - tau) + tau * math.log2(2 ** b - 1))
        lhs = ell * W / (eps * V)                          # W in nats: (l ln2/eps) (W/ln2)/V
        bound = ((4 - 2 / ell) / (1 + 2 * eps) - 1.5 / ell) / (2 * (1 + (math.log2(ell) + 2) / ell))
        assert lhs >= bound
        out.append(f"{bound:.3f}")
    for eta in (0.5, 0.1):
        for k in (8, 12, 20, 40):
            eps = 10.0 ** (-k)
            lam = 2 * (1 + eta) * eps / math.log(1 / eps)
            x = 2 * lam * math.log(1 / (2 * lam))
            assert x - x * x / 2 > 4 * eps
    return "window constant: explicit lower bounds at eps = 1e-2..1e-12: " + ", ".join(out) + \
        " (tending to 2 slowly)"


# ---------------------------------------------------------------- the floor one half for all n

def check_half_all_n():
    """Proposition 10: the bound max(2, min (2K + 2^(1 + w/2))/(1 - 2^(n - K w))) evaluated on a
    grid, and the exact values I_n(1/2) = 1, 7/4, 7/4, 9/4 (n = 1..4) over all sets, and
    M_1(1/2) = 2."""
    def bound(n):
        best = math.inf
        for i in range(0, 4000):
            w = 2 + i * 0.01
            for K in range(int(n / w) + 1, int(n / w) + 8):
                if K * w > n:
                    best = min(best, (2 * K + 2 ** (1 + w / 2)) / (1 - 2 ** (n - K * w)))
        return max(2.0, best)
    ub = {n: bound(n) for n in (1, 2, 3, 4, 16, 64, 256)}
    exact = {}
    for n in (1, 2, 3, 4):
        N = 2 ** n
        perms = [[x ^ z for x in range(N)] for z in range(N)]
        best = Q(0)
        cache = {}
        for mask in range(1, 2 ** N, 2):                     # 0 in X (translation invariance)
            X = [x for x in range(N) if (mask >> x) & 1]
            if 2 * len(X) <= N:
                continue
            cnt = tuple(sum(1 for x in X if (mask >> perms[z][x]) & 1) for z in range(N))
            if min(2 * c for c in cnt) < len(X):
                continue
            key = (cnt, len(X))
            if key not in cache:
                cache[key] = A([Q(len(X), c) for c in cnt])
            best = max(best, cache[key])
        exact[n] = best
        assert best <= ub[n]
    assert [exact[n] for n in (1, 2, 3, 4)] == [Q(1), Q(7, 4), Q(7, 4), Q(9, 4)]
    g = [Q(1), Q(1, 2)]
    assert A(g) == 1 and A([1 / x for x in g]) == 2
    # best-found witnesses for M_n(1/2), n = 2, 3, 4 (lower bounds 5/2, 11/4, 38/13)
    wit = {}
    for n in (2, 3):
        g = [Q(1)] + [Q(1, 2)] * (2 ** n - 1)
        wit[n] = (g, Q(3) - Q(2, 2 ** n))
    S4 = {2, 4, 8, 10, 11, 15}
    wit[4] = ([Q(13, 18) if x in S4 else Q(1, 2) for x in range(16)], Q(38, 13))
    for n, (g, val) in wit.items():
        assert min(g) >= Q(1, 2) and A(g) <= 1 and A([1 / x for x in g]) == val
        assert val <= ub[n]
    return "floor one half: exact I_n(1/2) = " + ", ".join(str(exact[n]) for n in (1, 2, 3, 4)) + \
        "; witnesses M_n(1/2) >= 2, 5/2, 11/4, 38/13" + \
        "; bound of Proposition 10 at n = 1, 2, 3, 4, 16, 64, 256: " + \
        ", ".join(f"{ub[n]:.1f}" for n in (1, 2, 3, 4, 16, 64, 256))


RS_CERTS = {   # (n, kind): (b, h, t, f_1..f_t); f_0 = 1
    (16, "I"): (2, 4, 1, ["-37/50"]),
    (16, "M"): (4, 4, 1, ["-273/526"]),
    (64, "I"): (8, 7, 2, ["-356322/505297", "372337/992288"]),
    (64, "M"): (6, 10, 4, ["-460068/579683", "233594/387951", "-395796/955535", "38049/174410"]),
    (256, "I"): (12, 20, 9, ["-305952/335207", "757325/920084", "-520924/712645", "1411/2218",
                             "-300883/558763", "436252/996587", "-227706/682261", "2631/11627",
                             "-46723/405887"]),
    (256, "M"): (9, 28, 13, ["-872091/945772", "505521/596603", "-696449/898466", "137915/195618",
                             "-79091/124275", "411543/723484", "-263542/525235", "282013/648785",
                             "-71651/195203", "685/2296", "-184628/809961", "124129/799648",
                             "-76681/964523"]),
}


def gf_mul(x, y, b):
    poly = {2: 0b111, 4: 0b10011}[b]
    r = 0
    while y:
        if y & 1:
            r ^= x
        y >>= 1
        x <<= 1
        if x >> b:
            x ^= poly
    return r


def check_rs():
    """The Reed-Solomon certificates: exact values |f_0| / max_{j <= t+1} |R_j| with the
    embedded rational f; the parameter constraints 2t + 2 <= h <= 2^b and hb (resp. b + hb) <= n;
    and the stack condition through h for the two smallest codes (all stacks of at most h maps
    have full row rank over F_2)."""
    vals = {}
    for (n, kind), (b, h, t, fs) in RS_CERTS.items():
        B = 2 ** b
        assert 2 * t + 2 <= h <= B and (h * b <= n if kind == "M" else b + h * b <= n)
        a = Q(1, 2) + Q(1, 2 ** (b // 2 + 1)) if kind == "I" else Q(B + 1, 2 * B)
        floor = a - (1 - a) / (B - 1)
        assert floor >= Q(1, 2)
        f = [Q(1)] + [Q(x) for x in fs]
        F = lambda j: f[j] if 0 <= j <= t else Q(0)
        R = [a * F(j) + (1 - a) * ((1 - Q(j, B)) * F(j + 1) + Q(j, B) * Q(B - 2, B - 1) * F(j)
                                   + Q(j, B) / (B - 1) * F(j - 1)) for j in range(t + 2)]
        vals[n, kind] = 1 / max(abs(x) for x in R)
    # the printed lower bounds are truncations: certificate >= bound > certificate - 1e-4
    expect = {(16, "I"): "1.7699", (16, "M"): "3.4726", (64, "I"): "4.9825", (64, "M"): "8.5334",
              (256, "I"): "17.0705", (256, "M"): "24.4918"}
    trunc = lambda v: Q(math.floor(v * 10 ** 4), 10 ** 4)
    for key, v in vals.items():
        assert Q(expect[key]) <= v < Q(expect[key]) + Q(1, 10 ** 4)
        assert trunc(v) == Q(expect[key])
    for b, h in ((2, 4), (4, 4)):
        q = 2 ** b
        # map of evaluation point al: x in F_q^h (d = hb bits) -> sum_k al^k x_k; bit rows
        def row_bits(al):
            pw = [1]
            for _ in range(1, h):
                pw.append(gf_mul(pw[-1], al, b))
            rows = []
            for bit in range(b):              # output bit `bit` as a parity of the d input bits
                vec = 0
                for k in range(h):
                    for ib in range(b):       # input x_k = 2^ib contributes pw[k] * 2^ib
                        if (gf_mul(pw[k], 1 << ib, b) >> bit) & 1:
                            vec |= 1 << (b * k + ib)
                rows.append(vec)
            return rows
        maps = [row_bits(al) if al else [1 << ib for ib in range(b)] for al in range(q)]
        for j in range(1, h + 1):
            for S in itertools.combinations(range(q), j):
                assert gf2_rank([r for i in S for r in maps[i]]) == j * b
    return "Reed-Solomon certificates (exact): " + ", ".join(
        f"n={n} {k}: {float(trunc(v)):.4f}" for (n, k), v in vals.items()) + \
        "; stack condition verified for (b, h) = (2, 4), (4, 4)"


# ---------------------------------------------------------------- rank: chain, family, Sidon

def check_rank_new(rng):
    """Proposition 12: the trace-norm chain is checked through its two ends (A(f g_X) <= sqrt(r)
    is in check_rank); the tight family X = G_k x S for the inner product; the Sidon set
    {0,3,4,6,8,9} in F_2^4; and the character statement on all sets of three bits."""
    fam = 0
    for k in (2, 3):
        N = 4 ** k
        f = [(-1) ** par((z & (2 ** k - 1)) & (z >> k)) for z in range(N)]
        assert A(f) == 2 ** k
        for _ in range(4):
            S = sorted(rng.sample(range(2 ** k), rng.randint(1, 2 ** k)))
            X = {w | (s << k) for w in range(2 ** k) for s in S}
            g = autocorr(X, N)
            Xs = sorted(X)
            r = rank([[f[x ^ y] for y in Xs] for x in Xs])
            assert r == len(S) ** 2
            assert A([f[z] * g[z] for z in range(N)]) == len(S)
            assert Q(2 ** k) == Q(len(S)) / Q(len(X), N)          # A(f) = sqrt(r)/alpha
            fam += 1
    X = [0, 3, 4, 6, 8, 9]
    sums = {x ^ y for x, y in itertools.combinations(X, 2)}
    assert len(sums) == 15 and sums | {0} == set(range(16))
    g = autocorr(set(X), 16)
    assert A([1 / x for x in g]) == Q(19, 4) and min(g) == Q(1, 3)
    chars = {tuple((-1) ** par(a & z) for z in range(16)) for a in range(16)}
    dist = {}
    for eps in itertools.product((1, -1), repeat=6):
        f = [1] * 16
        for (i, x), (j, y) in itertools.combinations(enumerate(X), 2):
            f[x ^ y] = eps[i] * eps[j]
        assert rank([[f[x ^ y] for y in X] for x in X]) == 1
        val = A(f)
        assert (val == 1) == (tuple(f) in chars)
        dist[val] = dist.get(val, 0) + 1
    assert dist == {Q(1): 32, Q(7, 2): 32}
    # character statement: g_X > 1/2 and rank one force +-f to be a character (all sets, 3 bits)
    N, sets = 8, 0
    chars3 = {tuple((-1) ** par(a & z) for z in range(N)) for a in range(N)}
    for mask in range(1, 2 ** N):
        Xs = [x for x in range(N) if (mask >> x) & 1]
        g = autocorr(set(Xs), N)
        if min(g) <= Q(1, 2):
            continue
        sets += 1
        for fv in itertools.product((1, -1), repeat=N):
            if rank([[fv[x ^ y] for y in Xs] for x in Xs]) == 1:
                assert tuple(fv) in chars3 or tuple(-v for v in fv) in chars3
    return f"rank: tight family on {fam} sets, Sidon signings A(f) in {{1: 32, 7/2: 32}}, " \
           f"character statement on all {sets} sets of three bits with g_X > 1/2"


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
               check_building_block, lambda: check_rank(rng), check_psi,
               lambda: check_dual_psi(rng), check_tree, lambda: check_lift(rng), check_integral,
               check_ratio, check_exponents, check_window_constants, check_half_all_n, check_rs,
               lambda: check_rank_new(rng)):
        t0 = time.time()
        msg = fn()
        print(f"{msg}  [{time.time() - t0:.1f}s]")
    print(f"all checks passed in {time.time() - start:.1f}s")
