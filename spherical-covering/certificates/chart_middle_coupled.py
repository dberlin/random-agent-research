"""Propose dyadic regular moment polynomials, tracking each allowed pivot.

A table entry is (low-to-high coefficients, uniform absolute radius), all in
multiples of 2^-precision. The Lean evaluator checks the recurrence residuals,
so neither the proposals nor the order used for long division are trusted.
"""
from fractions import Fraction
from math import ceil


def partitions(s, largest=6):
    if not s:
        yield ()
    for i in range(min(s, largest), 0, -1):
        for p in partitions(s-i, i):
            yield (i,)+p


def drop(p, e):
    xs = list(p)
    xs.remove(e)
    if e > 1:
        xs.append(e-1)
    return tuple(sorted(xs, reverse=True))


def add(*terms):
    cs = [0]*max(len(p) for _, (p, _) in terms)
    err = 0
    for a, (p, e) in terms:
        err += abs(a)*e
        for i, x in enumerate(p):
            cs[i] += a*x
    return cs, err


def mul(p, y):
    q, e = y
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out, sum(map(abs, p))*e


def divide(p, q, degree):
    r = list(p) + [0]*(degree+1+len(q))
    u = []
    for i in range(degree+1):
        x = round(Fraction(r[i], q[0]))
        u.append(x)
        for j, y in enumerate(q):
            r[i+j] -= x*y
    return u


def lower(p):
    return p[0]-sum(map(abs, p[1:]))


def fit(ys, den, degree):
    """Use one nominal solution, but cover every labeling of the pivot."""
    d = lower(den)
    if d <= 0:
        raise ValueError('denominator model needs a smaller window')
    nums = list(ys)
    t = divide(nums[0][0], den, degree)
    image = mul(den, (t, 0))
    def gap(y):
        p, e = add((1, y), (-1, image))
        return ceil(Fraction(sum(map(abs, p))+e, d))
    return t, max(map(gap, nums))+2


def moments(n, a, v, base, *, precision=160, degree=24, order=6, signs=(False, True)):
    """Return (dimension, sign, descending partition) ↦ dyadic model."""
    if not 0 < precision <= 1024:
        raise ValueError('precision outside JetBall guard range')
    A = [Fraction(a), Fraction(v)]
    out = {(m, j, ()): y for (m, j), y in base.items()}
    for s in range(1, order+1):
        for m in range(n-order+s, n+1, 2):
            B = [1+(m-1)*a, (m-1)*v]
            D = mul([1-a, -v], (B, 0))[0]
            def numerator(p, j, e):
                q = drop(p, e)
                def src(i):
                    if i:
                        return add((i, out[m, j, drop(q, i)]))
                    t = out[m-1, j, q]
                    return add((1, t), (-1, out[m-1, False, q])) if j else t
                total = add((m-len(q), src(0)), *((1, src(i)) for i in q))
                return add((1, mul(B, src(e-1))), (-1, mul(A, total)))
            for p in partitions(s, order):
                for j in signs:
                    out[m, j, p] = fit((numerator(p, j, e) for e in dict.fromkeys(p)), D, degree)
    return out


def law(n, out, *, precision=160, degree=24):
    """Enclosures for all normalized laws, including orbit E and L."""
    result = {}
    for j in (False, True):
        den, err = out[n, j, ()]
        d = lower(den)-err
        if d <= 0:
            raise ValueError(f'base spread exceeds center for sign {j}')
        def normalize(y):
            p, e = add((1 << precision, y))
            t = divide(p, den, degree)
            r, s = add((1, (p, e)), (-1, mul(den, (t, 0))))
            return t, ceil(Fraction(sum(map(abs, r))+s+err*sum(map(abs, t)), d))+2
        for p in partitions(6):
            result[j, p] = normalize(out[n, j, p])
        x, y, z = (out[n, j, p] for p in ((2, 2), (2, 1, 1), (1, 1, 1, 1)))
        result[j, 'E'] = normalize(add((1, x), (-2, y), (1, z)))
        result[j, 'L'] = normalize(add((1, x), (n-4, y), (3-n, z)))
    return result
