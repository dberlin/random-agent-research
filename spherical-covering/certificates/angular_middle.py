"""Certify AngularRootMiddle's feasible middle cone at n=46, K=13/2.

Run python -B certificates/angular_middle.py. No sampling or interpolation:
first check the monomial truncation directly in Bernstein form, then check
smaller controls obtained by signed Chebyshev projection on each rectangle.
All reported decimals are for display only; the checks use Arb balls.
"""
from math import comb
from time import perf_counter

from flint import arb as A, arb_mat as Mat, arb_poly as Poly, ctx

from angular_diagonal import ORDER, moments, proposal


CUT = 256  # first omitted power of y = x / L, before division
DT, DX = 88, 124
BITS = 192


def majorants(n, root, b, L, fields, m0, n0):
    """Absolute coefficient sums at |T|=1, |x|=B=3L/2; propagate the
    moment recurrences without truncating the reciprocal or any product.
    """
    t, B = 1/n, 3*L/2
    price, h, c, balance = fields

    def seed(first, odd, offset):
        # Each parity advances by the decreasing ratio below. Sum both
        # remaining geometric majorants starting at powers 128 and 129.
        def ratio(i):
            return B**2 * (1+(i+offset)*t)/(i+2)
        assert ratio(128) < 1
        row = [first, odd*B]
        for i in range(128):
            row.append(row[i]*ratio(i))
        return sum(row[:128]) + (row[128]+row[129])/(1-ratio(128))

    g, m, w = seed(A(1), 0, -1), seed(m0, 1, -1), seed(n0, 1, 0)
    assert B**2*t < 1
    table = [[m], [w, 1/(1-t)+B*w]]
    for i in range(2, len(h)+1):
        den = 1+(i-2)*t
        row = [((1+(i-3)*t)*table[i-2][0]+t*B)/((1-B**2*t)*den)]
        for j in range(1, i+1):
            term = 1 if j == 1 else (j-1)*table[i-2][j-2]
            row.append(term/den+B*row[-1])
        table.append(row)

    def expansion(field, r, v):
        return sum(abs(a)*comb(i, j)*(root*t)**j*table[i+r+v][j+v]
                   for i, a in enumerate(field) for j in range(i+1))

    common = root*(B+b)*expansion(c, 1, 0)
    u = abs(price)*g + expansion(h, 1, 0) + (1-t)*root*expansion(h, 0, 1) + common + m
    v = root*expansion(c, 0, 1) + expansion(balance, 0, 0) + A(11)/50*common
    negative = A(267)/100*(5/(1-t)+6*B*w)+m
    # [x^k]_j at |x|,|bT| <= L has norm <= binom(k,j)*L^(k-j),
    # also at coincidence. The multiplier relative to B^k is decreasing
    # from CUT onward for j=0,1,2 by the ratio test at j=2.
    assert 0 < b < L and (CUT+1)*L < (CUT-1)*B
    q = (L/B)**CUT
    return [u*q*comb(CUT, 2)/L**2, v*q*CUT/L, negative*q, w*q]


def divide(p, b, L):
    """Synthetic division by L*y-b*T; each y-coefficient is in Arb[T]."""
    q = p[-1]
    result = [None]*(len(p)-1)
    for i in reversed(range(len(result))):
        result[i] = q*(1/L)
        q = p[i] + result[i].left_shift(1)*b
    return result


def powers():
    n, K, L = A(46), A(13)/2, A(7)/2
    root, t = K.sqrt(), 1/n
    b = (K-1)/((1-t)*root)
    fields = proposal()
    price, h, c, balance = fields
    assert CUT <= ORDER
    g, table = moments(n, L, len(h)-1)
    m, w = table[0][0], table[1][0]
    analytic = majorants(n, root, b, L, fields, m[0], w[0])

    def expansion(field, r, v):
        result = [Poly([]) for _ in field]
        for i, a in enumerate(field):
            for j in range(i+1):
                result[i-j] += table[i+r+v][j+v].truncate(CUT)*(a*comb(i, j)*(root*t)**j)
        return result

    u = [price*g.truncate(CUT)-m.truncate(CUT)] + [-p for p in expansion(h, 1, 0)]
    v = [root*p-q for p, q in zip(expansion(c, 0, 1), expansion(balance, 0, 0), strict=True)]
    v.append(Poly([]))
    for i, p in enumerate(expansion(h, 0, 1)):
        u[i] += p*((1-t)*root)
    for i, p in enumerate(expansion(c, 1, 0)):
        xpart, tpart = p.left_shift(1)*(root*L), p*(root*b)
        u[i] -= xpart
        u[i+1] += tpart
        v[i] += xpart*(A(11)/50)
        v[i+1] -= tpart*(A(11)/50)

    def quotient(rows, order):
        polys = [Poly([p[i] for p in rows]) for i in range(CUT)]
        for _ in range(order):
            polys = divide(polys, b, L)
        loss = sum(abs(a) for j, p in enumerate(polys)
                   for a in p.coeffs()[DT+1 if j <= DX else 0:])
        return Mat([[polys[j][i] for j in range(DX+1)] for i in range(DT+1)]), loss

    def scalar(p):
        return Mat([[p[j] for j in range(DX+1)]]), sum(abs(a) for a in p.coeffs()[DX+1:CUT])

    d, ld = quotient(u, 2)
    e, le = quotient(v, 1)
    pos, lp = scalar(m)
    neg, ln = scalar((5/(1-t)-w.left_shift(1)*(6*L))*(A(267)/100)-m)
    z, lz = scalar(w)
    return (d, e, pos, neg, z), analytic, [ld, le, lp.max(ln), lz]


def bernstein(d, lo, hi):
    # Row i, column j is [s^j](1+lo*s)^(d-i)(1+hi*s)^i / binom(d,j).
    # This is the i-th degree-d Bernstein control of x^j on [lo,hi].
    a, b = Poly([1, lo]), Poly([1, hi])
    factors = [A(1)/comb(d, j) for j in range(d+1)]
    rows = []
    for i in range(d+1):
        p = a**(d-i)*b**i
        rows.append([p[j]*factors[j] for j in range(d+1)])
    return Mat(rows)


def chebyshev(d, lo, hi):
    # After x=mid+radius*cos(theta), take Laurent coefficients in
    # exp(i*theta). The symmetric nonconstant coefficients occur twice.
    a = Poly([(hi-lo)/4, (hi+lo)/2, (hi-lo)/4])
    rows = []
    p = Poly([1])
    for j in range(d+1):
        rows.append([p[j]] + [2*p[j+i] for i in range(1, d+1)])
        p *= a
    return Mat(rows).transpose()


def cheb_controls(d):
    x = Poly([0, 1])
    basis = [Poly([1]), x]
    for _ in range(2, d+1):
        basis.append(2*x*basis[-1]-basis[-2])
    return bernstein(d, A(-1), A(1))*Mat([[p[i] for i in range(d+1)] for p in basis]).transpose()


def transform(fields, left, right):
    r = right.transpose()
    return [(left*m if m.nrows() > 1 else m)*r for m in fields]


def trim(m, dt, dx):
    # Local Chebyshev products are bounded by 1; charge all dropped modes.
    rows = min(m.nrows(), dt+1)
    loss = sum(abs(m[i, j]) for i in range(m.nrows())
               for j in range(dx+1 if i < rows else 0, m.ncols()))
    return Mat([[m[i, j] for j in range(dx+1)] for i in range(rows)]), loss


def check(controls, cost):
    # Use midpoints as exact controls. Partition of unity charges the
    # largest Arb radius once per field, not once per coefficient.
    rounding = [max(x.rad() for x in m.entries()) for m in controls]
    eps = A(1)/10**6
    for i, (loss, radius) in enumerate(zip(cost, rounding, strict=True)):
        assert loss + radius < (eps-A(1)/10**8 if i < 2 else eps), (i, loss, radius)
    D, E, W, N = controls
    minima = [A(10**30)]*4
    for j in range(D.ncols()):
        w, z = W[0, j].mid()-eps, abs(N[0, j].mid())+eps
        for i in range(D.nrows()):
            d, e = D[i, j].mid()-eps, abs(E[i, j].mid())+eps
            tests = d, w, 500*d*w-7*z*z, 18*d*w-100*e*e
            for k, value in enumerate(tests):
                assert value > 0, (i, j, k, value)
                minima[k] = minima[k].min(value.lower())
    return rounding, minima


def report(label, xs):
    print(f'{label}:', *(f'{float(x):.5g}' for x in xs))


def main():
    if not __debug__:
        raise RuntimeError('certificate checks require assertions')
    ctx.prec = BITS
    start = perf_counter()
    (d, e, pos, neg, z), analytic, cut = powers()
    print(f'n=46 K=13/2 bits={BITS} x-cut={CUT} direct=({DT},{DX}); fields D E W N')
    report('analytic tail', analytic)
    report('monomial loss', cut)
    common = [x+y for x, y in zip(analytic, cut, strict=True)]
    # The far-left cap uses T <= 1-(sqrt(K)-x)^2/92, x <= -7/4.
    # The near-left rectangle uses its negative minorant on x < 0 only;
    # the positive rectangle supplies x = 0 with W = M.
    cap = A(4)/5
    assert 1-((A(13)/2).sqrt()+A(7)/4)**2/92 < cap
    boxes = ((A(-1), A(-1)/2, cap, neg, 19, 22),
             (A(-1)/2, A(0), A(1), neg, 16, 14),
             (A(0), A(1), A(1), pos, 14, 20))
    count = 0
    for lo, hi, top, w, dt, dx in boxes:
        fields = d, e, w, z
        print(f'y=[{float(lo):g},{float(hi):g}] T<={float(top):g} reduced=({dt},{dx})')
        direct = transform(fields, bernstein(DT, A(0), top), bernstein(DX, lo, hi))
        rounding, minima = check(direct, common)
        report('direct radii', rounding)
        report('direct minima d w slackN slackE', minima)
        coeffs = transform(fields, chebyshev(DT, A(0), top), chebyshev(DX, lo, hi))
        reduced, dropped = zip(*(trim(m, dt, dx) for m in coeffs))
        controls = transform(reduced, cheb_controls(dt), cheb_controls(dx))
        cost = [x+y for x, y in zip(common, dropped, strict=True)]
        rounding, minima = check(controls, cost)
        report('Chebyshev loss', dropped)
        report('reduced radii', rounding)
        report('reduced minima d w slackN slackE', minima)
        count += (dt+1)*(dx+1)
    print(f'passed: direct={len(boxes)*(DT+1)*(DX+1)} reduced={count} elapsed={perf_counter()-start:.3f}s')


if __name__ == '__main__':
    main()
