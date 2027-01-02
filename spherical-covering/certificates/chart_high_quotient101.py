"""Search the n=101 first clip for a dyadic quotient subdivision."""
from chart_high_mesh import first_chart
from chart import center, normalized, A, P
from jet import S, ctx


def ratios():
    p, _, _ = first_chart()
    n = 101
    N = A(n)
    al, t = (N-1)/N, 1/N
    k, w = A('18.2'), A('.2')
    c0, v, I0, J0, Itot = center(n, k)
    v *= w
    d0 = 1-c0*c0
    c, K = P([c0, v]), P([k, w])
    d = 1-c*c
    u = P([0, -2*c0*v/d0, -v*v/d0])

    def build(e, I):
        f = d0**e/(2*e*I)
        return f*normalized(e, u), 1-(2*e*f*v/d0)*normalized(e-1, u).integral()

    a, b = build(A(n-1)/2, I0)
    f, g = build(N/2, J0)
    E = f-al*c*g
    den = g*t-c*E
    R = a-c*b
    zz = K-p.k
    p0, p1 = p.a(zz)+p.err, p.b(zz)+p.err
    price0 = (n*p0+p.ratio*p1)*(I0/Itot)*b
    common = K*den*b
    num = (price0-n*p0)*common+n*p0*a*(f-K*E)
    # Lean models the two unbalanced Schlaefli series. Remove Price.pref's
    # common balancing factor before choosing the local delta subdivision.
    ctx.cap = 75
    u = S([0, w])
    factor = P(((1+u/k)**-50/(1+u/k).sqrt()*(1-u/(N-k))**50).coeffs())
    return [('h', a, b, .41284, .41909), ('H', f, g, .41265, .41893),
            ('ell', a*E, b*f, .022642, .023068), ('gap', R, b, .018896, .01928),
            ('mult', f*b, a*den, 1171, 1226), ('line', f*R, a*g*d, .022434, .022861),
            ('k1', b*g*d*t-f*R, b*g*d, .0004721, .00048899),
            ('k2', b*g*t-a*E, b*g, .00038941, .00040679),
            ('delta', num*factor, p0*common*factor, -100, .277)]


def search(a, b, l, r):
    for m in [1, 2, 4, 8, 16]:
        e, qs = 0, []
        for j in range(m):
            z = P([A(2*j+1-m)/m, 1/A(m)])
            w = b(z)
            low = w[0]-sum(abs(x) for x in w.coeffs()[1:])
            q = a(z)[0]/w[0]
            if not (low > 0 and q > l and q < r):
                e = float('inf')
                break
            d = (a-q*b)(z)
            err = sum(abs(x) for x in d.coeffs())/low
            e = max(e, float(err)/min(r-float(q), float(q)-l))
            qs.append(round(float(q)*10**12))
        if e < 1:
            return m, e, qs
    raise ValueError((l,r))


if __name__ == '__main__':
    for name, *data in ratios():
        print(name, search(*data))
