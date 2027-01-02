"""Propose normalized angular fields at n=46 on K in [6,7].

python -B certificates/angular_family.py [--emit]

The price row and each V-coefficient of H,C,B are stored in ascending
powers of z=2*K-13. All entries share a single dyadic denominator. The
point solves and signed diagonal tests are diagnostics, not uniform bounds.
"""
import argparse
from math import comb
from pathlib import Path

from flint import arb as A, arb_mat as Mat, arb_poly as Poly, ctx, fmpq, fmpz_poly

from uniform62 import fit


N = 46
WIDTH = fit.D + 1
NODES = 23
PREC = 640
BITS = 160
DEN = 1 << BITS
OUTPUT = Path(__file__).resolve().parents[1] / '.lake/angular/AngularMiddleProof/Family46.lean'
NS = 'SphericalCovering.AngularLoss.AngularRoot.Cell.Family46'


def nearest(value):
    q = (value*DEN + A(1)/2).floor().unique_fmpz()
    if q is None:
        raise ArithmeticError('ambiguous rounding of power coefficient')
    return int(q)


@ctx.workprec(PREC)
def proposal():
    """One t-slice of uniform62, no interpolation in the dimension."""
    # The fit caches are keyed by node count alone, not working precision.
    fit.nodes.cache_clear()
    fit.dct.cache_clear()
    saved = fit.T, fit.TC, fit.TW, fit.K
    try:
        fit.T, fit.TC, fit.TW, fit.K = 1, 1/A(N), A(0), NODES
        values = list(map(A, fit.propose(0)))
    finally:
        fit.T, fit.TC, fit.TW, fit.K = saved
    count = 1 + 3*WIDTH
    if len(values) != NODES*count:
        raise ValueError('unexpected uniform62 dimensions')
    basis = fit.chebs(NODES)
    rows = []
    for i in range(count):
        p = sum((v*t for v, t in zip(values[i::count], basis, strict=True)), Poly([]))
        rows.append([nearest(p[j]) for j in range(NODES)])
    return rows


def evaluate(rows, z):
    """Exact specialization; no second rounding, including off the nodes."""
    return [fmpz_poly(row)(z) / fmpq(DEN) for row in rows]


def fields(values):
    return (values[0], values[1:1+WIDTH], values[1+WIDTH:1+2*WIDTH], values[1+2*WIDTH:])


def diagonal(k, x, masses):
    """Signed diagonal linear forms from the original two-index moments.

    Unlike the compressed J recurrence in fit.propose, propagate each
    moment and its x derivative separately. In the partial derivative the
    outside radial power is fixed before setting the radius equal to x.
    """
    t, xi = 1/A(N), k-1
    a, lam = xi/(N-1), 1-t*x*x
    m, w = (p(x) for p in masses)
    g = lam**(A(1-N)/2)
    dm = ((1-t)*x*m-1)/lam
    dg = (1-t)*x*g/lam
    mu = [[(m, dm)], [(w, (x*w-1)/lam)]]
    for i in range(1, WIDTH+1):
        inv = 1/(1+(i-2)*t)
        if i > 1:
            u, du = mu[i-2][0]
            factor = 1+(i-3)*t
            v = (factor*u-t*x)*inv/lam
            dv = ((factor*du-t)*inv+2*t*x*v)/lam
            mu.append([(v, dv)])
        for j in range(1, i+1):
            u, du = mu[i][-1]
            if j == 1:
                v, dv = inv, A(0)
            else:
                y, dy = mu[i-2][j-2]
                v, dv = (j-1)*inv*y, (j-1)*inv*dy
            mu[i].append((v-x*u, dv-u-x*du))

    price, partial, c, y, balance = [], [], [], [], []
    xp = [x**i for i in range(WIDTH)]
    ap = [a**i for i in range(WIDTH)]
    for i in range(WIDTH):
        weights = [comb(i, j)*xp[i-j]*ap[j] for j in range(i+1)]

        def dot(row, offset, derivative):
            return sum(v*row[j+offset][derivative] for j, v in enumerate(weights))

        c.append(dot(mu[i+1], 0, 0))
        y.append(dot(mu[i+1], 1, 0))
        balance.append(dot(mu[i], 0, 0))
        price.append(xi*y[-1]-x*c[-1])
        partial.append(xi*dot(mu[i+1], 1, 1)-x*dot(mu[i+1], 0, 1))
    return g, m, dg, dm, price, partial, c, y, balance


def solve(k, masses):
    """Rebuild the collocation systems at a single K, without the DCT."""
    def sample(n):
        return [diagonal(k, (1+z)*fit.R/2, masses) for z in fit.nodes(n)]

    def matrix(rows):
        return Mat([[x.mid() for x in row] for row in rows])

    first = sample(WIDTH+1)
    sh = matrix([[g, *p] for g, _, _, _, p, *_ in first]).solve(matrix([[r[1]] for r in first]))
    scalar, *h = (x.mid() for x in sh.entries())
    second = sample(WIDTH)
    dh, cm, ym, bm = (matrix([r[i] for r in second]) for i in range(5, 9))
    rhs = matrix([[scalar*r[2]-r[3]] for r in second]) + dh*Mat([[v] for v in h])
    c = cm.solve(rhs)
    b = bm.solve(ym*c)
    return [scalar, *h, *c.entries(), *b.entries()]


def residuals(values, form):
    scalar, h, c, b = fields(values)
    g, m, dg, dm, price, partial, cm, ym, bm = form

    def dot(u, v):
        return sum(a*b for a, b in zip(u, v, strict=True))

    return (scalar*g-m+dot(h, price), scalar*dg-dm+dot(h, partial)-dot(c, cm),
            dot(c, ym)-dot(b, bm))


@ctx.workprec(PREC)
def validate(rows):
    t = 1/A(N)
    masses = fit.moment_power(t, fit.centers(t)[0], 400)
    limits = tuple(map(A, ('1.5e-17', '1.2e-16', '3.2e-17')))
    mismatch = A(0)
    peaks = [A(0)]*3
    for i in range(-2, 3):
        z = fmpq(i, 2)
        k = (13+A(z))/2
        values = list(map(A, evaluate(rows, z)))
        reference = solve(k, masses)
        gap = max((u-v).abs_upper() for u, v in zip(values, reference, strict=True))
        mismatch = mismatch.max(gap)
        speed = (k-1)/((1-t)*k.sqrt())
        signed = [A(0)]*3
        for j in range(9):
            form = diagonal(k, speed*j/8, masses)
            for m, residual in enumerate(residuals(values, form)):
                if residual.abs_upper() > signed[m].abs_upper():
                    signed[m] = residual
                peaks[m] = peaks[m].max(residual.abs_upper())
        print(f'K={float(k):g} max solve mismatch={float(gap):.6g} signed peaks U Ux V:',
              *(x.str(8) for x in signed))
    print('maximum coefficient mismatch:', mismatch.str(8))
    print('max |U| |Ux| |V|:', *(x.str(8) for x in peaks))
    if not mismatch < A('1e-30'):
        raise ArithmeticError('power rows disagree with independent point solves')
    if not all(p < limit for p, limit in zip(peaks, limits, strict=True)):
        raise ArithmeticError('sampled diagonal budget exceeded')


def emit(rows):
    def row(name, values):
        text = ',\n   '.join(map(str, values))
        return f'def {name} : List ℤ :=\n  [{text}]\n\n'

    price, *polys = fields(rows)
    body = f'''module

public import AngularRootIntegerMatrix

@[expose] public section
namespace {NS}

-- Generated by certificates/angular_family.py --emit.
-- Normalized fields: rows in increasing V powers, entries in increasing z=2K-13 powers.
def den : ℤ := 2^{BITS}

''' + row('price', price)
    for name, poly in zip(('h', 'c', 'b'), polys, strict=True):
        names = [f'{name}{i}' for i in range(WIDTH)]
        body += ''.join(row(key, values) for key, values in zip(names, poly, strict=True))
        body += f'def {name} : List (List ℤ) :=\n  [' + ', '.join(names) + ']\n\n'
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text(body + f'end {NS}\n', encoding='utf8', newline='\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true')
    args = parser.parse_args()
    rows = proposal()
    print(f'n={N} nodes={NODES} precision={PREC} denominator=2^{BITS} rows={len(rows)}')
    validate(rows)
    if args.emit:
        emit(rows)


if __name__ == '__main__':
    main()
