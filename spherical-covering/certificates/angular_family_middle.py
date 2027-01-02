"""Uniform n=46 middle-band divided differences of the signed family rows.

Run python -B certificates/angular_family_middle.py [--emit] after generating
Family46.lean. The lattice coordinates are z=2*K-13, u=r/2.33, y=x/3.5.
Only the two raw divided differences are tabulated; the diagonal corrections
are not part of these polynomials. Error bounds use absolute coefficient
sums on the whole unit box, not point samples or local cell estimates.
"""
import argparse
from math import comb

from flint import arb as A, arb_poly as Poly, ctx

from angular_diagonal import ORDER, moments
from angular_family import N, NODES, NS, OUTPUT, WIDTH
from angular_family_balance import balance_rows
from angular_family_residual import data
from angular_middle import divide

DR, DX, DZ = 76, 100, 11
DEN = 1 << 64
CUT = 176  # First excluded moment power, before the external (x-r) factor.
TARGET = OUTPUT.with_name('Family46Middle.lean')


def norm(p):
    return sum((a.abs_upper() for a in p.coeffs()), A(0))


def weights(h, c, b, radius):
    """The factors already include r^(k-j)'s scale, but not its u power."""
    km1 = Poly([11, 1])*(A(1)/2)
    powers = [(km1*(1/A(N-1)))**j for j in range(WIDTH)]
    for k in range(WIDTH):
        for j in range(k+1):
            w = powers[j]*(comb(k, j)*radius**(k-j))
            yield k, j, w*c[k], w*h[k], w*km1*h[k], w*b[k]


def tail_costs(g, table, price, factors, radius, length, theta):
    """Costs for dropping moment powers CUT..1121 and the analytic tails.

    For (x/L)^l, the order-q divided difference has total normalized
    coefficient mass at most binom(l,q)/L^q for R<=L. With an external x
    the exponent is l+1 and the scale is L. Thus (l+1)^2 suffices for both
    q=1,2 before applying the multipliers below. The analytic jet costs
    at and above ORDER use guide_tail and middle_tail: each of the first
    three channels is <=10^-100 on [-3.5,3.5]. Differentiating (r-x)f
    adds at most two such terms. The mean-value bounds include x=r.
    """
    def cost(p):
        return sum((a.abs_upper()*(i+1)**2 for i, a in enumerate(p.coeffs()[CUT:], CUT)), A(0))

    tail = [[cost(p) for p in row] for row in table]
    d = norm(price)*cost(g)+tail[0][0]
    e = A(0)
    djet, ejet = norm(price)+1, A(0)
    for k, j, c, h, kh, b in factors:
        nc, nh, nkh, nb = map(norm, (c, h, kh, b))
        cx = (length+radius)*nc*tail[k+1][j]
        d += nkh*tail[k+1][j+1]+radius*nh*tail[k+1][j]+cx
        e += nc*tail[k+1][j+1]+nb*tail[k][j]+theta*cx
        djet += nkh+radius*nh+(length+radius+2)*nc
        ejet += nc+nb+theta*(length+radius+2)*nc
    return (d, e), (djet/10**100, ejet/10**100)


def raw(a, g, table, price, factors, radius, length, theta):
    """Coefficient of z^a, with y-polynomials in rows of increasing u power."""
    u = [Poly([]) for _ in range(WIDTH+1)]
    v = [Poly([]) for _ in range(WIDTH+1)]
    u[0] = g*price[a]
    if a == 0:
        u[0] -= table[0][0]
    for k, j, c, h, kh, b in factors:
        if a > NODES+j:
            continue
        i = k-j
        yy, m = table[k+1][j+1], table[k+1][j]
        cc = m*c[a]
        xpart = cc.left_shift(1)*length
        # Preserve r*(c-h)-x*c and theta*(x-r)*c before division.
        u[i] += yy*kh[a]-xpart
        u[i+1] += m*(radius*(c[a]-h[a]))
        v[i] += yy*c[a]-table[k][j]*b[a]+theta*xpart
        v[i+1] -= cc*(theta*radius)
    return u, v


def quotient(rows, order, radius, length):
    # CUT+1 includes the final coefficient created by the external x.
    polys = [Poly([p[i] for p in rows]) for i in range(CUT+1)]
    for _ in range(order):
        polys = divide(polys, radius, length)
    return polys


def tick(a):
    q = (a*DEN+A('0.5')).floor().unique_fmpz()
    if q is None:
        raise ArithmeticError('ambiguous dyadic rounding')
    return int(q), (a-A(q)/DEN).abs_upper()


def project(polys, retained):
    """Charge each omission once. In the retained box also charge radii."""
    if not retained:
        return None, sum(map(norm, polys), A(0)), A(0)
    omitted = rounded = A(0)
    rows = [[] for _ in range(DR+1)]
    for j, p in enumerate(polys):
        if j > DX:
            omitted += norm(p)
            continue
        omitted += sum((x.abs_upper() for x in p.coeffs()[DR+1:]), A(0))
        for i, row in enumerate(rows):
            q, err = tick(p[i])
            row.append(q)
            rounded += err
    return rows, omitted, rounded


def scalar(name, p, analytic):
    ticks, errors = zip(*(tick(p[i]) for i in range(DX+1)))
    tail = sum((x.abs_upper() for x in p.coeffs()[DX+1:]), A(0))
    rounded = sum(errors, A(0))
    certify(name, A('1e-8'), analytic=analytic, tail=tail, rounding=rounded)
    return ticks


def certify(name, limit, **parts):
    total = sum(parts.values(), A(0))
    print(name, *(f'{k}={x.upper().str(13)}' for k, x in parts.items()), 'total='+total.upper().str(13))
    if not total < limit:
        raise ArithmeticError(f'{name} error budget exceeded')


def generate():
    ctx.prec = 240
    if (N, ORDER, WIDTH, NODES) != (46, 1122, 31, 23) or not DX < CUT <= ORDER:
        raise ValueError('unexpected family or moment normalization')
    radius, length, theta = A(233)/100, A(7)/2, A(11)/50
    price, h, c = data()
    factors = list(weights(h, c, balance_rows(), radius))
    g, table = moments(A(N), length, WIDTH-1)
    m, w = table[0][0], table[1][0]
    negative = (A(46)/9-w.left_shift(1)*(6*length))*(A(267)/100)-m
    scalars = {'n': scalar('n', w, A('1e-100')), 'pos': scalar('pos', m, A('1e-100')),
               'neg': scalar('neg', negative, A('58e-100'))}
    tails, jets = tail_costs(g, table, price, factors, radius, length, theta)
    g = g.truncate(CUT)
    table = [[p.truncate(CUT) for p in row] for row in table]
    fields = {'d': [], 'e': []}
    costs = {name: dict(analytic=jets[i], moments=tails[i], high_z=A(0), box=A(0), rounding=A(0))
             for i, name in enumerate(fields)}
    # Degree 22 of each field, at most 30 from w and one from K-1.
    for a in range(NODES+WIDTH):
        u, v = raw(a, g, table, price, factors, radius, length, theta)
        for name, p, order in (('d', u, 2), ('e', v, 1)):
            rows, omitted, rounded = project(quotient(p, order, radius, length), a <= DZ)
            if rows is not None:
                fields[name].append(rows)
            costs[name]['box' if a <= DZ else 'high_z'] += omitted
            costs[name]['rounding'] += rounded
    for name in fields:
        certify(name, A('0.0249'), **costs[name])
    return fields, scalars


def modules(fields, scalars):
    """Split by parameter power. The aggregator preserves the public API."""
    def row(name, xs):
        return f'def {name} : List ℤ :=\n  [' + ',\n   '.join(map(str, xs)) + ']\n\n'

    def module(body, imports='public import AngularRootIntegerMatrix'):
        return f'''module

{imports}

@[expose] public section
namespace {NS}.Mid

-- Generated by certificates/angular_family_middle.py --emit.
-- Powers [z][u][y] in ascending order, scale 2^64. Scalars use [y].
{body}end {NS}.Mid
'''

    imports = []
    scalar_path = TARGET.with_stem(TARGET.stem+'Scalars')
    yield scalar_path, module(''.join(row(name, xs) for name, xs in scalars.items()))
    imports.append(f'public import AngularMiddleProof.{scalar_path.stem}')
    tensors = []
    for name, layers in fields.items():
        names = []
        for a, layer in enumerate(layers):
            key = f'{name}{a}'
            path = TARGET.with_stem(TARGET.stem+key.upper())
            rows = [f'{key}_{i}' for i in range(len(layer))]
            body = ''.join(row(r, xs) for r, xs in zip(rows, layer, strict=True))
            body += f'def {key} : List (List ℤ) :=\n  ['+', '.join(rows)+']\n\n'
            yield path, module(body)
            imports.append(f'public import AngularMiddleProof.{path.stem}')
            names.append(key)
        tensors.append(f'def {name} : List (List (List ℤ)) :=\n  ['+', '.join(names)+']\n\n')
    yield TARGET, module(''.join(tensors), '\n'.join(imports))


def emit(fields, scalars):
    for path, text in modules(fields, scalars):
        path.write_text(text, encoding='utf8', newline='\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true')
    args = parser.parse_args()
    fields, scalars = generate()
    if args.emit:
        emit(fields, scalars)


if __name__ == '__main__':
    main()
