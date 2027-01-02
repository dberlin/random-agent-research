"""Propose midpoint caches, then replay the exact 2304-bit interval recurrence.

python -B certificates/angular_middle_states.py [--emit]

Checkpoint N is the state *before* processing T row N. Each test starts
from the preceding cache, not from an unrounded uninterrupted trajectory.
Only independently checked states are written to .lake/angular.
"""
import argparse
from fractions import Fraction as F
import json
from math import comb
import re
from time import perf_counter

from flint import arb as A, arb_poly as Poly, ctx, fmpz as Z

from angular_diagonal import ORDER, moments, proposal
from angular_middle_lattice import OUTPUT, SHIFT, lattice


BITS, RAD_BITS = 120, 82
JET = 2304
UNIT = Z(1) << JET
RADIUS = UNIT >> RAD_BITS
ZERO = (Z(0), Z(0))
PREFIX = 256
STOPS = (*range(2, 33, 2), *range(48, 145, 16), 145)
NS = 'SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion'


def midpoint(p):
    ticks = []
    for x in p.coeffs():
        tick = (x*(1 << BITS)+A(1)/2).floor().unique_fmpz()
        if tick is None:
            raise ArithmeticError('ambiguous midpoint tick')
        ticks.append(tick)
    while ticks and not ticks[-1]:
        ticks.pop()
    return ticks


def propose(fields):
    """Independent Arb path using all 1122 finite input coefficients.
    The x*C multiplication adds one coefficient *after* truncation.
    """
    price, h, c, balance = fields
    L, root = A(7)/2, (A(13)/2).sqrt()
    b = (A(11)/2)/((1-A(1)/46)*root)
    g, table = moments(A(46), L, 30)

    def expand(field, r, v, a):
        out = Poly([])
        for j in range(31-a):
            factor = field[a+j]*comb(a+j, j)*(root/46)**j
            out += table[a+j+r+v][j+v]*factor
        return out

    def advance(p, prev):
        return (p+prev*b).right_shift(1)*(1/L)

    q = d = e = prev_h = prev_c = Poly([])
    states, tail = {}, A(0)
    for a in range(STOPS[-1]):
        u = v = Poly([])
        if a < 32:
            c1 = expand(c, 1, 0, a)
            moving = (c1.left_shift(1)*L-prev_c*b)*root
            u = expand(h, 0, 1, a)*(45*root/46)-prev_h-moving
            if a == 0:
                u += price*g-table[0][0]
            v = expand(c, 0, 1, a)*root-expand(balance, 0, 0, a)+moving*(A(11)/50)
            prev_h, prev_c = expand(h, 1, 0, a), c1
            for p in (u, v):
                tail = tail.max(sum((x.abs_upper() for x in p.coeffs()[PREFIX:]), A(0)))
        q = advance(u, q)
        d = advance(q, d)
        e = advance(v, e)
        if a+1 in STOPS:
            states[a+1] = tuple(map(midpoint, (q, d, e)))
    assert tail < A(2)**-RAD_BITS
    print('max U/V l1 beyond y^255:', tail.upper().str(6))
    return states


# The second path works entirely with integers. A stream is a list of
# (mid, err) with the common infinite tail as its final element.
def fraction(u, v):
    return Z(u)*UNIT//v, Z(1)


def enclose(center, error):
    m, _ = fraction(center.numerator, center.denominator)
    e, _ = fraction(error.numerator, error.denominator)
    return m, abs(e)+2


def mul(x, y):
    a, b = x
    c, d = y
    return a*c >> JET, ((b*(abs(c)+d)+abs(a)*d) >> JET)+2


def times(x, k):
    return x[0]*k, x[1]*k


def by_nat(x, k):
    return x[0]//k, x[1]//k+2


def magnitude(x):
    return abs(x[0])+x[1]


def add(a, b, sign=1):
    out = []
    for j in range(max(len(a), len(b))):
        x, u = a[j] if j < len(a) else a[-1]
        y, v = b[j] if j < len(b) else b[-1]
        out.append((x+sign*y, u+v))
    return out


def scale(stream, weight):
    return [mul(weight, x) for x in stream]


def constants():
    """Read the actual seed numerators of Expansion.starting/root/step."""
    base = OUTPUT.parents[2]
    seeds = (base/'AngularRootSeeds.lean').read_text(encoding='utf8')
    column = (base/'AngularRootColumn.lean').read_text(encoding='utf8')
    err = F(1, 2**200)
    masses = [int(re.search(rf'def mass{j} : ℚ := (\d+) / 2\^200', seeds)[1])*err
              for j in ('₀', '₁')]
    def enclosed(name):
        value = re.search(rf'def {name} : JetBall := enclose \((\d+) / 2\^200\) \(1/2\^200\)', column)
        return enclose(int(value[1])*err, err)
    return masses, enclosed('root'), enclosed('step')


def starting(masses, d, j, first):
    # initial(d,j) is a rational multiple of one mass when j is even,
    # and a rational constant otherwise. The l=1 seed shifts both indices.
    k = F(-(46+d+j), 46) if first else F(1)
    d, j = d+first, j+first
    for i in range(j-2, -1, -2):
        k *= F(46*(i+1), 46+d+i)
    if j % 2:
        return enclose(k*F(46, 45+d), F(0))
    for i in range(d-2, -1, -2):
        k *= F(45+i, 46+i)
    return enclose(k*masses[d % 2], abs(k)/2**200)


def packet(d, j, a, b):
    terms = [a, mul(b, fraction(7, 2))]
    for l in range(PREFIX):
        num = 49*(45+d+l)*(j+l+1)
        den = 184*(l+2)*(l+1)
        terms.append(by_nat(times(terms[l], num), den))
    # Stream.cap, using BOTH first omitted parity terms, before weighting.
    terms[PREFIX:] = [(Z(0), max(magnitude(terms[-2]), magnitude(terms[-1])))]
    return terms


def stream_rows(fields, masses, root, step):
    def tick(c):
        z = (c*(1 << 160)).unique_fmpz()
        assert z is not None
        return fraction(z, 1 << 160)

    price, *polys = fields
    h, c, balance = [[tick(x) for x in row] for row in polys]
    powers = [(UNIT, Z(0))]
    for _ in range(30):
        powers.append(mul(powers[-1], by_nat(root, 46)))

    def column(d):
        return [packet(d, j, starting(masses, d, j, 0), starting(masses, d, j, 1))
                for j in range(32-d)]

    def expand(field, a, source, v):
        total = [ZERO]
        for j in range(31-a):
            weight = mul(field[a+j], times(powers[j], comb(a+j, j)))
            total = add(total, scale(source[j+v], weight))
        return total

    guide = packet(0, 0, fraction(1, 1), fraction(0, 1))
    prev_c = prev_h = [ZERO]
    current = column(0)
    for a in range(32):
        following = column(a+1)
        c1 = expand(c, a, following, 0)
        moving = scale(add(scale([ZERO]+c1, fraction(7, 2)), scale(prev_c, step), -1), root)
        g = scale(guide if a == 0 else [ZERO], tick(price))
        y = scale(expand(h, a, current, 1), mul(fraction(45, 46), root))
        u = add(add(add(g, add(prev_h, y, -1), -1), moving, -1), current[0] if a == 0 else [ZERO], -1)
        v = add(add(scale(expand(c, a, current, 1), root), expand(balance, a, current, 0), -1),
                scale(moving, fraction(22, 100)))
        yield u, v
        prev_h, prev_c = expand(h, a, following, 0), c1
        current = following
    for _ in range(32, STOPS[-1]):
        yield [ZERO], [ZERO]


def advance(p, prev, step):
    p_drop = p[1:] or p
    prev_drop = prev[1:] or prev
    return [by_nat(times(x, 2), 7) for x in add(p_drop, scale(prev_drop, step))]


def dyadic(row):
    return [(x << (JET-BITS), RADIUS) for x in row]+[(Z(0), RADIUS)]


def loss(s, target, a):
    # Stream.accumulate consumes the longer prefix, then charges 1123
    # copies of the tail (even after consuming some of the 1123 slots).
    w = target.ncols() if a < target.nrows() else 0
    total = 1123*magnitude(s[-1])
    for j in range(max(w, len(s)-1)):
        mid, err = s[j] if j < len(s) else s[-1]
        tick = target[a, j] if j < w else 0
        total += abs(mid-(tick << (JET-SHIFT)))+err
    return total


def verify(fields, states):
    masses, root, step = constants()
    d_target, e_target, *_ = lattice()
    q = d = e = [ZERO]
    start = 0
    totals = [Z(0), Z(0)]
    bounds = []
    head = tail = source_cap = Z(0)
    def ceil(x):
        return max(1, int((x*10**12+UNIT-1)//UNIT))
    for a, (u, v) in enumerate(stream_rows(fields, masses, root, step)):
        source_cap = max(source_cap, magnitude(u[-1]), magnitude(v[-1]))
        q = advance(u, q, step)
        d = advance(q, d, step)
        e = advance(v, e, step)
        totals[0] += loss(d, d_target, a)
        totals[1] += loss(e, e_target, a)
        if a+1 not in states:
            continue
        outer = tuple(map(dyadic, states[a+1]))
        for i, (o, inner) in enumerate(zip(outer, (q, d, e), strict=True)):
            residual = add(inner, o, -1)
            for j, (center, width) in enumerate(residual):
                # The residual contains inner.err + outer.err. Subtract
                # the latter before comparing with the outer radius.
                need = abs(center)+width-RADIUS
                assert need <= RADIUS, (a, i, j, need/RADIUS)
                if j < len(o)-1:
                    head = max(head, need)
                else:
                    tail = max(tail, need)
        bounds.append((start, a+1, *map(ceil, totals)))
        start, totals = a+1, [Z(0), Z(0)]
        if a == 144:
            for stream in (q, d, e, *outer):
                assert max(map(magnitude, stream))*10**17 <= UNIT
        q, d, e = outer
    assert start == STOPS[-1]
    print('max input cap, checkpoint head/tail need, radius:',
          *(f'{float(A(v)/UNIT):.6g}' for v in (source_cap, head, tail, RADIUS)))
    print('half-open rows; D and E loss ceilings in units 1e-12:')
    for block in bounds:
        print(*block)
    total = [sum(row[i] for row in bounds) for i in (2, 3)]
    assert max(total) <= 800000
    print('total ceilings:', *total)
    return bounds


def emit(states, bounds):
    OUTPUT.mkdir(parents=True, exist_ok=True)
    for stop, rows in states.items():
        streams = []
        for row in rows:
            seq = ',\n     '.join(map(str, row))
            streams.append(f'Stream.dyadic {BITS} {RAD_BITS} [{seq}]')
        value = ',\n   '.join(streams)
        body = f'''module

public import AngularRootCheckpoint

@[expose] public section
namespace {NS}

-- Generated by certificates/angular_middle_states.py --emit.
def state{stop} : Stream × Stream × Stream :=
  ({value})

end {NS}
'''
        (OUTPUT/f'State{stop}.lean').write_text(body, encoding='utf8', newline='\n')
    (OUTPUT.parent/'checkpoint-costs.json').write_text(json.dumps(bounds)+'\n', encoding='utf8', newline='\n')


def main():
    if not __debug__:
        raise RuntimeError('certificate checks require assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true')
    args = parser.parse_args()
    ctx.prec = 256
    t0 = perf_counter()
    assert ORDER == 1122
    fields = proposal()
    states = propose(fields)
    bounds = verify(fields, states)
    if args.emit:
        emit(states, bounds)
    print(f'{len(states)} checkpoints in {perf_counter()-t0:.3f}s')


if __name__ == '__main__':
    main()
