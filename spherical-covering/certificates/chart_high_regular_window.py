"""Window of odd Schläfli panels sharing the checked n=101 stage-21 anchor.

Run `python -I -S -B -X utf8 certificates/chart_high_regular_window.py` to
regenerate the shared window and adjacent single frame. All arithmetic is exact.
"""
from fractions import Fraction as F
from functools import cache
from math import comb, ceil
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import chart_high_anchor as jet
from chart_high_regular import MS, P, RAW, product
from chart_middle_coupled import add, lower, moments, partitions

GROUP = range(45, 57)
ADJACENT = 44
SINGLE = 'ChartHighFrame101I44'
LATE = (range(57, 69), range(69, 81), range(81, 84))
GROUPS = (GROUP, *LATE)
LATE_ORDER = 254
LATE_ROOT = 9
V = F(1, 400)
PRICE = F(1, 500)
TICKS = 10**12
DEGREE = 12


def group(i):
    return next(g for g in GROUPS if i in g)


def window_name(g):
    return f'101I{g.start}To{g.stop-1}'


def scope(g):
    return 'ChartHighWindow'+window_name(g)


def data_name(g):
    return 'ChartHighRegularWindow'+window_name(g)+'Data'


def center(i):
    # Last frame clipped at exteriorCut 101 * 101 / 1000 = 34.34.
    return F(3317, 10000) if i == 83 else F(i, 250)


def width(i):
    return F(17, 10000) if i == 83 else PRICE


def source(i):
    return max(j for j in range(26) if F(97, 80)**j <= 1 + 363*F(i, 250))


def decode(pairs):
    return [(x * jet.COARSE, e * jet.COARSE) for x, e in pairs]


def move(t, c, state, order=jet.J):
    z = (c - jet.center(t)) / jet.radius(jet.center(t))
    if not 0 <= z <= F(27, 100):
        raise ValueError('panel shift outside certified range')
    result = []
    for p, m in jet.rows(jet.center(t), state, order):
        x = e = 0
        for y, f in reversed(p):
            x = y + x*z.numerator//z.denominator
            e = f + e*z.numerator//z.denominator
        e += 2*m >> (28*((order+1)//15))
        if x <= 0:
            raise ValueError('nonpositive proposed mass')
        result.append((x//jet.COARSE, e//jet.COARSE + 4))
    return result


@cache
def trunk(t, j, late=False):
    shared = LATE_ROOT if late else 21
    if t == shared:
        v = [(jet.UNIT * (2*m if j else 1) >> m, 0) for m in jet.DIMENSIONS]
        for k in range(t):
            checkpoint = list(jet.shift(k, v))
            v = decode(checkpoint)
        return checkpoint
    if t < shared:
        raise ValueError('expected a descendant of the shared stage')
    return move(t-1, jet.center(t), decode(trunk(t-1, j, late)), LATE_ORDER if late else jet.J)


@cache
def starts(i, j):
    t = source(i)
    late = i >= LATE[0].start
    return move(t, center(i), decode(trunk(t, j, late)), LATE_ORDER if late else jet.J)


@cache
def anchors(i):
    result = {}
    c = center(i)
    for j in (False, True):
        rows = jet.rows(c, decode(starts(i, j)), jet.D)
        for m, (series, major) in zip(jet.DIMENSIONS, rows, strict=True):
            if m not in MS:
                continue
            for v in ((V, width(i)) if m == 101 else (V,)):
                z = v / jet.radius(c)
                co = [x * z**k // jet.COARSE for k, (x, _) in enumerate(series)]
                e = major*z**(jet.D+1)/(1-z) + sum(r*z**k for k, (_, r) in enumerate(series))
                result[m, j, v] = co, e//jet.COARSE + 4
    return result


def flatten(i):
    # Balance the two logarithmic slopes after removing the shared mass row.
    q, _ = anchors(i)[101, False, V]
    n, _ = anchors(i)[101, True, V]
    lam = -(F(q[1], q[0]) + F(n[1]-101*q[1], n[0]-101*q[0]))/16
    return 449-q[0].bit_length(), F(round(lam*10000), 10000)


@cache
def base(i):
    exponent, slope = flatten(i)
    flat = [comb(8, k)*(1 << exponent)*slope**k for k in range(9)]
    result = {}
    inv = F(1 << 2304, 2*jet.jet.PI)
    for (m, j, v), (xs, e) in anchors(i).items():
        if v != V:
            continue
        weight = flat
        for _ in range((101-m)//2):
            weight = product(weight, [(1-center(i))*inv, -V*inv])
        if j:
            ys, f = anchors(i)[m, False, V]
            xs = [x-m*y for x, y in zip(xs, ys, strict=True)]
            e += m*f
        poly = [x*P/RAW for x in product(weight, xs)]
        radius = sum(abs(x) for x in weight)*(e+2*(1+m*j)*len(xs))*P/RAW
        radius += sum(abs(x) for x in poly[25:])
        result[m, j] = [round(x) for x in poly[:25]], int(radius)+40
    return result


@cache
def table(i):
    return moments(101, center(i), V, base(i), degree=DEGREE)


def estimate(num, den):
    ds, err = den
    d = lower(ds) - err
    if d <= 0:
        raise ValueError('denominator too broad')
    q = F(num[0][0], ds[0])
    res, r = add((1, num), (-q, den))
    # Jets use the midpoint of the rounded box. Round symmetrically about it.
    h = ceil((sum(map(abs, res))+r)*TICKS/d)+4
    k = round(q*TICKS)
    return F(k-h, TICKS), F(k+h, TICKS)


@cache
def bounds(i):
    data = table(i)
    result = {}
    for j in (True, False):
        den = data[101, j, ()]
        x, y, z = (data[101, j, p] for p in ((2, 2), (2, 1, 1), (1, 1, 1, 1)))
        result[j, 'E'] = estimate(add((1, x), (-2, y), (1, z)), den)
        result[j, 'L'] = estimate(add((1, x), (97, y), (-98, z)), den)
        for p in partitions(6):
            result[j, p] = estimate(data[101, j, p], den)
    return result


def emit(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_text(encoding='utf-8') != text:
        path.write_text(text, encoding='utf-8', newline='\n')


def write_bounds(g=GROUP, *, adjacent=False):
    name = SINGLE if adjacent else scope(g)
    indices = [ADJACENT] if adjacent else g
    target = 'ChartHighRegularWindow101I44Data' if adjacent else data_name(g)
    text = f'''module

public import ChartHighRegularWindow

@[expose] public section
namespace SphericalCovering.{name}
open ChartMiddle.Cost ChartHighRegularWindow

-- Generated by certificates/chart_high_regular_window.py.
'''
    for i in indices:
        b = bounds(i)
        def box(key, j):
            l, h = b[j, key]
            return f'⟨{l},{h}⟩'
        def pair(key):
            return f'if j then {box(key, True)} else {box(key, False)}'
        if not adjacent:
            text += f'\nnamespace I{i}'
        text += f'''

def E (j : Bool) : Box := {pair('E')}
def L (j : Bool) : Box := {pair('L')}
def cubes (j : Bool) : Pattern → Box
'''
        for p in partitions(6):
            text += f'  | {list(p)} => {pair(p)}\n'
        text += f'''  | _ => ⟨0,0⟩

def bounds : Bounds := ⟨E,L,cubes⟩
'''
        if not adjacent:
            text += f'\nend I{i}\n'
    emit(jet.PROJECT / f'{target}.lean', text + f'\nend SphericalCovering.{name}\n')


if __name__ == '__main__':
    write_bounds(adjacent=True)
    for g in GROUPS:
        write_bounds(g)
