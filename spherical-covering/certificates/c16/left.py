"""Numeric pilot for ExteriorConeLeftFinish.LeftCheck, not a Lean proof.

Run python certificates/c16/left.py. Only R is subdivided. All comparisons
use integers/rationals; output margins are rounded down. We use 2*M(0) <= 3:
negative_tilt at 0 gives N(0) >= (1-tau)*M(0), so the Wallis product gives
(40/41)^2*M(0)^2 <= pi/2 < 2. The argument u is never sampled.
"""
import ast
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, factorial, floor
from pathlib import Path
import re
from typing import NamedTuple


class Strip(NamedTuple):
    table: str
    degree: int
    cells: int
    r0: int  # thousandths
    r1: int
    y_scale: int
    cutoff: F
    ap: int
    beta: F
    av: int
    aj: F
    hmax: F


STRIPS = (
    Strip('calib', 10, 6, 1000, 1415, 60, 2, 8, F('.65'), 12, F('.14'), F('.85')),
    Strip('wider', 17, 4, 1410, 2000, 60, 2, 8, F('.61'), 25, F('.13'), F('2.5')),
    Strip('reach', 24, 6, 2000, 2450, 70, F('2.25'), 6, F('.55'), 50, F('.13'), F('4.5')),
)
TAU = F(1, 41)
SCALE = 1 << 175
DATA = Path(__file__).resolve().parents[2] / 'ExteriorC16Data.lean'


def weights(block, width):
    """C16.Binary.scaled, including the source's nearest-binary64 rounding."""
    row = []
    for _ in range(width):
        block, literal = divmod(block, 10**20)
        tag, digits = divmod(literal, 10**17)
        den = 10**(tag % 100)
        shift = 228 - (digits*SCALE // den).bit_length()
        mant = ((digits << shift) + den//2) // den
        assert 53 <= shift <= 175 and 2**52 < mant < 2**53
        assert 2*abs((digits << shift) - mant*den) < den
        row.append((-mant if tag >= 100 else mant) << (175-shift))
    assert block == 0
    return row


def controls(s, source):
    """Lift powers to degree D before taking absolute Chebyshev tails.

    A mode contains L, the control rows H,C,B, then H',C'. Common denominator
    2^175 D! makes the power-to-Bernstein transform and differences integral.
    """
    table = ast.literal_eval(re.search(
        rf'def {s.table} : List \(List Nat\) :=\s*(\[\[.*?\]\])', source, re.S)[1])
    D = s.degree
    width = D+1
    lift = [[comb(i, k)*factorial(k)*factorial(D-k) for k in range(i+1)]
            for i in range(width)]
    head = {}
    tail = [0]*(1+3*width+2*D)
    for i, row in enumerate(table):
        for j, block in enumerate(row):
            raw = weights(block, 1+3*width)
            mode = [raw[0]*factorial(D)]
            for start in (1, 1+width, 1+2*width):
                mode.extend(sum(w*raw[start+k] for k, w in enumerate(line)) for line in lift)
            for start in (1, 1+width):
                mode.extend(D*(mode[k+1]-mode[k]) for k in range(start, start+D))
            if i <= 3 and j <= 1:
                head[i, j] = mode
            else:
                for k, x in enumerate(mode):
                    tail[k] += abs(x)
    return head, tail


def enclose(s, cell, head, tail):
    """Enclose each control by eight cubic-in-R, linear-in-tau controls.

    At either end x of a cell of width h, the two adjacent cubic Bernstein
    controls are f(x), f(x) +/- h f'(x)/3. Here x is scaled by the grid size.
    """
    n = s.cells
    scale = 3*n**3*41
    lo, hi = [None]*len(tail), [None]*len(tail)
    for y in (-41, s.y_scale-41):  # yCoord(s,tau)*41 on [0,1/41]
        rows = [[41*a+y*b for a, b in zip(head[i, 0], head[i, 1])] for i in range(4)]
        for side in (0, 1):
            x = 2*(cell+side)-n
            for step in (0, 2-4*side):
                a = 3*n**3
                b = (3*x+step)*n**2
                c = (3*(2*x*x-n*n)+step*4*x)*n
                d = 3*(4*x**3-3*x*n*n)+step*(12*x*x-3*n*n)
                for k, (p, q, r, t) in enumerate(zip(*rows)):
                    value = a*p + b*q + c*r + d*t
                    if lo[k] is None or value < lo[k]:
                        lo[k] = value
                    if hi[k] is None or value > hi[k]:
                        hi[k] = value
    den = scale*SCALE*factorial(s.degree)
    for k, error in enumerate(tail):
        lo[k] = F(lo[k]-scale*error, den)
        hi[k] = F(hi[k]+scale*error, den)
    return lo, hi


def down(x):
    return F(floor(1000*x), 1000)


def up(x):
    return F(ceil(1000*x), 1000)


def check_cell(s, cell, lo, hi):
    first = s == STRIPS[0]
    D = s.degree
    r = F(s.r0, 1000) + F(cell*(s.r1-s.r0), 1000*s.cells)
    R = r + F(s.r1-s.r0, 1000*s.cells)
    A, Amax = r*r-1, (R*R-1)/(1-TAU)
    limit = 1/(s.cutoff*r)
    assert F('.22')*Amax*limit <= F('.78')
    hshift, cshift = (F('4e-7'), F('1e-6')) if first else (F('5e-7'), F('1.2e-6'))
    h, c, b, dh, dc = 1, D+2, 2*D+3, 3*D+4, 4*D+4
    H = [x-hshift for x in lo[h:c]]
    HH = [x+hshift for x in hi[h:c]]
    C = [x-cshift for x in lo[c:b]]
    CC = [x+cshift for x in hi[c:b]]
    V = [x-F('1e-5') for x in C]  # corrected g, ExteriorConeDiagonal.diagonal_bounds
    tilt = [min(0, min(A*v, Amax*v)-x) for v, x in zip(V, HH)]
    d = 0 if first else up(-min(tilt))
    Bm, Bp = down(min(lo[b:dh])), up(max(hi[b:dh]))
    Cm, Cp, Cd = down(min(0, min(C))), up(max(0, max(CC))), up(max(0, max(hi[dc:])))
    L = down(lo[0])
    slope_min = F('-.002') if first else 0
    envelope = (L, min(H)+(F('.001') if first else 0), s.hmax-max(HH),
                min(lo[dh:dc])-slope_min, min(lo[dc:])-slope_min)
    assert min(envelope) > 0 and (not first or min(C) > 0), (s.table, cell, envelope)
    # lambda and mu each range in [0,limit]. Use both ends of this slightly
    # larger rectangle, not just a substitution into terms of unknown sign.
    price = L/3
    base = [v+min(x, (1-TAU)*x) for v, x in zip(V, H)]
    margins = []
    for l, m in product((0, limit), repeat=2):
        W = s.ap*s.beta*r*r + l*(1+s.ap*(price-F('1.01')))
        velocity = 1+Amax*m
        fee = F('.001')*R if first else TAU*d
        offset = l*(price-F('1.00001')-fee)
        plus = l*(F('.09')*R*Cp + R*R*TAU*Cd - Bm + F('.005'))
        minus = l*(Bp+F('.006') if first else Bp-F('.09')*R*Cm+F('.005'))
        a = F('.67') if first else F('.78')-F('.22')*Amax*m
        z = F('.67') if first else F('.78')-F('.22')*A*m
        knot = []
        for k in range(D+1):
            jp = max(a*CC[k], z*CC[k])+plus
            jm = minus if first else max(-a*C[k], -z*C[k])+minus
            knot.append((base[k]+offset, max(0, jp, jm)))
        if first:
            pairs = [(p+m*e, j) for (p, j), e in zip(knot, tilt)]
        else:
            # u min(0,AV-H) >= u sum B_k^D(u) tilt_k. Elevate P,J once
            # so that the oriented cone can be checked per common control.
            pairs = [knot[0]]
            for k, ((p, j), (q, t)) in enumerate(zip(knot, knot[1:]), 1):
                v = F(k, D+1)
                pairs.append((v*(p+l*tilt[k-1])+(1-v)*q, v*j+(1-v)*t))
            pairs.append((knot[-1][0]+l*tilt[-1], knot[-1][1]))
        P = min(p for p, _ in pairs)
        margins.append((P, W, s.av*P*W-velocity**2, min(s.aj*p*W-j*j for p, j in pairs)))
        assert min(margins[-1]) > 0, (s.table, cell, l, m, margins[-1])
    return (L, Bm, Bp, Cm, Cp, Cd, d), envelope, margins, min(C), max(hi[dh:dc])


def show(values):
    return ' '.join(f'{floor(x*10**7)/10**7:.7f}' for x in values)


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required')
    source = DATA.read_text(encoding='utf8')
    for s in STRIPS:
        head, tail = controls(s, source)
        print(s.table, 'R cells:', s.cells, 'witnesses in thousandths: Lfloor Bm Bp Cm Cp Cd d')
        cells = [check_cell(s, i, *enclose(s, i, head, tail)) for i in range(s.cells)]
        for witnesses, *_ in cells:
            print(*(int(x*1000) for x in witnesses))
        print("Lfloor, H lower/upper slack, H'/C' lower slack:",
              show(map(min, zip(*(row[1] for row in cells)))))
        print("C lower, H' upper:", show([min(row[3] for row in cells), up(max(row[4] for row in cells))]))
        print('lambda mu: P W avPW-V^2 ajPW-J^2')
        for label, corner in zip(('00', '01', '10', '11'), zip(*(row[2] for row in cells))):
            print(label, show(map(min, zip(*corner))))


if __name__ == '__main__':
    main()
