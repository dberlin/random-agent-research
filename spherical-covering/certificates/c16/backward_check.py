"""A posteriori cleared backward checks, retaining the pilot's integer witnesses.

python -B certificates/c16/backward_check.py ../.git/covering-build/c16/homogeneous

Each step is evaluated once in an exact packed Laurent algebra. No reciprocal
expansion or rounded intermediate multiplication enters its residual bound.
The input and terminal tensors come from middle_net without modifying it.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil, gcd, lcm, prod
from pathlib import Path
import sys

import numpy as np

import middle_net as model


NZ, NR, NU, NT = model.ACTIVE
INDICES = np.ix_(*(abs(np.arange(1-n, n)) for n in (NR, NU, NT)))


class Layout:
    def __init__(self, condition):
        # One halo for D, one additional R slot for R². The optional reflected
        # linear factors each require one additional halo slot.
        self.condition = condition
        h = 1+int(condition)
        self.width = 128 if condition else 96
        self.shape = (2*NR+1+2*h, 2*NU-1+2*h, 2*NT+1)
        self.shift_t = self.width
        self.shift_u = self.shift_t*self.shape[2]
        self.shift_r = self.shift_u*self.shape[1]
        self.mask = (1 << self.width)-1
        self.ones = ((1 << (self.width*prod(self.shape)))-1)//self.mask
        self.bias = self.ones << (self.width-1)
        self.lanes = np.zeros((*self.shape, self.width//32), dtype='<u4')
        self.low = self.lanes[..., :2].view('<i8')[..., 0]
        self.low.fill(np.iinfo(np.int64).min)
        self.data = self.low[h+1:-h-1, h:-h, 1:-1]

    def pack(self, row):
        if not row.any():
            return 0
        assert row.dtype == np.int64 and row.shape == (NR, NU, NT)
        assert max(-int(row.min()), int(row.max())) < (1 << 60)
        self.data[:] = row[INDICES]
        # Laurent expansion has a common denominator of 8 per input.
        self.data[NR-1] *= 2
        self.data[:, NU-1] *= 2
        self.data[:, :, NT-1] *= 2
        self.data ^= np.iinfo(np.int64).min
        return int.from_bytes(self.lanes, 'little')-(self.ones << 63)

    def absolute(self, p):
        # Coefficientwise absolute value via a sign-bit mask. A separate input
        # bound in cleared() guarantees that even the total cannot wrap a lane.
        biased = p+self.bias
        negative = (self.bias & ~biased) >> (self.width-1)
        return ((biased ^ ((negative << self.width)-negative))+negative-self.bias) % self.mask


def pair(p, stride):
    # Before each shift there is a zero halo of the required width.
    return (p << stride)+(p >> stride)


@dataclass
class Sweep:
    c: np.ndarray
    b: np.ndarray
    budget: int


def witnesses(index, source, bank):
    sweeps = []
    def capture(frame, event, result):
        if (event == 'return' and frame.f_code.co_name == 'sweep' and
                frame.f_back.f_code is model.backward.__code__ and result is not None):
            # b is subsequently doubled in place; retain its pre-scaling ticks.
            b, budget = result
            sweeps.append(Sweep(frame.f_locals['c'], b.copy(), budget))
    previous = sys.getprofile()
    sys.setprofile(capture)
    try:
        values = model.channels(index, source, bank)
    finally:
        sys.setprofile(previous)
    assert len(sweeps) == 5
    assert np.array_equal(sweeps[1].c, model.add(sweeps[0].b, sweeps[0].b))
    return sweeps, values


def cleared(strip, sweep, order, layout):
    # R = (r0+r1*(v+1/v))/d; 1-tau = (162-u-1/u)/164.
    a, b = strip.r0+strip.r1, strip.r1-strip.r0
    g = gcd(2*a, b, 4000)
    r0, r1, d = 2*a//g, b//g, 4000//g
    common = 11*lcm(d*164, d*d//2)
    assert common % (11*d*164) == 0 and (2*common) % (11*d*d) == 0
    def radius(p):
        return r0*p+r1*pair(p, layout.shift_r)
    # D*(b_k-c_k+b_{k+2}) - E*b_{k+1}, E=(8*(R²-1)*T-4*D)/11.
    def defect(t, next_b):
        p = radius(11*t+4*next_b)
        q = radius(radius(next_b))-d*d*next_b
        return ((common//(11*d*164))*(162*p-pair(p, layout.shift_u))
                -(2*common//(11*d*d))*(2*q+pair(q, layout.shift_t)))
    assert not sweep.b[-1].any()
    # With ||R|| <= 2.45, ||D|| <= 2.45, ||E|| <= 6, even the
    # unsigned expanded residual has norm <= 8*common*(3*3+6)*max_row.
    bound = 8*common*15*max(model.mass(row) for rows in (sweep.b, sweep.c) for row in rows)
    # P=(r0-2*r1*cos(R))*(162+2*cos(U)). Then P*D has a tight
    # lower bound obtained independently on the two axes.
    if layout.condition:
        bound *= (r0+2*r1)*164
    assert bound < 1 << (layout.width-1)
    norm, charge = 0, 0
    bk2 = bk1 = 0
    for k in reversed(range(1, NZ)):
        bk = layout.pack(sweep.b[k-1])
        raw = defect(bk-layout.pack(sweep.c[k])+bk2, bk1)
        if layout.condition:
            reflected = r0*raw-r1*pair(raw, layout.shift_r)
            raw = 162*reflected+pair(reflected, layout.shift_u)
        residual = layout.absolute(raw)
        assert residual <= bound
        norm = max(norm, residual)
        weight = {1: F(4*k*k, 11), 2: F(8*k*k*(k*k-1), 363), 3: F(16*k*k, 121)}[order]
        charge += residual*weight
        bk2, bk1 = bk1, bk
    minimum = F(strip.r0*40, 1000*41)
    if layout.condition:
        minimum = F((r0*r0-4*r1*r1)*(162*162-4), d*164)
    ticks = charge/(8*common*minimum)
    return ticks, common, bound.bit_length()+1, norm.bit_length()+1


def rescaling(index, sweeps, values):
    def reduced(s):
        p = s.b.astype(object)
        p[1:] *= 2
        return p
    _, second, column, aux, m = sweeps
    A, J, _, _, _, D = values
    theta = 33 if index == 0 else 22
    # Compare the actual final signed sum, not independent channel roundoffs.
    for label, actual, expected, denominator in (
            ('A', A, 16*reduced(second)-44*reduced(column), 121),
            ('J', J, 400*reduced(aux)+11*theta*column.c.astype(object), 1100),
            ('D', D, 4*reduced(m), 11)):
        err = abs(denominator*actual.p.astype(object)-expected).sum()
        yield label, F(err, denominator)


def run(index, source, bank, layout):
    strip = model.STRIPS[index]
    print(strip.table)
    sweeps, values = witnesses(index, source, bank)
    errors, budgets = [], []
    for label, sweep, order in zip(('U.b', 'U.e', 'B.b', 'C.b', 'M.b'), sweeps, (2, 3, 1, 1, 1)):
        ticks, common, bits, actual = cleared(strip, sweep, order, layout)
        errors.append(ticks)
        budgets.append(sweep.budget)
        print(f'{label} cleared denominator {common}, bits {bits}/{actual}, '
              f'cost/budget {float(ticks/model.S):.9g} / {sweep.budget/model.S:.9g}, '
              f'spare ticks {sweep.budget-ceil(ticks)}')
    for (name, scale), subset in zip(rescaling(index, sweeps, values), ((0, 1, 2), (3,), (4,))):
        budget = sum(budgets[i] for i in subset)
        cost = scale+sum(errors[i] for i in subset)
        print(f'{name}: rescale ticks {ceil(scale)}, sweep-only spare incl rescale {budget-ceil(cost)}')


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--lib', type=Path)
    parser.add_argument('--strip', choices=(1, 2, 3), type=int)
    parser.add_argument('--condition', action='store_true', help='multiply D and E by reflected factors')
    args = parser.parse_args()
    model.load(args.lib or model.build(args.folder))
    bank = model.read_bank(args.folder)
    source = model.DATA.read_text(encoding='utf8')
    layout = Layout(args.condition)
    print(f'Laurent lanes {layout.shape}, width {layout.width}, bytes per row {layout.lanes.nbytes}')
    for i in ([args.strip-1] if args.strip else range(3)):
        run(i, source, bank, layout)


if __name__ == '__main__':
    main()
