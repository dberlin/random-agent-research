"""Compare compact signed slabs to the actual integer Bernstein-input heads.

python -B certificates/c16/restrict_check.py ../.git/covering-build/c16/homogeneous/slabs

No floating-point linear algebra: the affine substitution uses a common
integer denominator d^31. Results in ticks round upward at most once.
"""
import argparse
from fractions import Fraction as F
import json
from math import ceil, floor, lcm
from pathlib import Path

import numpy as np

from middle_controls import ROOT, STRIPS
from middle_heads import CONTROL
from middle_net import ACTIVE, DEGREES, S


NZ, NR, NU, NT = ACTIVE
INPUTS = ('A', 'J', 'V', 'M', 'W', 'D')
CHANNELS = 'AJVW'
ENDPOINTS = ((-2, 2), (-2, F(21, 8)), (F(-9, 4), F(13, 4)))


def slab(folder, channel):
    # Decode balanced signed Laurent digits from the nonnegative quadrant,
    # then remove the factors on zero-frequency axes to recover Cheb ticks.
    words = json.loads((folder/f'{channel}.json').read_bytes())
    bias = (((1 << (128*25*31))-1)//((1 << 128)-1)) << 63
    arr = np.empty(ACTIVE, dtype=np.int64)
    for k, row in enumerate(words):
        for i, text in enumerate(row):
            raw = (int(text, 16)+bias).to_bytes(16*25*31, 'little')
            data = np.frombuffer(raw, dtype='<i8').reshape(31, 25, 2)
            assert not data[..., 1].any()
            arr[k, i] = data[15:, 11:23, 0].T ^ np.iinfo(np.int64).min
    for axis in range(1, 4):
        zero = np.moveaxis(arr, axis, 0)[0]
        assert not (zero % 2).any()
        zero //= 2
    return arr


def terminal(root, box, degrees):
    control = (root/'Controls'/box/'Input.lean').read_text(encoding='utf8')
    errors = {}
    for name in ('restriction', 'discard', 'allowance'):
        text = control.split(f'def {name} : Errors :=', 1)[1].lstrip()
        errors[name] = tuple(map(int, CONTROL.match(text).groups()))
    shape = tuple(n+1 for n in degrees)
    heads = np.empty((*shape, 4), dtype=object)
    for i in range(shape[0]):
        source = (root/'Heads'/box/f'Radius{i}.lean').read_text(encoding='utf8')
        for j in range(shape[1]):
            text = source.split(f'def head{i}_{j} : List Control :=', 1)[1].split(']', 1)[0]
            rows = [tuple(map(int, v)) for v in CONTROL.findall(text)]
            heads[i, j] = np.array(rows, dtype=object).reshape(*shape[2:], 4)
    return errors, heads


def affine(a, b):
    # Column k is the standard Cheb series for d^k T_k((B+A u)/d).
    d = lcm(a.denominator, b.denominator)
    A, B = int(a*d), int(b*d)
    mat = np.zeros((NZ, NZ), dtype=object)
    mat[0, 0] = 1
    mat[:2, 1] = B, A
    for k in range(1, NZ-1):
        prev = mat[:, k]
        step = 2*B*prev-d*d*mat[:, k-1]
        step[1:] += A*prev[:-1]
        step[:-1] += A*prev[1:]
        step[1] += A*prev[0]
        mat[:, k+1] = step
    for k in range(NZ):
        mat[:, k] *= d**(NZ-1-k)
    return mat, d**(NZ-1)


def restrict(matrix, raw):
    # Only nonzero (k,R,tau,T) coefficients contribute to the substitution.
    arr = np.zeros((NR*NU*NT, NZ), dtype=object)
    for k, row in enumerate(raw.reshape(NZ, -1)):
        active = np.flatnonzero(row)
        if active.size:
            arr[active, :k+1] += row[active, None].astype(object)*matrix[:k+1, k]
    return arr.reshape(NR, NU, NT, NZ)


def corner_bound(arr):
    # For each axis treat modes 0 and 1 as an affine pair, leaving all
    # higher modes unchanged. A convex mixture of the two endpoint series
    # recovers the original exactly. Apply all four endpoint choices jointly.
    totals = np.zeros((2, 2, 2, 2), dtype=object)
    for free in np.ndindex(2, 2, 2, 2):
        group = arr[tuple(slice(2) if f else slice(2, None) for f in free)]
        for axis, f in enumerate(free):
            if f:
                a, b = np.moveaxis(group, axis, 0)
                group = np.stack((a-b, a+b), axis=axis)
        totals += abs(group).sum(axis=tuple(i for i, f in enumerate(free) if not f), keepdims=True)
    return max(totals.flat)


def seed_limits(source):
    # Bound the actual Laurent source at scale 2^100, without rounding the
    # derivative multiplier up separately for every z frequency.
    meta = json.loads((source/'source.json').read_bytes())
    bounds = {}
    with (source/'source.bin').open('rb') as stream:
        for plane in meta['planes']:
            name = plane['name']
            if name not in ('Q1', 'M', 'Y1'):
                continue
            stream.seek(plane['offset'])
            nt, nz = plane['nt'], plane['nz']
            norms = [0, 0, 0]
            for k in range(-nz, nz+1):
                row = sum(abs(int.from_bytes(stream.read(16), 'little', signed=True))
                          for _ in range(2*nt+1))
                norms[0] += row
                norms[1] += row*4*k*k
                norms[2] += row*8*k*k*(k*k-1)
            bounds[name] = tuple(ceil(F(v, den << meta['scale_bits'])) for v, den in
                                 zip(norms, (1, 11, 363)))
    return bounds


def shift_costs(index, limits):
    R = (F('1.415'), F(2), F('2.45'))[index]
    dh, dc = (F('5e-7'), F('1.2e-6')) if index else (F('4e-7'), F('1e-6'))
    theta = F('.22') if index else F('.33')
    _, _, M2 = limits['M']
    N0, N1, N2 = limits['Q1']
    _, Y1, Y2 = limits['Y1']
    a = dh*(N2+R*Y2)+F('1e-5')*M2+(dc+F('1e-5'))*R*N1
    j = dc*R*(Y1+theta*N0)
    return a, j


def check(index, positive, root, data, limits):
    box = STRIPS[index].capitalize()+('Pos' if positive else 'Neg')
    errors, heads = terminal(root, box, DEGREES[index][positive][1])
    low, high = ENDPOINTS[index]
    if positive:
        low = 0
    else:
        high = 0
    mat, den = affine(F(2*(high-low), 11), F(2*(high+low-1), 11))
    print(f'{box}: denominator {den} ({den.bit_length()} bits)')
    d = restrict(mat, data['D'])
    direct_d = F(abs(d).sum(), den)
    corners_d = F(corner_bound(d), den)
    # A cheaper bound groups only four entries at (tau,x)=(0,0).
    low = d[:2, 0, :2, 0]
    peak = max(abs(low[0, 0]+r*low[1, 0]+t*low[0, 1]+r*t*low[1, 1])
               for r in (-1, 1) for t in (-1, 1))
    four_d = direct_d-F(abs(low).sum()-peak, den)
    assert corners_d <= four_d <= direct_d
    print('D: l1, four, corners', *(float(x/S) for x in (direct_d, four_d, corners_d)))
    a, j = shift_costs(index, limits)
    fees = (S*(a+F('.0021')), S*(j+F('.0021'))+direct_d/200, S*F('.0001'), S*F('.0001'))
    core = tuple(slice(n) for n in heads.shape[:4])
    for pos, key in enumerate(CHANNELS):
        actual = restrict(mat, data['M' if key == 'W' and positive else key])
        actual[core] -= den*heads[..., pos]
        direct = F(abs(actual).sum(), den)
        corner = F(corner_bound(actual), den)
        assert corner <= direct
        total = sum(row[pos] for row in errors.values())
        budget = total-fees[pos]
        # For J, available ticks must cover both upstream J and upstream D/200.
        gain = (direct_d-corners_d)/200 if key == 'J' else 0
        saved = errors['allowance'][pos]-fees[pos]
        print(f'{key}: l1={float(direct/S):.10g}, corners={float(corner/S):.10g}, '
              f'shift saving={float(saved/S):.9g}, '
              f'upstream ticks {floor(budget-direct)} / {floor(budget-corner+gain)}')


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('slabs', type=Path)
    parser.add_argument('--root', type=Path, default=ROOT/'.lake'/'c16'/'C16Proof')
    parser.add_argument('--strip', type=int, choices=(1, 2, 3))
    args = parser.parse_args()
    limits = seed_limits(args.slabs.parent)
    print('Seed bounds, derivative orders 0/1/2:', limits)
    print('Upstream ticks l1/corners; J must include upstream D/200.')
    for i in ([args.strip-1] if args.strip else range(3)):
        data = {key: slab(args.slabs/STRIPS[i], key) for key in INPUTS}
        for positive in (False, True):
            check(i, positive, args.root, data, limits)


if __name__ == '__main__':
    main()
