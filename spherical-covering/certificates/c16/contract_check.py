"""A posteriori exact signed ordinary contractions for the compact C16 slabs.

python -B certificates/c16/contract_check.py ../.git/covering-build/c16/homogeneous --strip 3

Only the two inputs of each product are quantized. The charge for replacing
both is computed from their exact residuals. All convolutions, additions and
power-to-Chebyshev transforms are integer identities, with no rounding. The
compact output is subtracted before any absolute values of the products.
"""
import argparse
import ast
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, gcd
from pathlib import Path
import json
import re

import numpy as np
from flint import fmpz

from left import DATA, SCALE, STRIPS, weights
from middle_net import S
from restrict_check import slab


# Packed axes: half z polynomial, full tau Laurent, tau fastest. Each input
# has a factor 2 from expanding its tau Chebyshev modes to Laurent pairs.
BITS = 44
UNIT = 1 << BITS
NR, NF, NM, NZ = 14, 12, 16, 36
WIDTH = 160
CENTER = NF+NM-2
STRIDE = 2*CENTER+1
MASK = (1 << WIDTH)-1
ONES = ((1 << (WIDTH*STRIDE*NZ))-1)//MASK
BIAS = ONES << (WIDTH-1)
CHANNELS = ('U', 'Column', 'Auxiliary')
D1 = [max(1, ceil(F(4*k*k, 11))) for k in range(72)]
D2 = [max(1, ceil(F(8*k*k*(k*k-1), 363))) for k in range(72)]


class Poly:
    """Exact standard Chebyshev coefficients, common positive denominator."""
    def __init__(self, data, den):
        self.p = data
        self.d = den

    def scaled(self, a, d=1):
        return Poly(self.p*a, self.d*d)

    def plus(self, other):
        g = gcd(self.d, other.d)
        sa, sb = other.d//g, self.d//g
        shape = tuple(max(i, j) for i, j in zip(self.p.shape, other.p.shape))
        p = np.zeros(shape, dtype=object)
        p[tuple(map(slice, self.p.shape))] = self.p*sa
        p[tuple(map(slice, other.p.shape))] += other.p*sb
        return Poly(p, self.d*sa)

    def times(self, axis, a, b, den):
        # Multiply by (a+b*x)/den on a single normalized coordinate.
        q = np.moveaxis(self.p, axis, 0)
        out = np.zeros((len(q)+1, *q.shape[1:]), dtype=object)
        out[:-1] = (2*a)*q
        out[1:] += b*q
        out[1] += b*q[0]
        out[:len(q)-1] += b*q[1:]
        return Poly(np.moveaxis(out, 0, axis), self.d*2*den)

    def norm(self):
        return F(abs(self.p).sum(), self.d)


def fields(strip, source):
    raw = ast.literal_eval(re.search(
        rf'def {strip.table} : List \(List Nat\) :=\s*(\[\[.*?\]\])', source, re.S)[1])
    entries = np.array([[weights(v, 3*strip.degree+4) for v in row] for row in raw], dtype=object)
    # Compose T_i(y_scale*(1+u)/82-1), maintaining denominator 82^i.
    n = entries.shape[1]
    mat = np.zeros((n, n), dtype=object)
    a, b = strip.y_scale-82, strip.y_scale
    mat[0, 0] = 1
    mat[:2, 1] = a, b
    for k in range(1, n-1):
        q = mat[:, k]
        v = 2*a*q-82**2*mat[:, k-1]
        v[1:] += b*q[:-1]
        v[1] += b*q[0]
        v[:-1] += b*q[1:]
        mat[:, k+1] = v
    for k in range(n):
        mat[:, k] *= 82**(n-1-k)
    data = np.moveaxis(entries, 2, 0) @ mat.T
    polys = [Poly(row, SCALE*82**(n-1)) for row in data]
    m = strip.degree+1
    return polys[0], polys[1:m+1], polys[m+1:2*m+1], polys[2*m+1:]


class Bank:
    def __init__(self, folder):
        meta = json.loads((folder/'source.json').read_bytes())
        self.planes = {(p['name'], p['j']): p for p in meta['planes']}
        self.den = 1 << meta['scale_bits']
        self.raw = np.memmap(folder/'source.bin', mode='r', dtype='V16')

    def get(self, name, j=0):
        p = self.planes[name, j]
        nz, nt = p['nz'], p['nt']
        start = p['offset']//16
        size = (2*nz+1)*(2*nt+1)
        raw = self.raw[start:start+size].reshape(2*nz+1, -1)[nz:, nt:]
        assert nz < len(D2)
        data = np.array([[int.from_bytes(v, 'little', signed=True) for v in line]
                         for line in raw], dtype=object)
        data[1:] *= 2
        data[:, 1:] *= 2
        return Poly(data, self.den)


def direct(strip, folder, bank, L):
    # Exact ordinary values independent of T. W alone needs a denominator
    # clearance, by (1-tau) >= 40/41. G is the signed product L*G_seed.
    a, b = strip.r0+strip.r1, strip.r1-strip.r0
    def radius(p):
        return p.times(0, a, b, 2000)
    def seed(name):
        raw = bank.get(name)
        return Poly(raw.p.T[None, ...], raw.d)
    def residual(name, p):
        arr = slab(folder, name)
        assert not arr[..., 1:].any()
        return p.plus(Poly(-arr[..., 0].transpose(1, 2, 0).astype(object), S))
    M = seed('M')
    V = radius(seed('Q1'))
    g = bank.get('G')
    out = np.zeros((len(L.p), L.p.shape[1]+g.p.shape[1]-1, len(g.p)), dtype=object)
    for i, line in enumerate(L.p.T):
        for j, row in enumerate(g.p.T):
            v = line[:, None]*row
            out[:, i+j] += v
            out[:, abs(i-j)] += v
    G = Poly(out, 2*L.d*g.d)
    h, d = strip.beta.numerator, strip.beta.denominator
    xN = radius(radius(V)).times(2, 2, 11, 4)
    base = G.plus(M.scaled(-101, 100)).plus(xN.scaled(-h, d))
    w = residual('W', M.plus(base.scaled(strip.ap))).times(1, 81, -1, 82)
    R = radius(Poly(np.ones((1, 1, 1), dtype=object), 1))
    excess = radius(radius(R)).plus(R.scaled(-1))
    w = w.plus(excess.scaled(strip.ap*h, d))
    errors = {key: residual(key, p).norm() for key, p in (('M', M), ('V', V), ('G', G))}
    errors['W'] = w.norm()*F(41, 40)
    print('direct ordinary errors', {k: float(v) for k, v in errors.items()})
    return errors


def ticks(data, den, rows, cols, order=None):
    # A posteriori error includes *all* omitted modes. Weights depend only
    # on z, which is never convolved and hence stays at its original index.
    q = np.zeros((rows, cols), dtype=np.int64)
    used = data[:rows, :cols]
    q[:len(used), :used.shape[1]] = (used*UNIT+den//2)//den
    delta = data*UNIT
    delta[:rows, :cols] -= q[:len(used), :used.shape[1]].astype(object)*den
    old = abs(q.astype(object)).sum(axis=1)
    err = abs(delta).sum(axis=1)
    if order is not None:
        old = old @ order[:len(old)]
        err = err @ order[:len(err)]
    else:
        old, err = old.sum(), err.sum()
    return q, int(old), F(err, den)


@cache
def row_bias(length):
    return (((1 << (WIDTH*length))-1)//MASK) << 63


def pack(row, stride):
    # Mirrors only tau. Input row order is z by nonnegative tau.
    n = row.shape[1]
    assert max(-int(row.min()), int(row.max())) < (1 << 62)
    lanes = np.zeros((len(row), stride, WIDTH//32), dtype='<u4')
    low = lanes[..., :2].view('<i8')[..., 0]
    low[:, :n-1] = row[:, :0:-1]
    low[:, n-1:2*n-1] = row
    low[:, n-1] *= 2
    low ^= np.iinfo(np.int64).min
    return fmpz(int.from_bytes(lanes, 'little')-row_bias(stride*len(row)))


def charge(word, weights):
    if not word:
        return 0
    # Balanced absolute values, one z band at a time for the final sum.
    biased = int(word)+BIAS
    negative = (BIAS & ~biased) >> (WIDTH-1)
    absolute = (biased ^ ((negative << WIDTH)-negative))+negative-BIAS
    size = WIDTH*STRIDE//8
    data = memoryview(absolute.to_bytes(size*NZ, 'little'))
    return sum(weights[k]*(int.from_bytes(data[k*size:(k+1)*size], 'little') % MASK) for k in range(NZ))


class Products:
    def __init__(self, order, power):
        self.order = order
        self.power = power
        self.rows = [[fmpz(0)]*NR for _ in range(power+1)]
        self.field_error = self.source_error = self.norm = self.mults = 0

    def add(self, p, field, moment):
        fq, fn, fe = ticks(field.p, field.d, NR, NF)
        gq, gn, ge = ticks(moment.p, moment.d, NZ, NM, self.order)
        self.field_error += fe*(gn+ge)
        self.source_error += fn*ge
        self.norm += fn*gn
        if not fn or not gn:
            return
        q = pack(gq, STRIDE)
        for i in range(NR):
            if fq[i].any():
                self.rows[p][i] += pack(fq[i:i+1], 2*NF-1)*q
                self.mults += 1

    def compare(self, reference):
        # T=(1+v)/2. The jth Chebyshev coefficient of T^p is
        # (2 if j else 1) choose(2p,p-j) / 4^p.
        den = 4*UNIT**2*4**self.power
        assert den % (2*S) == 0
        assert not reference[..., self.power+1:].any()
        ref_norm = sum(self.order[k]*abs(row.astype(object)).sum() for k, row in enumerate(reference))
        lane_bound = (self.norm*4*4**self.power + ref_norm*(den//S)).bit_length()+1
        assert lane_bound <= WIDTH
        total = 0
        for j in range(self.power+1):
            factors = [(p, (2 if j else 1)*comb(2*p, p-j)*4**(self.power-p))
                       for p in range(j, self.power+1)]
            for i in range(NR):
                word = sum(self.rows[p][i]*factor for p, factor in factors)
                if i < reference.shape[1] and j < reference.shape[3]:
                    ref = np.zeros((NZ, CENTER+1), dtype=np.int64)
                    ref[:len(reference), :reference.shape[2]] = reference[:, i, :, j]
                    word -= pack(ref, STRIDE)*(den//(2*S))
                total += charge(word, self.order)
        field = self.field_error/UNIT**2
        source = self.source_error/UNIT**2
        residual = F(total, den)
        result = field+source+residual
        print('products', self.mults, 'signed bits', lane_bound, 'field/source/output/total',
              *(f'{float(x):.9g}' for x in (field, source, residual, result)))
        return result


def run(index, bank, folder, source):
    s = STRIPS[index]
    print(s.table)
    L, H, C, B = fields(s, source)
    direct(s, folder, bank, L)
    a, b = s.r0+s.r1, s.r1-s.r0
    U, column, aux = (Products(w, s.degree+1) for w in (D2, D1, D1))
    U.add(0, L, bank.get('G'))
    U.add(0, Poly(np.array([[-1]], dtype=object), 1), bank.get('M'))
    aux.add(0, B[0].scaled(-1), bank.get('M'))
    for k in range(s.degree+1):
        h = H[k]
        c = C[k]
        neg_b = B[k+1].scaled(-1) if k < s.degree else None
        cy = c.plus(neg_b.times(1, 1, 1, 82)) if neg_b is not None else c
        cols = [h.scaled(-1), h.times(1, 81, -1, 82).times(0, a, b, 2000),
                c.times(0, a, b, 2000), cy.times(0, a, b, 2000)]
        if neg_b is not None:
            cols.append(neg_b)
        for j in range(k+1):
            p = k-j
            q, y = bank.get(f'Q{k+1}', j), bank.get(f'Y{k+1}', j)
            U.add(p+1, cols[0], q)
            U.add(p, cols[1], y)
            column.add(p, cols[2], q)
            aux.add(p, cols[3], y)
            if neg_b is not None:
                aux.add(p+1, cols[4], q)
            if j < k:
                cols = [val.times(0, a, b, 4900) for val in cols]
    costs = []
    for name, product in zip(CHANNELS, (U, column, aux)):
        print(name, end=' ')
        costs.append(product.compare(slab(folder, name)))
    print('A and J ordinary charges', float(costs[0]+costs[1]),
          float(costs[2]+costs[1]*F(33 if not index else 22, 100)))


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--strip', type=int, choices=(1, 2, 3))
    args = parser.parse_args()
    bank = Bank(args.folder)
    source = DATA.read_text(encoding='utf8')
    print('R,tau-field,tau-moment,z', NR, NF, NM, NZ, 'bits per block', WIDTH*STRIDE*NZ)
    for index in ([args.strip-1] if args.strip else range(3)):
        run(index, bank, args.folder/'slabs'/('first', 'second', 'third')[index], source)


if __name__ == '__main__':
    main()
