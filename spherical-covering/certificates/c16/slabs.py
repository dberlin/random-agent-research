"""Emit signed tau,T Laurent planes for the ordinary and backward nets.

python -B certificates/c16/slabs.py ../.git/covering-build/c16/homogeneous

Tables are JSON arrays [32][10] of signed hexadecimal integers. In a sweep
row k-1 holds b_k (or e_k); otherwise row k holds the kth z mode. The inner
index is the nonnegative radius frequency i. Each block has a common scale
8*2^49; tau is the fast axis. This is a numerical pilot, not a Lean proof.
"""
import argparse
from fractions import Fraction as F
import json
from math import gcd, lcm
from pathlib import Path

import numpy as np

import backward_check as backward
import middle_net as model


NZ, NR, NU, NT = model.ACTIVE
BITS = 128
STRIDE = 2*NU+1
HEIGHT = 2*NT-1
BASE = 1 << BITS
ONES = (BASE**(STRIDE*HEIGHT)-1)//(BASE-1)
BIAS = ONES << 63
I64_MIN = np.iinfo(np.int64).min
TAU = abs(np.arange(1-NU, NU))
TIME = abs(np.arange(1-NT, NT))
MIRROR = np.ix_(TIME, TAU)
SWEEPS = ('bU', 'eU', 'bColumn', 'bAux', 'bM')


def pack(row, i, lanes):
    if not row.any():
        return 0
    active = lanes[:, :2*NU-1, 0]
    active[:] = row.T[MIRROR]
    if i == 0:
        active *= 2
    active[NT-1] *= 2
    active[:, NU-1] *= 2
    active ^= I64_MIN
    return int.from_bytes(lanes, 'little')-BIAS


def check_digits(word, row, i):
    # Decode the serialized signed integer using full-width balanced digits.
    # Each (tau,T) quadrant is then checked directly against the source.
    biased = word+(ONES << (BITS-1))
    raw = biased.to_bytes(STRIDE*HEIGHT*16, 'little')
    digits = np.frombuffer(raw, dtype='<u8').reshape(HEIGHT, STRIDE, 2)
    low = digits[..., 0].view('<i8')
    assert np.array_equal(digits[..., 1], (low < 0).astype(np.uint64)*np.uint64(-1 % (1 << 64))
                          ^ np.uint64(1 << 63))
    assert not low[:, 2*NU-1:].any()
    for j in (1, -1):
        for l in (1, -1):
            quadr = low[NT-1::l, NU-1::j][:NT, :NU].T
            if not np.array_equal(quadr, row*WEIGHTS[i == 0]):
                raise ArithmeticError('Laurent digit mismatch')


WEIGHTS = {is_zero: (1+(np.arange(NU)[:, None] == 0))*(1+(np.arange(NT) == 0))*(1+is_zero)
           for is_zero in (False, True)}


def emit_table(folder, name, data):
    assert data.shape == model.ACTIVE and data.dtype == np.int64
    assert max(-int(data.min()), int(data.max())) < (1 << 60)
    lanes = np.zeros((HEIGHT, STRIDE, 2), dtype='<i8')
    lanes[:, :, 0] = I64_MIN
    table = []
    for row in data:
        words = []
        for i, plane in enumerate(row):
            word = int(hex(pack(plane, i, lanes)), 16)
            check_digits(word, plane, i)
            words.append(word)
        table.append(words)
    payload = json.dumps([[hex(p) for p in row] for row in table], separators=(',', ':'))+'\n'
    (folder/f'{name}.json').write_bytes(payload.encode('ascii'))
    sizes = [p.bit_length() for row in table for p in row]
    return table, dict(max_bits=max(sizes), nonzero=sum(bool(n) for n in sizes), bytes=len(payload))


# Output has a one-step halo on both sides. Multiply only by nonnegative
# shifts, centering the result at (12,16) rather than the input's (11,15).
OUT_ONES = (BASE**(STRIDE*(HEIGHT+2))-1)//(BASE-1)
OUT_BIAS = OUT_ONES << (BITS-1)
TAU_OP = ((162 << BITS)-1-(1 << (2*BITS))) << (STRIDE*BITS)
TIME_OP = ((2 << (STRIDE*BITS))+1+(1 << (2*STRIDE*BITS))) << BITS


def absolute(p):
    x = p+OUT_BIAS
    signs = (OUT_BIAS & ~x) >> (BITS-1)
    return ((x ^ ((signs << BITS)-signs))+signs-OUT_BIAS) % (BASE-1)


def cleared(strip, c, b, order):
    # Separate nonnegative radius stencil: mode zero has two neighbours of
    # equal value. The ordinary Laurent coefficients already contain all
    # multiplicity factors. No Chebyshev half-weights enter this stencil.
    a, h = 2*(strip.r0+strip.r1), strip.r1-strip.r0
    g = gcd(a, h, 4000)
    a, h, d = a//g, h//g, 4000//g
    common = 11*lcm(d*164, d*d//2)
    def radius(v):
        s = [v[1], *v, 0, 0]
        return [a*s[t+1]+h*(s[t]+s[t+2]) for t in range(len(v)+1)]
    total = F(0)
    assert not any(b[-1])
    for k in range(1, NZ):
        bk2 = b[k+1] if k+1 < NZ else [0]*NR
        nxt = b[k]
        p = radius([11*(x-y+z)+4*t for x, y, z, t in zip(b[k-1], c[k], bk2, nxt)])
        q = radius(radius(nxt))
        cost = 0
        for i, coeff in enumerate(q):
            u = p[i] if i < len(p) else 0
            v = coeff-(d*d*nxt[i] if i < NR else 0)
            residual = (common//(11*d*164))*TAU_OP*u-(2*common//(11*d*d))*TIME_OP*v
            cost += (1 if i == 0 else 2)*absolute(residual)
        scale = {1: F(4*k*k, 11), 2: F(8*k*k*(k*k-1), 363), 3: F(16*k*k, 121)}[order]
        total += scale*cost
    return total/(8*common*F(strip.r0*40, 1000*41))


def generate(index, folder, bank, source):
    strip = model.STRIPS[index]
    sweeps, values = backward.witnesses(index, source, bank)
    A, J, V, M, W, D = values
    L, *_ = model.field_rows(strip, source)
    G = model.contract({(0, 0): L}, bank, '', 0).compact()
    assert np.array_equal(M.p, sweeps[4].c)
    fields = {'U': sweeps[0].c, 'Column': sweeps[2].c, 'Auxiliary': sweeps[3].c, 'M': M.p,
              **{key: sweep.b for key, sweep in zip(SWEEPS, sweeps)},
              'V': V.p, 'W': W.p, 'G': G.p, 'A': A.p, 'J': J.p, 'D': D.p}
    folder.mkdir(parents=True, exist_ok=True)
    tables, stats = {}, {}
    for key, data in fields.items():
        words, stats[key] = emit_table(folder, key, data)
        if key in SWEEPS or key in ('U', 'Column', 'Auxiliary', 'M'):
            tables[key] = words
    # Independently compare the 2D radius-stencil result against the 3D
    # Kronecker replay, including its proven lane-size guard.
    layout = backward.Layout(False)
    for name, sweep, key, order in zip(SWEEPS, sweeps, ('U', 'bU', 'Column', 'Auxiliary', 'M'), (2, 3, 1, 1, 1)):
        c = tables[key]
        if name == 'eU':
            c = [[2*x for x in row] for row in c]
        cost = cleared(strip, c, tables[name], order)
        reference, _, bits, _ = backward.cleared(strip, sweep, order, layout)
        if cost != reference:
            raise ArithmeticError(f'{name} 2D/3D disagreement: {cost} != {reference}')
        stats[name].update(charge_ticks=str(cost), lane_bound_bits=bits)
    print(folder.name, 'all 5 costs matched, max bits', max(x['max_bits'] for x in stats.values()),
          'nonzero', sum(x['nonzero'] for x in stats.values()), 'bytes', sum(x['bytes'] for x in stats.values()))
    return stats


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--lib', type=Path)
    args = parser.parse_args()
    model.load(args.lib or model.build(args.folder))
    bank = model.read_bank(args.folder)
    source = model.DATA.read_text(encoding='utf8')
    root = args.folder/'slabs'
    meta = dict(format='c16-slabs-v1', scale_bits=52, lane_bits=BITS, stride=STRIDE,
                center=[NU-1, NT-1], shape=[NZ, NR], sweeps=SWEEPS, strips={})
    for index, name in enumerate(('first', 'second', 'third')):
        meta['strips'][name] = generate(index, root/name, bank, source)
    (root/'index.json').write_text(json.dumps(meta, indent=2)+'\n', encoding='ascii')


if __name__ == '__main__':
    main()
