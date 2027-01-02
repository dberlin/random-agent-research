"""Integer pilot for Safe on six domains. No sampling or interpolation.

python -B certificates/c16/middle_net.py ../.git/covering-build/c16/homogeneous

All numerical decisions use integer inequalities. Floats are used only for
printing, and to decode the proved binary64 inputs exactly at the start.
Error units are 2^-49. The signed tensors have axis order z,R,tau,T. First
contract the homogeneous ordinary functions; only then take divided differences.
The negative controls apply on x < 0. The positive controls include x = 0,
where Model.weight uses M rather than the negative-side formula.
"""
import argparse
import ctypes as ct
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, prod
from pathlib import Path
import json
import os
import subprocess

import numpy as np

from left import STRIPS, DATA
from middle import coefficients, DEGREES


BITS = 49
S = 1 << BITS
Z, R, U, T = range(4)
SOURCE_Z = 72
NZ, NR, NU, NT = SHAPE = (40, 18, 18, 26)
ACTIVE = (32, 10, 12, 16)
D1 = [ceil(F(4*k*k, 11)) for k in range(SOURCE_Z)]
D2 = [ceil(F(8*k*k*(k*k-1), 363)) for k in range(SOURCE_Z)]
WEIGHT = [max(1, u, v) for u, v in zip(D1, D2)]
LIB = None


def load(path):
    global LIB
    LIB = ct.CDLL(str(path.resolve()))
    ptr = np.ctypeslib.ndpointer(flags='C_CONTIGUOUS')
    LIB.magnitude.argtypes = [ptr, ptr, ct.c_int, ct.c_int]
    LIB.magnitude.restype = None
    LIB.transform.argtypes = [ptr]*3+[ct.c_int]*4
    LIB.contract.argtypes = [ptr]*3+[ct.c_int]*6


def build(folder):
    src = Path(__file__).with_suffix('.cpp')
    if os.name == 'nt':
        cmd = ['zig', 'cc', '-x', 'c', '-std=c11']
        path = folder / 'middle_net.dll'
    else:
        cmd = ['g++', '-fPIC']
        path = folder / 'middle_net.so'
    subprocess.run([*cmd, '-O3', '-shared', str(src), '-o', str(path)], check=True)
    return path


def mass(p, weights=None):
    n = 1 if weights is None else len(p)
    if not p.size:
        return 0
    assert p.dtype == np.int64
    out = np.empty((n, 2), dtype=np.uint64)
    LIB.magnitude(out, np.ascontiguousarray(p), n, p.size//n)
    return sum((int(a)+(int(b)<<64))*(1 if weights is None else weights[i])
               for i, (a, b) in enumerate(out))


def mul_up(a, b):
    return (a*b+S-1)//S


def prod_error(a, ea, b, eb):
    return (a*eb+b*ea+ea*eb+S-1)//S


def add(a, b, sign=1):
    assert max(abs(int(a.min())), int(a.max()))+max(abs(int(b.min())), int(b.max())) < 1 << 63
    return a+b if sign == 1 else a-b


@dataclass
class Matrix:
    data: np.ndarray
    norm: int
    error: int


def matrix(cols, extra=0):
    # Exact column sums, with rounding of each entry charged explicitly.
    v = np.array([[round(x*S) for x in c] for c in cols], dtype=np.int64)
    norm = max(sum(map(abs, c)) for c in cols)
    err = max(sum(abs(x*S-int(y)) for x, y in zip(c, r)) for c, r in zip(cols, v))
    return Matrix(np.ascontiguousarray(v.T), ceil((norm+extra)*S), ceil(err+extra*S))


def matmul(p, axis, m):
    mv = np.ascontiguousarray(np.moveaxis(p, axis, -1))
    assert mv.dtype == np.int64 and mv.shape[-1] == m.data.shape[1]
    out = np.empty((*mv.shape[:-1], m.data.shape[0]), dtype=np.int64)
    if LIB.transform(out, mv, m.data, prod(mv.shape[:-1]), mv.shape[-1], out.shape[-1], BITS):
        raise OverflowError('transform')
    return np.moveaxis(out, -1, axis)


def linear(p, err, axis, m, cap, weights=None, restriction=False):
    # Ideal matrix applied to the input error, quantized matrix applied
    # to exact tick data. Restricting z cannot increase a uniform error.
    cost = err if restriction else mul_up(err, m.norm)
    cost += mul_up(mass(p, weights), m.error)
    out = matmul(p, axis, m)
    count = out.size if weights is None else (out.size//len(out))*sum(weights[:len(out)])
    cost += (count+1)//2
    if out.shape[axis] > cap:
        keep = [slice(None)]*p.ndim
        keep[axis] = slice(cap, None)
        cost += mass(out[tuple(keep)], weights)
        keep[axis] = slice(cap)
        out = out[tuple(keep)].copy()
    return out, cost


def cheb_product(a, b):
    out = [F(0)]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                out[i+j] += u*v*F(1, 2)
                out[abs(i-j)] += u*v*F(1, 2)
    return out


@cache
def mult(n, a, extra=0):
    return matrix([cheb_product([0]*i+[1]+[0]*(n-1-i), a) for i in range(n)], extra)


@cache
def change(n, a, b):
    # Chebyshev basis composed with the affine change a+b*x.
    cols = [[F(1)]+[F(0)]*(n-1), [a, b]+[F(0)]*(n-2)]
    for _ in range(2, n):
        v = cheb_product(cols[-1], [2*a, 2*b])
        cols.append([u-w for u, w in zip(v, cols[-2])])
    return matrix(cols)


@cache
def monomial(n):
    return matrix([[F(comb(2*k, k-i)*(2 if i else 1), 4**k) if i <= k else 0
                    for i in range(n)] for k in range(n)])


def inverse(pair, count):
    # 1/(a+b*x), exact Taylor-to-Chebyshev coefficients and a geometric tail.
    a, b = pair
    out = [F(0)]*count
    for k in range(count):
        for j in range(k//2+1):
            out[k-2*j] += (-b/a)**k/a*F(comb(k, j)*(1 if k == 2*j else 2), 2**k)
    return tuple(out), abs(b/a)**count/(a-abs(b))


@dataclass
class Ball:
    p: np.ndarray
    e: int

    def plus(self, b, sign=1):
        return Ball(add(self.p, b.p, sign), self.e+b.e)

    def times(self, axis, a, weights=None, extra=0):
        return Ball(*linear(self.p, self.e, axis, mult(self.p.shape[axis], a, extra),
                            self.p.shape[axis], weights))

    def scale(self, q):
        return Ball(*linear(self.p[..., None], self.e, -1, mult(1, (q,)), 1)).squeeze()

    def squeeze(self):
        return Ball(self.p[..., 0], self.e)

    def compact(self):
        # Drop only after signed contraction. WEIGHT covers all three uses:
        # ordinary value, first divided difference, second divided difference.
        core = self.p[tuple(slice(n) for n in ACTIVE)].copy()
        return Ball(core, self.e+mass(self.p, WEIGHT)-mass(core, WEIGHT))


def read_bank(folder):
    meta = json.loads((folder/'source.json').read_bytes())
    assert meta['scale_bits'] == 100 and meta['format'] == 'c16-homogeneous-v1'
    data = {}
    with (folder/'source.bin').open('rb') as stream:
        for row in meta['planes']:
            nt, nz = row['nt'], row['nz']
            assert nt < 36 and nz < SOURCE_Z and stream.tell() == row['offset']
            raw = np.frombuffer(stream.read((2*nt+1)*(2*nz+1)*16), dtype='V16').reshape(2*nz+1, -1)
            assert np.array_equal(raw, raw[::-1]) and np.array_equal(raw, raw[:, ::-1])
            p = np.zeros((SOURCE_Z, 36), dtype=np.int64)
            for j, line in enumerate(raw[nz:, nt:]):
                for i, v in enumerate(line):
                    shift = 100-BITS-(i != 0)-(j != 0)
                    p[j, i] = (int.from_bytes(v, 'little', signed=True)+(1 << (shift-1))) >> shift
            err = ((nt+1)*sum(WEIGHT[:nz+1])+1)//2 + mass(p[NZ:], WEIGHT[NZ:])
            data[row['name'], row['j']] = Ball(p[:NZ].copy(), err)
    return data


TAU = (F(1, 82), F(1, 82))
OMT = (F(81, 82), F(-1, 82))
UNIT_T = (F(1, 2), F(1, 2))
RMAX = F('2.45')


def radius(s):
    return F(s.r0+s.r1, 2000), F(s.r1-s.r0, 2000)


def field_rows(s, source):
    co = coefficients(s, source)
    alpha = F(s.y_scale, 82)
    m = change(co.shape[1], alpha-1, alpha)
    rpow = mult(NR, tuple(v/RMAX for v in radius(s)))
    def series(row, last):
        p = np.zeros((NR, len(row[0])), dtype=np.int64)
        # Every co entry is the original binary64 dyadic; scaling by a
        # power of two and rounding to a nearest integer costs <= 1/2 tick.
        p[:len(row)] = np.rint(row*S).astype(np.int64)
        p, e = linear(p, (row.size+1)//2, 1, m, len(row[0]))
        yield Ball(p, e)
        for _ in range(last):
            p, e = linear(p, e, 0, rpow, NR)
            yield Ball(p, e)
    fields = [next(series(co[..., 0], 0))]
    for group in np.split(co[..., 1:], 3, axis=-1):
        fields.append({(k, j): val for k in range(s.degree+1)
                       for j, val in enumerate(series(group[..., k], k))})
    return fields


def plain(bank, degree):
    out = {('P0', 0): bank['M', 0]}
    for n in range(1, degree+1):
        for j in range(n+1):
            p = bank[f'Q{n}', j] if j < n else None
            if j:
                y = bank[f'Y{n}', j-1].times(1, tuple(x*RMAX for x in TAU), WEIGHT)
                p = p.plus(y) if p else y
            out[f'P{n}', j] = p
    return out


def contract(fields, bank, label, degree, offset=1):
    # Keep the T powers separate until the signed sum in each one is done.
    data = np.zeros(SHAPE, dtype=np.int64)
    cost = 0
    for power in range(degree+1):
        f, g = [], []
        for k in range(power, degree+1):
            j = k-power
            u, v = fields[k, j], bank[f'{label}{k+offset}' if label else 'G', j]
            f.append(u.p)
            g.append(v.p)
            cost += prod_error(mass(u.p), u.e, mass(v.p, WEIGHT), v.e)
        nf, ng = f[0].shape[1], g[0].shape[1]
        block = np.empty((NZ, NR, nf+ng-1), dtype=np.int64)
        if LIB.contract(block, np.stack(f), np.stack(g), len(f), NZ, NR, nf, ng, BITS):
            raise OverflowError('contraction')
        cost += (sum(WEIGHT[:NZ])*NR*(nf+ng-1)+1)//2 + mass(block[..., NU:], WEIGHT)
        data[..., power] = block[..., :NU]
    if not degree:
        return Ball(data, cost)
    return Ball(*linear(data, cost, T, monomial(NT), NT, WEIGHT))


def embed(v):
    p = np.zeros(SHAPE, dtype=np.int64)
    p[:, 0, :, 0] = v.p[:, :NU]
    return Ball(p, v.e+mass(v.p[:, NU:], WEIGHT))


def backward(s, row, second=False):
    # A=(a-.5)/2.75. Form 2*A products on the 3D coefficients, never
    # on a tensor containing x. Intermediate truncation and rounding errors
    # perturb the *source* coefficient of this Clenshaw step, not the next.
    r = radius(s)
    inv, er = inverse(r, 22)
    speed = tuple((r[i] if i < 2 else 0)-v for i, v in enumerate(inv))
    den, et = inverse(OMT, 11)
    def step(b):
        p = Ball(b, 0).times(0, speed, extra=er).times(1, den, extra=et)
        p = p.times(2, (F(4, 11), F(4, 11)))
        return p.plus(Ball(b, 0).scale(F(-4, 11)))
    def sweep(c, weights):
        out = np.zeros_like(c)
        cost = 0
        for k in reversed(range(1, len(c))):
            term = step(out[k])
            p = add(c[k], term.p)
            out[k-1] = add(p, out[k+1], -1) if k+1 < len(c) else p
            cost += term.e*weights[k]
        return out, cost
    p, e = sweep(row.p, D2 if second else D1)
    if second:
        p, extra = sweep(add(p, p), D1)
        e += extra
    p[1:] = add(p[1:], p[1:])
    reduced = Ball(p, 0).scale(F(4, 11)**(2 if second else 1))
    return Ball(reduced.p, row.e+e+reduced.e)


def channels(index, source, bank):
    s = STRIPS[index]
    r = radius(s)
    L, H, C, B = field_rows(s, source)
    M, N = embed(bank['M', 0]), embed(bank['Q1', 0])
    V = N.times(R, r)
    G = contract({(0, 0): L}, bank, '', 0)
    hq = contract(H, bank, 'Q', s.degree)
    hy = contract(H, bank, 'Y', s.degree)
    price = G.plus(M, -1).plus(hq.times(T, UNIT_T, WEIGHT), -1)
    price = price.plus(hy.times(U, OMT, WEIGHT).times(R, r, WEIGHT))
    column = contract(C, bank, 'Q', s.degree).times(R, r, WEIGHT)
    aux = contract(C, bank, 'Y', s.degree).times(R, r, WEIGHT)
    aux = aux.plus(contract(B, plain(bank, s.degree), 'P', s.degree, 0), -1)
    price, column, aux, M, V, G = (v.compact() for v in (price, column, aux, M, V, G))
    print('ordinary errors', [v.e/S for v in (price, column, aux, M)])
    A = backward(s, price, True).plus(backward(s, column), -1)
    J = backward(s, aux).plus(column.scale(F('.33') if not index else F('.22')))
    D = backward(s, M)
    print('backward errors', [v.e/S for v in (A, J, D)])
    one = np.zeros(ACTIVE, dtype=np.int64)
    one[0, 0, 0, 0] = S
    base = Ball(one, 0)
    den, et = inverse(OMT, 11)
    excess = base.times(R, r).times(R, r).plus(base, -1).times(U, den, extra=et)
    excess = excess.plus(V.times(R, r).times(Z, (F(1, 2), F(11, 4))), -1).times(R, r)
    W = M.plus(G.plus(M.scale(F('1.01')), -1).plus(excess.scale(s.beta)).scale(s.ap))
    return A, J, V, M, W, D


def restrict(p, scale, shift):
    return Ball(*linear(p.p, p.e, Z, change(len(p.p), shift, scale), len(p.p), restriction=True))


def bernstein(p, head, degree):
    # Exact integer numerators. Axis i of degree d contributes denominator
    # choose(d,i), shared by all four controls.
    p = p.transpose(1, 2, 3, 0)
    core = p[tuple(slice(d+1) for d in head)]
    error = mass(p)-mass(core)
    a = core.astype(object)
    den = np.array([[[[1]]]], dtype=object)
    for axis, (n, d) in enumerate(zip(head, degree)):
        mat = np.array([[sum((-1)**(j-k)*comb(2*j, 2*k)*comb(d-j, i-k)
                             for k in range(min(i, j)+1)) for j in range(n+1)]
                        for i in range(d+1)], dtype=object)
        a = np.moveaxis(np.tensordot(mat, a, axes=(1, axis)), 0, axis)
        dim = [1]*4
        dim[axis] = d+1
        den = den*np.array([comb(d, i) for i in range(d+1)], dtype=object).reshape(dim)
    return a, den, error


def half(index, positive, values, bank):
    """Return the four signed numerator tensors and three error terms each.

    Every denominator is 2^49 times the product of four binomial factors.
    Errors are ticks for restriction, discarded modes and model allowances.
    """
    s = STRIPS[index]
    a, j, v, m, w, d = values
    low, high = (0, (2, F(21, 8), F(13, 4))[index]) if positive else (-s.cutoff, 0)
    def local(p):
        return restrict(p, F(2*(high-low), 11), F(2*(high+low-1), 11))
    # Direct signed perturbations bounded by ordinary Chebyshev derivative
    # norms. The large .005 charge needs the tighter first difference.
    def size(label, weights):
        row = bank[label, 0]
        return mass(row.p, weights)+row.e
    dh, dc = (F('5e-7'), F('1.2e-6')) if index else (F('4e-7'), F('1e-6'))
    da = dh*(size('Q1', D2)+RMAX*size('Y1', D2))+F('1e-5')*size('M', D2)
    da += (dc+F('1e-5'))*RMAX*size('Q1', D1)
    dm = local(d)
    dj = F('.005')*(mass(dm.p)+dm.e) + dc*RMAX*(size('Y1', D1)+F('.33')*size('Q1', [1]*NZ))
    head, degree = DEGREES[index][positive]
    signed, errors = [], []
    for value, charge in ((a, da), (j, dj), (v, 0), (m if positive else w, 0)):
        f = local(value)
        q, den, tail = bernstein(f.p, head, degree)
        allowance = F('.0021' if value is a or value is j else '.0001')
        errors.append((f.e, tail, ceil(charge+allowance*S)))
        signed.append(q)
    A, J, V, W = [(abs(q)+sum(e)*den if upper else q-sum(e)*den)
                  for q, e, upper in zip(signed, errors, (False, True, True, False))]
    pw = A*W
    slack = [A, W, s.av*pw-V*V, s.aj.numerator*pw-s.aj.denominator*J*J]
    unit = S*den
    minima = [min((10**8*y//scale).flat)/10**8 for y, scale in
              zip(slack, (unit, unit, unit*unit, s.aj.denominator*unit*unit))]
    print('positive' if positive else 'negative', 'errors', np.round([sum(e)/S for e in errors], 7),
          'margins', minima)
    if not all(y.min() > 0 for y in slack):
        raise ArithmeticError('Nonpositive control margin')
    return signed, errors


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--lib', type=Path)
    parser.add_argument('--strip', choices=(1, 2, 3), type=int)
    args = parser.parse_args()
    load(args.lib or build(args.folder))
    bank = read_bank(args.folder)
    source = DATA.read_text(encoding='utf8')
    print('Active shape z,R,tau,T:', ACTIVE, 'controls: errors A,J,V,W; slacks A,W,av,aj')
    for i in ([args.strip-1] if args.strip else range(3)):
        print(STRIPS[i].table)
        values = channels(i, source, bank)
        for positive in (False, True):
            half(i, positive, values, bank)


if __name__ == '__main__':
    main()
