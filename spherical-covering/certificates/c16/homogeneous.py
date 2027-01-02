"""Generate and replay the homogeneous C16 source (not a Lean proof).

    python certificates/c16/homogeneous.py OUT
    python certificates/c16/homogeneous.py OUT --check

source.bin stores signed little-endian i128 Laurent numerators, tau fastest,
fully mirrored about both axes. Each source.json plane has byte offset,
nonnegative half-widths nt,nz, and exponent j of R/2.45. At Qn,Yn the
remaining T power is n-1-j. S+1/S = 2*(82*tau-1), Z+1/Z = 2*(z-.5)/2.75.
The seed ODE and midpoint initial errors are diagnostics, not bounds on the
true angular functions. All other row checks are exact on the serialized data.
"""
import argparse
from fractions import Fraction
from math import comb
from pathlib import Path
import json
import os
import struct
import subprocess

import numpy as np

from generate import initial_values


FORMAT = 'c16-homogeneous-v1'
BITS, NT, NZ = 100, 36, 76
UNIT = 1 << BITS
# tau = tnum/DT, w = 2.45*tau = 49*tnum/DU, z = znum/DZ.
DT, DU, DZ = 164, 3280, 8
DEN = DT*DU**2*DZ**2
# Polynomial multiplication grows the signed supports by at most (3,2).
CT, CZ = NT+2, NZ+1
STRIDE, HEIGHT = 2*CT+1, 2*CZ+1
# Exact signed Kronecker lanes. Inputs are i128, DEN < 2^37; absolute
# residual multipliers after clearing denominators sum to < 2^45 (m<=23,
# l1 norms of tau,w,z <= 1/41,.06,3.25). Thus even the sum of magnitudes
# over < 2^14 slots fits strictly below half a 192-bit lane.
WIDTH = 192
MASK = (1 << WIDTH)-1
ONES = ((1 << (WIDTH*STRIDE*HEIGHT))-1)//MASK
BIAS = ONES << (WIDTH-1)
ONE = UNIT << (WIDTH*(CZ*STRIDE+CT))


def initial():
    """Unrounded Laurent rows for the Wallis midpoint polynomials at z=0."""
    mid, den, coeff = initial_values()
    def row(values):
        return [mid*sum(Fraction(v*comb(2*k, k+i), den*DT**k)
                        for k, v in enumerate([den, *values]) if k >= i)
                for i in range(NT)]
    return {'M': row(coeff[0]), 'G': [1]+[0]*(NT-1), 'Q1': row(coeff[1])}


def order():
    yield 'M', 0
    yield 'G', 0
    for n in range(1, 26):
        for j in reversed(range(n)):
            yield f'Q{n}', j
            yield f'Y{n}', j


def build(folder):
    source = Path(__file__).with_suffix('.cpp')
    if os.name == 'nt':
        # The generator is also C11-compatible; no C++ runtime is needed.
        exe = folder / 'generate.exe'
        cmd = ['zig', 'cc', '-x', 'c', '-std=c11']
    else:
        exe = folder / 'generate'
        cmd = ['g++', '-std=gnu++17']
    subprocess.run([*cmd, '-O3', str(source), '-o', str(exe)], check=True)
    return exe


def generate(folder, exe):
    raw = b''.join(round(x*UNIT).to_bytes(16, 'little', signed=True)
                   for row in initial().values() for x in row)
    meta = dict(format=FORMAT, scale_bits=BITS, planes=[])
    with subprocess.Popen([str(exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        proc.stdin.write(raw)
        proc.stdin.close()
        with (folder / 'source.bin').open('wb') as out:
            for name, j in order():
                nt, nz = struct.unpack('<II', proc.stdout.read(8))
                assert nt < NT and nz < NZ
                size = (2*nt+1)*(2*nz+1)*16
                data = proc.stdout.read(size)
                if len(data) != size:
                    raise EOFError(f'Short plane {name},{j}')
                meta['planes'].append(dict(name=name, j=j, nt=nt, nz=nz, offset=out.tell()))
                out.write(data)
        if proc.stdout.read(1) or proc.wait():
            raise RuntimeError('Unexpected source generator output')
    (folder / 'source.json').write_text(json.dumps(meta, indent=2)+'\n', encoding='ascii')


def pack(plane):
    nz, nt = (n//2 for n in plane.shape)
    lanes = np.zeros((HEIGHT, STRIDE, WIDTH//8), dtype=np.uint8)
    lanes[CZ-nz:CZ+nz+1, CT-nt:CT+nt+1, :16] = plane.view(np.uint8).reshape(*plane.shape, 16)
    lanes[..., 15] ^= 128
    return int.from_bytes(lanes, 'little')-(ONES << 127)


def tnum(p):
    return (p << WIDTH)+2*p+(p >> WIDTH)


def znum(p):
    return 11*((p << (WIDTH*STRIDE))+(p >> (WIDTH*STRIDE)))+4*p


def charge(p):
    """Compute sum |coefficient| and the actual z radius without unpacking.

    Bias every lane; for a negative digit, complement and increment the
    whole lane before removing the bias. Reduction modulo B-1 then sums all
    magnitudes without wraparound by the bound at WIDTH.
    """
    if not p:
        return 0, 0
    biased = p+BIAS
    negative = (BIAS & ~biased) >> (WIDTH-1)
    absolute = (biased ^ ((negative << WIDTH)-negative))+negative-BIAS
    degree = (absolute.bit_length()-1)//(WIDTH*STRIDE)-CZ
    assert 0 <= degree <= CZ
    return absolute % MASK, degree


def seed_diagnostics(name, plane, seed, model):
    """Exact defects of the candidate ODE and its prescribed initial row."""
    nz, nt = (n//2 for n in plane.shape)
    # For a mirrored Laurent row, the kth coefficient of 11*f_z is
    # 8*sum_{l>k, l-k odd} l*f_l. Evaluate f(0) at cos(theta)=-2/11.
    at_zero = [Fraction(1), Fraction(-2, 11)]
    for _ in range(2, nz+1):
        at_zero.append(-Fraction(4, 11)*at_zero[-1]-at_zero[-2])
    derivative = np.zeros_like(plane)
    initial_error = sum(abs(x) for x in seed[nt+1:])*2
    for i in range(nt+1):
        col = [int.from_bytes(a, 'little', signed=True) for a in plane[nz:, nt+i]]
        val = col[0]+2*sum(v*h for v, h in zip(col[1:], at_zero[1:]))
        initial_error += (1 if i == 0 else 2)*abs(val/UNIT-seed[i])
        slopes = [0, 0]
        for k in reversed(range(nz)):
            slopes[k%2] += 8*(k+1)*col[k+1]
            value = slopes[k%2].to_bytes(16, 'little', signed=True)
            for a in (nz-k, nz+k):
                derivative[a, nt-i] = derivative[a, nt+i] = value
    b = pack(derivative)
    rhs = DT*model-(0 if name == 'Q1' else tnum(model))
    if name != 'G':
        rhs = znum(rhs)-DT*DZ*ONE
    else:
        rhs = znum(rhs)
    defect = DT*DZ**2*b-tnum(znum(znum(b)))-11*DZ*rhs
    residual = Fraction(charge(defect)[0], 11*DT*DZ**2*UNIT)
    print(f'{name}: midpoint mismatch {float(initial_error):.3g}, ODE defect {float(residual):.3g}')
    return dict(initial=str(initial_error), ode=str(residual))


def y_defect(m, j, q, y, pm):
    # k=m+1. pm represents DU*p[m,j-1]; p[0,0]=M.
    v = DZ*y+znum(q)
    lhs = (DT*v+m*tnum(v))*(DEN//(DT*DZ))
    rhs = (m+1)*49*tnum(pm)*(DEN//DU**2)
    return lhs-rhs-(DEN*ONE if j == 0 else 0)


def q_defect(m, j, q, p0, pm, q0, qm, qmm):
    radial = DT*DZ**2*q-tnum(znum(znum(q)))
    lhs = (DT*radial+m*tnum(radial))*(DEN//(DT**2*DZ**2))
    v = DU*DZ*p0-49*tnum(znum(pm))
    rhs = (DT*v-tnum(v))*(DEN//(DT*DU**2*DZ))
    # tau*(T-u*z)^2 + u^2*(1-tau*z^2) is affine in z.
    rhs += m*tnum((DEN//DT)*q0 + 49**2*(DEN//DU**2)*tnum(qmm)
                  - 98*(DEN//(DT*DU*DZ))*tnum(znum(qm)))
    if j == 0:
        rhs -= (DEN//(DT*DZ))*tnum(znum(ONE))
    if j == 1:
        rhs += 49*(DEN//DU)*tnum(ONE)
    return lhs-rhs


def check(folder):
    meta = json.loads((folder / 'source.json').read_bytes())
    assert meta['format'] == FORMAT and meta['scale_bits'] == BITS
    seeds = initial()
    report = dict(denominator=363*UNIT*DEN, seeds={}, rows={})
    rows = report['rows']
    P, Q = [{}, {}], [{}, {}]
    max_t = max_z = 0
    with (folder / 'source.bin').open('rb') as stream:
        for (name, j), info in zip(order(), meta['planes'], strict=True):
            assert (info['name'], info['j'], info['offset']) == (name, j, stream.tell())
            nt, nz = info['nt'], info['nz']
            assert 0 <= nt < NT and 0 <= nz < NZ
            max_t, max_z = max(nt, max_t), max(nz, max_z)
            shape = 2*nz+1, 2*nt+1
            plane = np.frombuffer(stream.read(prod_size := shape[0]*shape[1]*16), 'V16').reshape(shape)
            assert plane.nbytes == prod_size
            assert np.array_equal(plane, plane[::-1]) and np.array_equal(plane, plane[:, ::-1])
            v = pack(plane)
            if name in seeds:
                report['seeds'][name] = seed_diagnostics(name, plane, seeds[name], v)
            if name == 'M':
                P[0][0] = DU*v
                continue
            if name == 'G':
                continue
            n = int(name[1:])
            m = n-2
            p, q = P[n%2], Q[n%2]
            # Descending j: slots j+1 and above already contain the new row.
            if name[0] == 'Q':
                if m >= 0:
                    residual = q_defect(m, j, v, p.get(j, 0), p.get(j-1, 0),
                                        q.get(j, 0), q.get(j-1, 0), q.get(j-2, 0))
                q[j] = v
                if m < 0:
                    continue
            else:
                residual = y_defect(m, j, q[j], v, p.get(j-1, 0))
                p[j+1] = DU*q.get(j+1, 0)+49*tnum(v)
                if not j:
                    p[0] = DU*q[0]
            mass, k = charge(residual)
            entry = rows.setdefault(name, dict(numerator=0, planes=[]))
            entry['planes'].append(dict(j=j, mass=mass, nz=k))
            entry['numerator'] += mass*(363+33*k*k+k**4)
        if stream.read(1):
            raise ValueError('Extra plane data')
        print(len(meta['planes']), 'planes;', stream.tell()//16, 'lanes; maximum nt,nz', max_t, max_z)
    for kind in 'QY':
        group = [name for name in rows if name.startswith(kind)]
        worst = max(group, key=lambda name: rows[name]['numerator'])
        charge_max = Fraction(rows[worst]['numerator'], report['denominator'])
        print(f'{kind}: {len(group)} rows; max {worst} {float(charge_max):.6g}')
        if charge_max > Fraction(1, 10**14):
            raise ArithmeticError(f'{worst} exceeds 1e-14')
    return report


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument('--check', action='store_true', help='replay an existing source')
    actions.add_argument('--exe', type=Path, help='use a prebuilt generator')
    args = parser.parse_args()
    folder = args.folder.resolve()
    if not args.check:
        folder.mkdir(parents=True, exist_ok=True)
        generate(folder, args.exe.resolve() if args.exe else build(folder))
    report = check(folder)
    if not args.check:
        (folder / 'residuals.json').write_text(json.dumps(report, indent=2)+'\n', encoding='ascii')


if __name__ == '__main__':
    main()
