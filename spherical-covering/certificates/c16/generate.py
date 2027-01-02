"""Produce C16 candidate data (not a proof) with Python 3 and GNU C++ on Linux.

    python3 certificates/c16/generate.py OUT [--strip 1|2|3] [--workers 2]

strip-N.bin concatenates the blocks of strip-N.json. For each total degree d
in order, counts[d] records are sorted by (i,j). Each record occupies 18 bytes:
u8 i, u8 j, signed little-endian i128 a. Its term is
(a/2^115) T_i(R) T_j(tau) T_{d-i-j}(Z), with unhalved constant modes.
An x suffix denotes the partial derivative before diagonal substitution.
"""
import argparse
from ast import literal_eval
from fractions import Fraction
import json
from math import isqrt
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
# Inverse of C16.xCoord: r = (offset + slope * R) / denominator.
RADII = {1: (483, 83, 400), 2: (341, 59, 200), 3: (89, 9, 40)}
GRID, BITS, CUT = 64, 115, 90


def initial_values():
    base = (HERE.parents[1] / 'ExteriorBase.lean').read_text(encoding='utf8')
    den = int(re.search(r'def den : ℤ := (\d+)', base)[1])
    coeff = [literal_eval(re.search(r'def coeff' + index + r' : List ℤ :=\s*(\[.*?\])',
                                    base, re.S)[1]) for index in '₀₁']
    source = (HERE.parents[1] / 'ExteriorC16Substitution.lean').read_text(encoding='utf8')
    root = source.split('def root ', 1)[1].split('def err ', 1)[0]
    lo, hi = sorted(Fraction(int(a), 10**int(b)) for a, b in re.findall(r'(\d+)/10\^(\d+)', root))
    if any(len(row) != 19 for row in coeff):
        raise ValueError('Expected degree-19 Wallis polynomials')
    return (lo+hi)/2, den, coeff


def cosines():
    # cos(k*pi/(2*GRID)), first quadrant. Integer half angles and a guarded
    # Chebyshev recurrence avoid platform trig libraries and π constants.
    unit = 1 << (2*BITS)
    c = 0
    for _ in range(GRID.bit_length()-1):
        c = isqrt(unit * (unit+c) // 2)
    a, b = unit, c
    for _ in range(GRID):
        yield (a + (1 << (BITS-1))) >> BITS
        a, b = b, 2*c*b//unit - a
    yield 0


def build(folder):
    exe = folder / 'generate'
    subprocess.run(['g++', '-std=gnu++17', '-O3', '-fopenmp', '-ffp-contract=off',
                    f'-DNODES={GRID}', f'-DSCALE_BITS={BITS}', f'-DCUT_BITS={CUT}',
                    HERE / 'moments.cpp', '-o', exe], check=True)
    return exe


def emit(exe, folder, strip, *, through, workers):
    midpoint, den, coeff = initial_values()
    base, recurrence = 32 + 8*strip, 40
    radius = RADII[strip]
    axes = {'r': radius, 't': (1, 1, 82), 'T': (1, 1, 2)}
    blocks = []
    meta = dict(format='c16-le18-v1', strip=strip, through=through, grid=GRID,
                scale_bits=BITS, cut_bits=CUT, midpoint=str(midpoint),
                axes=axes, coordinates='(offset + slope * mode) / denominator',
                base_degree=base, recurrence_degree=recurrence, blocks=blocks)
    inputs = [round(midpoint * 2**BITS), den, *coeff[0], *coeff[1], *cosines()]
    params = [*radius, axes['t'][2], base, recurrence, through]
    names = ['M', 'Q1', 'G', 'Y1']
    for m in range(2, through+1):
        names.extend((f'Q{m}', f'Y{m}'))
    path = folder / f'strip-{strip}'
    with subprocess.Popen([exe, *map(str, params)], stdout=subprocess.PIPE,
                          stdin=subprocess.PIPE, env=dict(os.environ, OMP_NUM_THREADS=str(workers))) as proc:
        proc.stdin.write(b''.join(a.to_bytes(16, 'little', signed=True) for a in inputs))
        proc.stdin.close()
        with path.with_suffix('.bin').open('wb') as stream:
            for idx, name in enumerate(names):
                degree = base if idx < 3 else recurrence
                for suffix in ('', 'x'):
                    counts = []
                    for _ in range(degree+1):
                        header = proc.stdout.read(2)
                        count = int.from_bytes(header, 'little')
                        records = proc.stdout.read(18*count)
                        if len(header) != 2 or len(records) != 18*count:
                            raise EOFError('Incomplete coefficient block')
                        stream.write(records)
                        counts.append(count)
                    blocks.append(dict(name=name+suffix, counts=counts))
        if proc.stdout.read(1) or proc.wait():
            raise RuntimeError('Unexpected generator output or exit status')
    path.with_suffix('.json').write_bytes((json.dumps(meta, separators=(',', ':'))+'\n').encode('ascii'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('--strip', type=int, choices=RADII)
    parser.add_argument('--workers', type=int, default=2)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('workers must be positive')
    args.out.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as tmp:
        exe = build(Path(tmp))
        for strip in ([args.strip] if args.strip else RADII):
            emit(exe, args.out, strip, through=4+7*strip, workers=args.workers)


if __name__ == '__main__':
    main()
