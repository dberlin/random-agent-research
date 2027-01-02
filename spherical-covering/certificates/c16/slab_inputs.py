"""Generate one C16Proof.Slabs module for each signed slab table.

python -B certificates/c16/slab_inputs.py ../.git/covering-build/c16/homogeneous/slabs
"""
import argparse
from ast import literal_eval
from fractions import Fraction
from math import ceil
import json
from pathlib import Path

from certificate import NAMES, emit
from restrict_check import S, slab


BASE = 'SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab.Ordinary'
SWEEPS = ('bU', 'eU', 'bColumn', 'bAux', 'bM')
TABLES = ('U', 'Column', 'Auxiliary', 'M', *SWEEPS, 'V', 'W', 'G', 'A', 'J', 'D')


def table(folder, strip, name):
    source = folder/strip.lower()/f'{name}.json'
    rows = json.loads(source.read_bytes())
    if len(rows) != 32 or any(len(row) != 10 for row in rows):
        raise ValueError(f'Wrong dimensions: {source}')
    count = 31 if name in SWEEPS else 32
    literal = '[\n  '+',\n  '.join('['+', '.join(f'⟨{block}⟩' for block in row)+']'
                                    for row in rows[:count])+']'
    # Parse the actual generated list as signed integer literals, restoring
    # the omitted terminal zero row for comparison against the input table.
    decoded = literal_eval(literal.replace('⟨', '').replace('⟩', ''))
    if name in SWEEPS:
        decoded.append([0]*10)
    if decoded != [[int(block, 16) for block in row] for row in rows]:
        raise ArithmeticError(f'Signed block mismatch: {source}')
    body = f'''def table{name} : Table := {literal}

theorem valid{name} : Table.valid table{name} = true := by decide +kernel
'''
    if name in SWEEPS:
        body += f'\ntheorem size{name} : table{name}.length = 31 := by decide +kernel\n'
    emit(f'C16Proof.Slabs.{strip}.{name}', ['ExteriorConeBandInput'], f'.{strip}', body, base=BASE)
    return count*10


def sweep_costs(strip, stats):
    # The checker returns a weighted sum before division by min R*(1-tau).
    lower = {'First': Fraction(1), 'Second': Fraction(141, 100), 'Third': Fraction(2)}
    unit = lower[strip] * Fraction(40, 41 * 2**49)
    for dst, src, mode in zip(SWEEPS, ('U', 'bU', 'Column', 'Auxiliary', 'M'),
                              ('second', 'correction', 'first', 'first', 'first'), strict=True):
        allowance = Fraction(stats[dst]['charge_ticks']) * unit
        if allowance < 0:
            raise ValueError('Negative residual allowance')
        prefix = f'C16Proof.Slabs.{strip}'
        emit(f'{prefix}.Cost{dst}', ['ExteriorConeBandSweep', f'{prefix}.{src}', f'{prefix}.{dst}'],
             f'.{strip}', f'''theorem cost{dst} :
    Pass.{mode}.cost .{strip.lower()} table{src} table{dst} ≤
      {allowance.numerator}/{allowance.denominator} := by decide +kernel
''', base=BASE)


def finish_costs(folder, strip):
    """Price the three final subtractions after clearing their denominators."""
    def read(name):
        return slab(folder/strip.lower(), name).astype(object)

    def twice(name):
        a = read(name)
        a[1:] *= 2
        return a

    theta = 33 if strip == 'First' else 22
    for key, sources, denominator, expr, ticks in (
        ('A', ('eU', 'bColumn'), 121, 'A tableeU tablebColumn',
         16*twice('eU') - 44*twice('bColumn')),
        ('J', ('bAux', 'Column'), 1100, f'J .{strip.lower()} tablebAux tableColumn',
         400*twice('bAux') + 11*theta*read('Column')),
        ('D', ('bM',), 11, 'D tablebM', 4*twice('bM')),
    ):
        charge = ceil(Fraction(int(abs(denominator*read(key) - ticks).sum()), denominator))
        prefix = f'C16Proof.Slabs.{strip}'
        imports = ['ExteriorConeBandFinish', *(f'{prefix}.{p}' for p in (*sources, key))]
        emit(f'{prefix}.Finish{key}', imports, f'.{strip}', f'''theorem finish{key} :
    Finish.error table{key} (Finish.{expr}) ≤ {charge}/{S} := by decide +kernel
''', base=BASE)
        print(strip, key, 'final sweep residual ticks', charge)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    args = parser.parse_args()
    meta = json.loads((args.folder/'index.json').read_bytes())
    if (meta['format'] != 'c16-slabs-v1' or meta['scale_bits'] != 52 or meta['lane_bits'] != 128
            or meta['stride'] != 25 or meta['center'] != [11, 15] or tuple(meta['sweeps']) != SWEEPS):
        raise ValueError('Incompatible slab encoding')
    for strip in NAMES:
        blocks = sum(table(args.folder, strip, name) for name in TABLES)
        sweep_costs(strip, meta['strips'][strip.lower()])
        finish_costs(args.folder, strip)
        print(f'C16Proof.Slabs.{strip}: {len(TABLES)} tables, {len(SWEEPS)} costs, {blocks} signed blocks matched, '
              f'{len(SWEEPS)} terminal zero rows omitted')


if __name__ == '__main__':
    main()
