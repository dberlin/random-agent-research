"""Generate the eight kernel price checks for each C16 strip.

python -B certificates/c16/chunk_cache.py
python -B certificates/c16/chunk_cache.py --pilot ../.git/covering-build/c16/homogeneous

One decision per price shares all signed power rows across its lift modes.
There is no second copy of the output words in the generated sources.
"""
import argparse
from fractions import Fraction
from pathlib import Path

from certificate import NAMES, emit


BASE = 'SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.Ordinary'
# Prices field, reference, divided-difference order, upper bound.
CHANNELS = (
    ('U', 'U', 2, '0.001'),
    ('Column', 'Column', 1, '0.00024'),
    ('value', 'Column', 0, '0.00024'),
    ('Auxiliary', 'Auxiliary', 1, None),
    ('M', 'M', 0, '0.00000001'),
    ('D', 'M', 1, '0.000001'),
    ('V', 'V', 0, '0.00000001'),
    ('G', 'G', 0, '0.0000001'),
)


def generate(strip):
    s = '.' + strip.lower()
    fields = f'Fields.{strip}'
    moments = f'Moments.{strip}.moments'
    direct = {'M': (f'{fields}.one', f'{moments}.M'),
              'V': (f'{fields}.radius', f'({moments}.Q 1 0)'),
              'G': (f'{fields}.fields.L', f'{moments}.G')}
    proofs = []
    for name, ref, order, limit in CHANNELS:
        if ref in direct:
            field, moment = direct[ref]
            expr = f'directPrice {order} {field} {moment}'
        else:
            expr = (f'price (degree {s}+1) {order}\n      '
                    f'(Chunk.{ref} {order} (degree {s}) {fields}.fields {moments})')
        bound = limit or f'auxLimit {s}'
        proofs.append(f'''private theorem price{name} :
    {expr} targets.{ref} ≤ {bound} := by decide +kernel
''')
    terms = ', '.join(f'price{name}' for name, *_ in CHANNELS)
    proofs.append(f'''theorem prices : Prices {s} {fields}.fields {fields}.one {fields}.radius
    {moments} targets :=
  ⟨{terms}⟩
''')
    imports = [f'C16Proof.{group}.{strip}' for group in ('Targets', 'Fields', 'Moments')]
    emit(f'C16Proof.Prices.{strip}', imports, f'.{strip}', '\n'.join(proofs), base=BASE)


def pilot(folder, strips):
    """Check exact margins against the signed slab words, without running Lean."""
    from contract_check import Bank, DATA, D1, D2, Products, STRIPS, slab
    from field_approx import columns

    if not __debug__:
        raise RuntimeError('The signed-lane checks require Python assertions')
    bank = Bank(folder)
    source = DATA.read_text(encoding='utf8')
    weights = ([1]*len(D1), D1, D2)
    for strip in strips:
        index = NAMES.index(strip)
        s = STRIPS[index]
        charges = {name: Products(weights[order], 0 if ref in ('M', 'V', 'G') else s.degree+1)
                   for name, ref, order, _ in CHANNELS}
        for (column, k, j), field in columns(s, source):
            if column in ('L', 'negOne', 'negB', 'one', 'radius'):
                outputs, moment = {'L': (('U', 'G'), 'G'), 'negOne': (('U',), 'M'),
                                   'negB': (('Auxiliary',), 'M'), 'one': (('M', 'D'), 'M'),
                                   'radius': (('V',), 'Q1')}[column]
                power = 0
            else:
                outputs = {'hQ': ('U',), 'hY': ('U',), 'cQ': ('Column', 'value'),
                           'cY': ('Auxiliary',), 'bQ': ('Auxiliary',)}[column]
                moment = f'{column[-1]}{k+1}'
                power = k-j+int(column in ('hQ', 'bQ'))
            poly = bank.get(moment, j)
            for name in outputs:
                charges[name].add(power, field, poly)
        for name, ref, _, limit in CHANNELS:
            print(strip, name, end=' ')
            price = charges[name].compare(slab(folder/'slabs'/strip.lower(), ref))
            bound = Fraction(limit or ('0.0002', '0.00025', '0.0008')[index])
            if price > bound:
                raise ArithmeticError(f'{strip} {name}: {price} exceeds {bound}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--strip', choices=NAMES)
    parser.add_argument('--pilot', type=Path, metavar='HOMOGENEOUS')
    args = parser.parse_args()
    strips = (args.strip,) if args.strip else NAMES
    if args.pilot:
        pilot(args.pilot, strips)
    else:
        for strip in strips:
            generate(strip)


if __name__ == '__main__':
    main()
