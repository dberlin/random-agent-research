"""Generate the negative-half mass checks from the existing signed slab tables.

python -B certificates/c16/slab_mass.py
"""
import argparse

from certificate import NAMES, emit
from slab_inputs import BASE


def generate(strip):
    prefix = f'C16Proof.Slabs.{strip}'
    imports = ['ExteriorConeSlabMass', *(f'{prefix}.{name}' for name in ('M', 'V', 'G', 'W'))]
    emit(f'{prefix}.Mass', imports, f'.{strip}', f'''theorem massW :
    Mass.error .{strip.lower()} tableM tableV tableG tableW ≤ 0.00001 := by decide +kernel
''', base=BASE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--strip', choices=NAMES)
    args = parser.parse_args()
    for strip in (args.strip,) if args.strip else NAMES:
        generate(strip)


if __name__ == '__main__':
    main()
