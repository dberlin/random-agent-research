"""Exact input ticks for Cone.Contraction.FieldApprox.entry.

Use --generate to emit C16Proof.Fields, or --strip 1 --lean for a pilot on
L and one shifted auxiliary column. The kernel verifies every packed word,
budget and both charges against the untruncated binary64 source.
"""
import argparse
from fractions import Fraction as F
from itertools import groupby
from typing import NamedTuple

import numpy as np

from certificate import NAMES, emit
from contract_check import DATA, NF, NR, STRIPS, UNIT, Poly, fields, ticks


BASE = 'SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.Fields'
PACKAGE = 'C16Proof.Fields'
SEEDS = ('L', 'negOne', 'negB', 'one', 'radius')
COLUMNS = ('hQ', 'hY', 'cQ', 'cY', 'bQ')


class Approx(NamedTuple):
    rows: list[list[int]]
    norm: F
    error: F


def quantize(poly):
    q, norm, error = ticks(poly.p, poly.d, NR, NF)
    return Approx(q.tolist(), F(int(norm), UNIT), error / UNIT)


def columns(strip, source):
    """Yield ((column, k, radial exponent), exact polynomial) in product order."""
    L, H, C, B = fields(strip, source)
    yield ('L', 0, 0), L
    yield ('negOne', 0, 0), Poly(np.array([[-1]], dtype=object), 1)
    yield ('negB', 0, 0), B[0].scaled(-1)
    a, b = strip.r0 + strip.r1, strip.r1 - strip.r0
    one = Poly(np.array([[1]], dtype=object), 1)
    yield ('one', 0, 0), one
    yield ('radius', 0, 0), one.times(0, a, b, 2000)
    for k, (h, c) in enumerate(zip(H, C, strict=True)):
        neg_b = B[k + 1].scaled(-1) if k < strip.degree else None
        cy = c.plus(neg_b.times(1, 1, 1, 82)) if neg_b is not None else c
        row = [h.scaled(-1), h.times(1, 81, -1, 82).times(0, a, b, 2000),
               c.times(0, a, b, 2000), cy.times(0, a, b, 2000)]
        if neg_b is not None:
            row.append(neg_b)
        for j in range(k + 1):
            for name, poly in zip(COLUMNS, row):
                yield (name, k, j), poly
            if j < k:
                row = [poly.times(0, a, b, 4900) for poly in row]


def selected(strip, source, keys):
    remaining = set(keys)
    for key, poly in columns(strip, source):
        if key in remaining:
            yield key, quantize(poly)
            remaining.remove(key)
            if not remaining:
                return
    raise ValueError(f'not a contraction input for {strip.table}: {sorted(remaining)}')


def cached_row(row):
    # Signed Kronecker substitution, 223 payload bits plus one sign bit.
    word = sum(c * ((1 << (224*(11+j))) + (1 << (224*(11-j)))) for j, c in enumerate(row))
    return f'({2*sum(map(abs, row))}, {hex(word)})'


def lean_entry(index, key, approx):
    name, k, j = key
    ident = name if name in SEEDS else f'{name}_{k}_{j}'
    col = f'.{name}' if name in SEEDS else f'(.{name} {k})'
    s = '.' + NAMES[index].lower()
    valid = '(by trivial)' if name in SEEDS else f'(by change {k} ≤ degree {s}; decide)'
    rows = [line.copy() for line in approx.rows]
    for line in rows:
        while line and not line[-1]:
            line.pop()
    while rows and not rows[-1]:
        rows.pop()
    words = ',\n   '.join(map(cached_row, rows))
    return f'''def ticks{ident} : Ticks := {rows}

def cache{ident} : Cache :=
  ⟨[{words}], {approx.norm}, {approx.error}⟩

theorem same{ident} : cache{ident}.same (entry {s} {col} {j} ticks{ident}) = true := by decide +kernel

theorem ok{ident} : Certified {s} {col} {j} cache{ident}.value :=
  certify {valid} same{ident}
'''


def params(s):
    return f'''{{n : ℕ}} {{K : ℝ}} {{u : ℂ}} (hs : {s}.Covers n K)
    (hu : ‖u‖ = 1) (ht : u+u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ))'''


def seed_body(index):
    s = 'Strip.' + NAMES[index].lower()
    return '\n'.join(f'''def {name} : Field := cache{name}.value

theorem {name}_correct {params(s)} :
    {name}.Correct u (xCoord {s} (Real.sqrt K)) {target} := by
  simpa only [{name}, Column.value, pow_zero, mul_one] using ok{name} hs hu ht
''' for name, target in [('one', '1'), ('radius', '(Real.sqrt K)')])


def chain(proofs):
    result = '.nil'
    for proof in reversed(proofs):
        result = f'(.cons {proof} {result})'
    return result


def row_body(index, name, k):
    ids = [f'{name}_{k}_{j}' for j in range(k+1)]
    values = ', '.join(f'cache{x}.value' for x in ids)
    proofs = chain([f'ok{x}' for x in ids])
    return f'''def row{name}_{k} : ℕ → Field := rowAt [{values}]

theorem rowOK{name}_{k} : RowOK .{NAMES[index].lower()} Column.{name} {k} row{name}_{k} :=
  rowOK {proofs}
'''


def pack_body(index):
    s = 'Strip.' + NAMES[index].lower()
    d = STRIPS[index].degree
    terms = ['cacheL.value', 'cachenegOne.value', 'cachenegB.value']
    proofs = [f'  · simpa only [fields, Column.value, pow_zero, mul_one] using ok{name} hs hu ht'
              for name in SEEDS[:3]]
    for name in COLUMNS:
        size = d if name == 'bQ' else d+1
        rows = [f'row{name}_{k}' for k in range(size)]
        checks = [f'rowOK{name}_{k}' for k in range(size)]
        if name == 'bQ':
            rows.append('(fun _ => FieldApprox.zero)')
            checks.append(f'(terminal {s})')
        table = '[' + ', '.join(rows) + ']'
        terms.append('tableAt ' + table)
        proofs.append(f'  · exact tableOK (s := {s}) (c := Column.{name}) (b := {table})\n'
                      f'      {chain(checks)} hs hu ht')
    fields = ',\n   '.join(terms)
    return f'''open FieldApprox

def fields : FieldPack :=
  ⟨{fields}⟩

theorem correct {params(s)} :
    fields.Correct u (xCoord {s} (Real.sqrt K)) (degree {s}) (C16.L {s} n K)
      (Real.sqrt K) (1/n) (C16.H {s} n K) (C16.C {s} n K) (C16.B {s} n K) := by
  constructor
''' + '\n'.join(proofs)


def generate(index, source):
    tag = NAMES[index]
    prefix = f'{PACKAGE}.{tag}'
    modules = []
    count = 0
    entries = columns(STRIPS[index], source)
    # Product order interleaves the five columns at each homogeneous exponent.
    # Buffer just one degree so that each module contains an entire row.
    for k, group in groupby(entries, lambda item: item[0][1]):
        parts = {}
        for key, poly in group:
            name = 'Seeds' if key[0] in SEEDS else key[0]
            parts.setdefault(name, []).append(lean_entry(index, key, quantize(poly)))
            count += 1
        for name, witnesses in parts.items():
            if name == 'Seeds':
                tail = seed_body(index)
                module = f'{prefix}.Seeds'
            else:
                tail = row_body(index, name, k)
                module = f'{prefix}.{name}{k}'
            emit(module, ['ExteriorConeFieldApproxCache'], f'.{tag}',
                 '\n'.join(['open FieldApprox\n', *witnesses, tail]), base=BASE)
            modules.append(module)
    emit(prefix, ['ExteriorConeColumnChunks', *modules], f'.{tag}', pack_body(index), base=BASE)
    print(prefix, count, 'cached entries in', len(modules), 'modules')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--strip', type=int, choices=(1, 2, 3))
    parser.add_argument('--entry', action='append', nargs=3, metavar=('NAME', 'K', 'J'))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--lean', action='store_true')
    mode.add_argument('--generate', action='store_true')
    args = parser.parse_args()
    source = DATA.read_text(encoding='utf8')
    if args.generate:
        if args.entry:
            parser.error('--generate emits complete strips; use --lean for individual entries')
        for i in (range(3) if args.strip is None else [args.strip-1]):
            generate(i, source)
        if not args.strip:
            emit(PACKAGE, [f'{PACKAGE}.{tag}' for tag in NAMES], '', '', base=BASE)
        return
    if not args.strip:
        parser.error('--strip is required without --generate')
    index = args.strip - 1
    keys = [(name, int(k), int(j)) for name, k, j in args.entry] if args.entry else [
        ('L', 0, 0), ('cY', 1, 1)]
    if args.lean:
        print('import ExteriorConeFieldApproxCache\n')
        print(f'namespace {BASE}.{NAMES[index]}\nopen FieldApprox')
        print('set_option maxRecDepth 8000\nset_option maxHeartbeats 24000000\nset_option Elab.async false')
    for key, approx in selected(STRIPS[index], source, keys):
        if args.lean:
            print(lean_entry(index, key, approx))
        else:
            print(*key, 'norm', approx.norm, 'error', approx.error)
    if args.lean:
        print(f'end {BASE}.{NAMES[index]}')


if __name__ == '__main__':
    main()
