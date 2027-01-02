"""Emit terminal Bernstein checks, not a proof that the source computes the controls.

python -B certificates/c16/middle_controls.py ../.git/covering-build/c16/homogeneous

Rows hold signed numerators in A,J,V,W order. Their exact denominator is
2^49 * choose(dR,i) * choose(dt,j) * choose(dT,k) * choose(dx,l). Each
slice fixes (i,j), then lists (k,l) lexicographically. All three independent
error contributions are retained in 2^-49 ticks before summing them.
"""
import argparse
from math import prod
from pathlib import Path

import middle_net as model


ROOT = Path(__file__).resolve().parents[2]
PACKAGE = 'C16Proof.Controls'
NAMESPACE = 'SphericalCovering.AngularLoss.Exterior.C16.Cone.SignedControl.Ordinary'
STRIPS = ('first', 'second', 'third')


def write_module(target, imports, box=None, body='', *, namespace=None):
    text = 'module\n\n' + ''.join(f'public import {name}\n' for name in imports)
    if box:
        namespace = f'{NAMESPACE}.{box}'
    if namespace:
        text += f'''
@[expose] public section
namespace {namespace}
set_option maxRecDepth 8000
set_option maxHeartbeats 24000000
set_option Elab.async false

{body}
end {namespace}
'''
    target.parent.mkdir(parents=True, exist_ok=True)
    data = text.encode('utf8')
    if not target.exists() or target.read_bytes() != data:
        target.write_bytes(data)


def tuple4(values):
    return '⟨' + ', '.join(map(str, values)) + '⟩'


def emit_box(directory, index, positive, signed, errors):
    strip = STRIPS[index]
    box = strip.capitalize()+('Pos' if positive else 'Neg')
    target = directory / box
    package = f'{PACKAGE}.{box}'
    head, degrees = model.DEGREES[index][positive]
    shape = tuple(d+1 for d in degrees)
    assert all(arr.shape == shape for arr in signed)
    dims = ' '.join(map(str, degrees))
    names = ('restriction', 'discard', 'allowance')
    body = f'-- Head degrees R, τ, T, x: {head}. Each error unit is 2^(-{model.BITS}).\n'
    for name, values in zip(names, zip(*errors)):
        body += f'def {name} : Errors := {tuple4(values)}\n'
    sums = tuple(' + '.join(f'{name}.{field}' for name in names) for field in 'AJVW')
    body += f'\ndef errors : Errors :=\n  {tuple4(sums)}\n'
    write_module(target/'Input.lean', ['ExteriorConeSignedControl'], box, body)
    imports, cases, proofs = ['Mathlib.Tactic.FinCases'], [], []
    for i in range(shape[0]):
        for j in range(shape[1]):
            key = f'{i}_{j}'
            rows = zip(*(a[i, j].flat for a in signed))
            controls = ',\n   '.join(tuple4(v) for v in rows)
            body = f'''def slice{key} : List Control :=
  [{controls}]

theorem checked{key} : checkSlice .{strip} errors {dims} {i} {j} slice{key} = true := by
  decide +kernel
'''
            write_module(target/f'Slice{key}.lean', [f'{package}.Input'], box, body)
            imports.append(f'{package}.Slice{key}')
            cases.append(f'  | {i}, {j} => slice{key}')
            proofs.append(f'  · exact checked{key}')
    body = f'def net : Net {dims} := fun i j =>\n  match i.val, j.val with\n'
    body += '\n'.join(cases)+'\n  | _, _ => []\n\n'
    body += f'theorem checked : Net.Checked .{strip} errors net := by\n'
    body += '  intro i j\n  fin_cases i <;> fin_cases j\n'+'\n'.join(proofs)+'\n'
    write_module(directory/f'{box}.lean', imports, box, body)
    print(f'{package}: {prod(shape)} controls in {shape[0]*shape[1]} slices')
    return package, prod(shape)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--lib', type=Path)
    parser.add_argument('--out', type=Path, default=ROOT/'.lake'/'c16')
    args = parser.parse_args()
    model.load(args.lib or model.build(args.folder))
    bank = model.read_bank(args.folder)
    source = model.DATA.read_text(encoding='utf8')
    directory = args.out/'C16Proof'/'Controls'
    total, imports = 0, []
    for index in range(len(STRIPS)):
        values = model.channels(index, source, bank)
        for positive in (False, True):
            signed, errors = model.half(index, positive, values, bank)
            package, count = emit_box(directory, index, positive, signed, errors)
            total += count
            imports.append(package)
    assert total == 10355
    write_module(directory.with_suffix('.lean'), imports)
    print(f'{PACKAGE}: {total} terminal controls')


if __name__ == '__main__':
    main()
