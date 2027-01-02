"""Emit the integer Chebyshev heads and three intermediate Bernstein nets.

python -B certificates/c16/middle_heads.py ../.git/covering-build/c16/homogeneous

The terminal controls must already exist. They are read, never overwritten.
Unlike middle_net.bernstein, this emitter computes the four operators using
power coefficients of T_j(2u-1). Every terminal signed numerator is compared
to its independently decoded Lean literal before emitting that box.
"""
import argparse
from fractions import Fraction as F
from functools import cache
from math import comb, prod
from pathlib import Path
import re

import numpy as np

import middle_net as model
from middle_controls import ROOT, STRIPS, tuple4, write_module


PACKAGE = 'C16Proof.Heads'
NAMES = ('head', 'afterR', 'afterTau', 'afterT', 'net')
AXES = ('R', 't', 'T', 'x')
CONTROL = re.compile(r'⟨\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*⟩')


@cache
def operator(d):
    # T_{j+1}(2u-1) = (4u-2) T_j(2u-1) - T_{j-1}(2u-1).
    power = np.zeros((d+1, d+1), dtype=object)
    power[0, 0] = 1
    if d:
        power[:2, 1] = (-1, 2)
    for j in range(1, d):
        power[:, j+1] = -2*power[:, j]-power[:, j-1]
        power[1:, j+1] += 4*power[:-1, j]
    # Expand u^k (u + (1-u))^(d-k) without dividing by choose(d,i).
    lift = np.array([[comb(d-k, i-k) if k <= i else 0 for k in range(d+1)]
                     for i in range(d+1)], dtype=object)
    return lift @ power


def heads(index, positive, values):
    head, degrees = model.DEGREES[index][positive]
    result = np.zeros((*[n+1 for n in degrees], 4), dtype=object)
    low, high = (0, (2, F(21, 8), F(13, 4))[index]) if positive else (-model.STRIPS[index].cutoff, 0)
    alpha, beta = F(2*(high-low), 11), F(2*(high+low-1), 11)
    # Signed middle channels; the positive weight is M, the negative one W.
    core = tuple(slice(n+1) for n in head)
    for channel, value in enumerate((*values[:3], values[3 if positive else 4])):
        local = model.restrict(value, alpha, beta)
        result[core+(channel,)] = local.p.transpose(1, 2, 3, 0)[core]
    return result


def decode_slice(path, i, j, shape):
    text = path.read_text(encoding='utf8')
    literal = text.split(f'def slice{i}_{j} : List Control :=', 1)[1].split('theorem', 1)[0].strip()
    rows = [tuple(map(int, c)) for c in CONTROL.findall(literal)]
    if not re.fullmatch(r'\[\s*C(?:\s*,\s*C)*\s*\]', CONTROL.sub('C', literal)):
        raise ValueError(f'Unexpected literal in {path}')
    return np.array(rows, dtype=object).reshape(shape)


def transform(index, positive, values, controls):
    tensors = [heads(index, positive, values)]
    for axis, d in enumerate(model.DEGREES[index][positive][1]):
        step = np.tensordot(operator(d), tensors[-1], axes=(1, axis))
        tensors.append(np.moveaxis(step, 0, axis))
    terminal = tensors.pop()
    for i, j in np.ndindex(terminal.shape[:2]):
        decoded = decode_slice(controls/f'Slice{i}_{j}.lean', i, j, terminal.shape[2:])
        mismatch = decoded != terminal[i, j]
        if mismatch.any():
            k, l, c = np.argwhere(mismatch)[0]
            raise ArithmeticError(f'{controls.name} numerator mismatch at {i,j,k,l}, {"AJVW"[c]}: '
                                  f'{decoded[k,l,c]} != {terminal[i,j,k,l,c]}')
    return tensors


def emit_box(root, index, positive, values):
    box = STRIPS[index].capitalize()+('Pos' if positive else 'Neg')
    target = root/'Heads'/box
    package = f'{PACKAGE}.{box}'
    tensors = transform(index, positive, values, root/'Controls'/box)
    degrees = model.DEGREES[index][positive][1]
    dims = ' '.join(map(str, degrees))
    shape = tensors[0].shape[:4]
    slices = list(np.ndindex(shape[:2]))
    inputs = [f'C16Proof.Controls.{box}']
    for i in range(shape[0]):
        chunks = []
        for name, tensor in zip(NAMES, tensors):
            for j in range(shape[1]):
                rows = ',\n   '.join(tuple4(row) for row in tensor[i, j].reshape(-1, 4))
                chunks.append(f'def {name}{i}_{j} : List Control :=\n  [{rows}]\n')
        write_module(target/f'Radius{i}.lean', ['ExteriorConeIntegerElevation'], box,
                     '\n'.join(chunks))
        inputs.append(f'{package}.Radius{i}')
    nets = []
    for name in NAMES[:-1]:
        cases = '\n'.join(f'  | {i}, {j} => {name}{i}_{j}' for i, j in slices)
        nets.append(f'def {name} : Net {dims} := fun i j =>\n  match i.val, j.val with\n'
                    f'{cases}\n  | _, _ => []\n')
    write_module(target/'Input.lean', inputs, box, '\n'.join(nets))
    checks = []
    stages = list(zip(AXES, NAMES, NAMES[1:]))
    for i, j in slices:
        steps = [f'theorem step{a}{i}_{j} : checkStage .{a} {dims} {src} {dst} {i} {j} = true := by\n'
                 f'  decide +kernel\n' for a, src, dst in stages]
        write_module(target/f'Slice{i}_{j}.lean', [f'{package}.Input'], box, '\n'.join(steps))
        checks.append(f'{package}.Slice{i}_{j}')
    theorems = []
    for a, src, dst in stages:
        proofs = '\n'.join(f'  · exact step{a}{i}_{j}' for i, j in slices)
        theorems.append(f'theorem stage{a} : Stage .{a} {dims} {src} {dst} := by\n'
                        f'  intro i j\n  fin_cases i <;> fin_cases j\n{proofs}\n')
    theorems.append(f'theorem transformed : Transformed {dims} head net :=\n'
                    '  ⟨afterR, afterTau, afterT, stageR, staget, stageT, stagex⟩\n')
    write_module(target.with_suffix('.lean'), checks, box, '\n'.join(theorems))
    print(f'{package}: {4*prod(shape)} matched numerators, {len(checks)+shape[0]+2} modules')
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
    root = args.out/'C16Proof'
    imports, total = [], 0
    for index in range(len(STRIPS)):
        values = model.channels(index, source, bank)
        for positive in (False, True):
            package, count = emit_box(root, index, positive, values)
            imports.append(package)
            total += count
    assert total == 10355
    write_module(root/'Heads.lean', imports)
    emit_output(root)
    print(f'{PACKAGE}: {4*total} matched signed numerators')


def emit_output(root):
    cases = []
    fields = []
    for strip in STRIPS:
        branches = []
        for sign, value in [('Neg', 'false'), ('Pos', 'true')]:
            box = strip.title()+sign
            field = strip+sign
            fields.append(f'  {field} : Middle.Encloses data .{strip} {value} {box}.errors {box}.head')
            branches.append(f'      (Middle.Encloses.output (Enclosures.{field} h) '
                            f'{box}.transformed {box}.checked hs)')
        cases.append(f'  | {strip} =>\n    exact certified.compact hs\n'+'\n'.join(branches))
    body = '''open Cone Cone.SignedControl.Ordinary

structure Enclosures : Prop where
''' + '\n'.join(fields) + '''

theorem Enclosures.compact (h : Enclosures) {s : Strip} {n : ℕ} {K : ℝ}
    (hs : s.Covers n K) : Compact s n K := by
  cases s with
''' + '\n'.join(cases) + '\n'
    write_module(root/'Output.lean', ['C16Proof.Ordinary', 'C16Proof.Heads', 'ExteriorConeMiddleHead'],
                 body=body, namespace='SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z.Ordinary')


if __name__ == '__main__':
    main()
