"""Emit exact rounded affine substitutions and residual checks for the six heads.

python -B certificates/c16/restriction.py ../.git/covering-build/c16/homogeneous/slabs
"""
import argparse
from fractions import Fraction as F
from math import ceil
from pathlib import Path

import numpy as np

from middle_controls import ROOT, STRIPS, write_module
from restrict_check import CHANNELS, DEGREES, ENDPOINTS, INPUTS, NZ, S, affine, restrict, slab, terminal


Q = 1 << 38
NS = 'SphericalCovering.AngularLoss.Exterior.C16.Cone'


def operator(index, positive):
    low, high = ENDPOINTS[index]
    if positive:
        low = 0
    else:
        high = 0
    m, d = affine(F(2*(high-low), 11), F(2*(high+low-1), 11))
    out = np.array([[round(F(x*Q, d)) for x in row] for row in m], dtype=object)
    if (abs(out*d - m*Q)*2 > d).any():
        raise ArithmeticError('Inexact affine rounding')
    return out


def residual(m, data, head):
    coeff = restrict(m, data)
    if head is not None:
        coeff[tuple(slice(n) for n in head.shape)] -= Q*head
    # Charge every signed coefficient remaining after subtraction, then
    # compensate column rounding by the untransformed mass in each mode.
    numerator = int(abs(coeff).sum()) + (NZ//2)*int(abs(data.astype(object)).sum())
    return ceil(F(numerator, Q))


def emit_tables(root, strip):
    name = strip.title()
    ns = f'{NS}.Slab.Ordinary.{name}'
    prefix = f'C16Proof.Slabs.{name}'
    sweeps = ('bU', 'eU', 'bColumn', 'bAux', 'bM')
    fields = ('U', 'Column', 'Auxiliary', 'M', *sweeps, 'A', 'J', 'D', 'V', 'W', 'G')
    tables = ', '.join('table'+k for k in fields)
    proofs = ', '.join([*('valid'+k for k in fields), *('size'+k for k in sweeps)])
    imports = ['ExteriorConeHalfBudget', *(prefix+'.Cost'+k for k in sweeps),
               *(prefix+'.Finish'+k for k in 'AJD'), *(prefix+'.'+k for k in 'VWG')]
    write_module(root/'Slabs'/f'{name}.lean', imports, namespace=ns, body=f'''def tables : SweepTables :=
  ⟨{tables}⟩

theorem valid : Valid tables :=
  ⟨{proofs}⟩

theorem prices : Middle.SweepLimit .{strip} tables := by
  have hl : 0 ≤ SweepPrice.lower .{strip} := by decide +kernel
  constructor
  · exact (add_le_add (div_le_div_of_nonneg_right
      (add_le_add (add_le_add costbU costeU) costbColumn) hl) finishA).trans (by decide +kernel)
  · exact (add_le_add (div_le_div_of_nonneg_right costbAux hl) finishJ).trans (by decide +kernel)
  · exact (add_le_add (div_le_div_of_nonneg_right costbM hl) finishD).trans (by decide +kernel)
''')


def emit_box(root, index, positive, tables):
    strip = STRIPS[index]
    box = strip.title()+('Pos' if positive else 'Neg')
    ns = f'{NS}.Middle.Restriction.{box}'
    target = root/'Restriction'/box
    package = f'C16Proof.Restriction.{box}'
    degrees = DEGREES[index][positive][1]
    errors, heads = terminal(root, box, degrees)
    op = operator(index, positive)
    rows = ',\n  '.join(str(list(column)) for column in op.T)
    write_module(target/'Matrix.lean', ['ExteriorConeRestrictionMatrix'], namespace=ns,
                 body=f'''def rows : List (List ℤ) := [
  {rows}]

def mat : Matrix := fun i j => ((rows[i]?.getD [])[j]?).getD 0

theorem checked : check .{strip} {str(positive).lower()} mat = true := by decide +kernel
''')
    modules = []
    limits = {}
    for j, channel in enumerate(CHANNELS+'D'):
        key = 'M' if channel == 'W' and positive else channel
        tensor = None if channel == 'D' else heads[..., j]
        ticks = residual(op, tables[key], tensor)
        limits[channel] = ticks
        imports = [package+'.Matrix', f'C16Proof.Slabs.{strip.title()}.{key}', 'ExteriorConeRestrict']
        rhs = '0'
        if tensor is not None:
            imports += [f'C16Proof.Heads.{box}.Input', 'ExteriorConeHeadSlab']
            rhs = (f'(headBand (dT := {degrees[2]}) (dx := {degrees[3]}) '
                   f'SignedControl.Ordinary.{box}.head SignedControl.Control.{channel})')
        write_module(target/f'Cost{channel}.lean', imports, namespace=ns, body=f'''open Slab Slab.Ordinary.{strip.title()}

def limit{channel} : ℕ := {ticks}

theorem cost{channel} : Slab.cost mat table{key} {rhs} ≤ (limit{channel}:ℚ) / 2^49 := by
  decide +kernel
''')
        modules.append(package+'.Cost'+channel)
    modules.append(f'C16Proof.Slabs.{strip.title()}')
    fees = ', '.join(f'limit{c}/(2^49:ℚ)' for c in CHANNELS+'D')
    write_module(root/'Restriction'/f'{box}.lean', modules, namespace=ns, body=f'''open Slab.Ordinary.{strip.title()} SignedControl.Ordinary.{box}

def fees : Fees := ⟨{fees}⟩

theorem restricted : Restricted (dT := {degrees[2]}) (dx := {degrees[3]})
    .{strip} {str(positive).lower()} tables mat head fees :=
  ⟨checked, by decide, by decide, costA, costJ, costV, costW, costD⟩

theorem budget : Budget .{strip} {str(positive).lower()} fees errors := by
  constructor <;> decide +kernel
''')
    remaining = [sum(line[j] for line in errors.values()) - limits[c] for j, c in enumerate(CHANNELS)]
    if any(x <= 0 for x in remaining):
        raise ArithmeticError(f'{box}: exhausted allowance')
    print(box, 'A,J,V,W remaining ticks before shifts/model', *remaining, 'D bound', limits['D']/S)
    return package


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('slabs', type=Path)
    parser.add_argument('--root', type=Path, default=ROOT/'.lake'/'c16'/'C16Proof')
    args = parser.parse_args()
    imports = []
    for index, strip in enumerate(STRIPS):
        emit_tables(args.root, strip)
        tables = {key: slab(args.slabs/strip, key) for key in INPUTS}
        for positive in (False, True):
            imports.append(emit_box(args.root, index, positive, tables))
    write_module(args.root/'Restriction.lean', imports)


if __name__ == '__main__':
    main()
