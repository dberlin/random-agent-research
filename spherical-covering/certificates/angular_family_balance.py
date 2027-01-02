"""Dimension-46 signed balance residual and total derivative.

Run python -B certificates/angular_family_balance.py [--emit] after generating
Family46.lean. The x-r factor vanishes identically on the diagonal. The two
remaining normalized moment columns share one power of the radial variable.
"""
import argparse
import ast
from math import comb
import re

from flint import arb as A, arb_poly as Poly, ctx

from angular_diagonal import moments
from angular_family import OUTPUT, WIDTH, NODES, N, NS
from angular_family_residual import data, scan
from angular_family_value import rounding

DR, DZ, BITS = 136, 25, 244
TARGET = OUTPUT.with_name('Family46Balance.lean')


def balance_rows():
    text = OUTPUT.read_text(encoding='utf8')
    den = A(2)**int(re.search(r'def den : ℤ := 2\^(\d+)', text)[1])
    names = re.search(r'def b : List \(List ℤ\) :=\s*\[([^\]]+)\]', text)[1]
    rows = []
    for name in names.split(','):
        match = re.search(rf'def {name.strip()} : List ℤ :=\s*(\[[^\]]+\])', text)
        vals = ast.literal_eval(match[1])
        if len(vals) != NODES:
            raise ValueError('unexpected balance row width')
        rows.append(Poly(vals)*(1/den))
    if len(rows) != WIDTH:
        raise ValueError('unexpected balance degree')
    return rows


def residual():
    _, _, c = data()
    b = balance_rows()
    _, table = moments(A(N), A(1), WIDTH-1)
    powers = [(Poly([11, 1])*(A('0.5')/(N-1)))**j for j in range(WIDTH)]
    columns = [Poly([]) for _ in range(WIDTH+NODES-1)]
    for k in range(WIDTH):
        for j in range(k+1):
            weight = powers[j]*comb(k, j)
            a = table[k+1][j+1].left_shift(k-j)
            m = table[k][j].left_shift(k-j)
            for i, v in enumerate((weight*c[k]).coeffs()):
                columns[i] += v*a
            for i, v in enumerate((weight*b[k]).coeffs()):
                columns[i] -= v*m
    return columns


def render(rows):
    body = f'''module

public import AngularFamilyResidual

@[expose] public section
namespace {NS}

/-! Signed diagonal V table. For each k,j use the dimension-46 moments at
speed 1, shift by k−j and multiply by binom(k,j)((11+z)/90)^j. The two
rows are c[k] M[k+1,j+1] − b[k] M[k,j]. Round the sum as in
angular_family_residual.rounding with 384-bit working precision. -/
'''
    names = []
    for i, row in enumerate(rows):
        names.append(f'vRow{i}')
        values = ',\n   '.join(map(str, row))
        body += f'def {names[-1]} : List ℤ :=\n  [{values}]\n\n'
    return body + f'''def vTable : ResidualTable :=
  ⟨{DR}, {DZ}, 2^{BITS}, [{', '.join(names)}]⟩

end {NS}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true')
    args = parser.parse_args()
    ctx.prec = 384
    rows, charge = rounding(residual(), DR, DZ, BITS)
    print('joint charge', charge.str(12), 'margin', (A('2e-18')-charge).str(12))
    if not charge < A('2e-18'):
        raise ArithmeticError('coefficient budget exceeded')
    scan(rows, BITS, 6)
    scan([[i*x for x in row] for i, row in enumerate(rows) if i], BITS, 600)
    if args.emit:
        TARGET.write_text(render(rows), encoding='utf8', newline='\n')


if __name__ == '__main__':
    main()
