"""Regenerate AngularRootData.lean at n=46, K=13/2 via the uniform62 solves.

Run `python -B certificates/angular_root_data.py` from the project root.
Only the exact output integers enter the Lean checks. This single-point proposal
uses no parameter interpolation and does not rely on the accuracy of the solve.
"""
from pathlib import Path

from uniform62 import fit


BITS = 160


def nearest(value):
    integer = (value * (1 << BITS) + fit.A(1) / 2).floor().unique_fmpz()
    if integer is None:
        raise ArithmeticError('insufficient precision for dyadic proposal')
    return int(integer)


def field(name, coefficients):
    entries = ',\n   '.join(str(nearest(x)) for x in coefficients)
    return f'def {name} : List ℤ :=\n  [{entries}]\n\n'


def generate():
    # The one-node DCT evaluates the proposal at the K midpoint, with t=1/n.
    fit.T = fit.K = 1
    fit.TC = 1 / fit.A(46)
    fit.TW = fit.A(0)
    values = list(map(fit.A, fit.propose(0)))
    length = fit.D + 1
    if len(values) != 1 + 3 * length:
        raise ValueError('unexpected field degree')
    root = (fit.A(13) / 2).sqrt()
    b = (fit.A(11) / 2) / ((1 - fit.TC) * root)
    # Undo the paper's normalization H/b, R*C and V=b*S before rounding.
    h = [values[1 + i] * b**(i + 1) for i in range(length)]
    c = [values[1 + length + i] * b**i / root for i in range(length)]
    B = [values[1 + 2 * length + i] * b**i for i in range(length)]
    return f'''module

public import AngularBandsDiagonal

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell

/- Exact single-point proposal from certificates/angular_root_data.py. -/
def scale : ℕ := 2^{BITS}
def price : ℤ := {nearest(values[0])}

''' + field('hRow', h) + field('cRow', c) + field('bRow', B) + '''noncomputable def coefficients (l : List ℤ) (i : ℕ) : ℝ := (l[i]?.getD 0 : ℤ) / (scale:ℝ)

noncomputable def proposal : AngularBands.Data :=
  ⟨30, coefficients hRow, coefficients cRow, coefficients bRow, price / (scale:ℝ)⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell
'''


if __name__ == '__main__':
    destination = Path(__file__).resolve().parents[1] / 'AngularRootData.lean'
    destination.write_text(generate(), encoding='utf-8', newline='\n')
