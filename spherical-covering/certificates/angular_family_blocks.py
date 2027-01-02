"""Emit dimension-46 row proofs for the three diagonal residuals.

AngularFamilyLow covers the first eight partial-derivative orders. Pair
the other two channels in smaller blocks so the kernel can share moments
without retaining two full batches. Orders from 256 onward are analytic.
Building a module in Lean, not generating it, verifies its comparisons.
"""
from pathlib import Path


OUTPUT = Path(__file__).resolve().parents[1] / '.lake/angular/AngularMiddleProof'
NS = 'SphericalCovering.AngularLoss.AngularRoot.Cell.Family46'


def block(start, size, module, checker, name, precision):
    return f'''module

public import {module}

@[expose] public section
namespace {NS}
set_option maxRecDepth 28000 in
set_option maxHeartbeats 100000000 in
theorem {name}{start} : {checker}.Covers {start} {start+size} :=
  {checker}.sound ({precision} := 640) (start := {start}) (count := {size}) (by decide +kernel)
end {NS}
'''


def emit(directory):
    directory.mkdir(parents=True, exist_ok=True)
    for prefix, first, size, module, checker, name, precision in (
        ('FamilyUx', 8, 8, 'AngularFamilyReplay', 'Replay', 'uxFrom', 'b'),
        ('FamilyUV', 0, 4, 'AngularFamilyValueBatch', 'JetBatch', 'uvFrom', 'bits'),
    ):
        for start in range(first, 256, size):
            source = block(start, size, module, checker, name, precision)
            (directory / f'{prefix}{start}.lean').write_text(source, encoding='utf8', newline='\n')


if __name__ == '__main__':
    emit(OUTPUT)
