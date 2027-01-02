"""Emit the dimension-46 partial-derivative row proofs in eight-row blocks.

AngularFamilyLow covers rows 0 through 7. AngularFamilyHigh handles all
orders from 256 onward analytically. Building an emitted module in Lean,
not running this generator, verifies the corresponding integer comparisons.
"""
from pathlib import Path


OUTPUT = Path(__file__).resolve().parents[1] / '.lake/angular/AngularMiddleProof'
NS = 'SphericalCovering.AngularLoss.AngularRoot.Cell.Family46'


def block(start):
    return f'''module

public import AngularFamilyReplay

@[expose] public section
namespace {NS}
set_option maxRecDepth 28000 in
set_option maxHeartbeats 100000000 in
theorem uxFrom{start} : Replay.Covers {start} {start+8} :=
  Replay.sound (b := 640) (start := {start}) (count := 8) (by decide +kernel)
end {NS}
'''


def emit(directory):
    directory.mkdir(parents=True, exist_ok=True)
    for start in range(8, 256, 8):
        (directory / f'FamilyUx{start}.lean').write_text(block(start), encoding='utf8', newline='\n')


if __name__ == '__main__':
    emit(OUTPUT)
