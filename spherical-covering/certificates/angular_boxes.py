"""Replay the fixed n=46 middle boxes in independently cached Lean modules.

From the project root, first run certificates/angular_middle_lattice.py --emit.
Run this script again after interruption: Lake validates the complete dependency
chain of every saved range. Each batch is a separate module, not an axiom.
"""
import argparse
from itertools import batched
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / '.lake/angular/AngularMiddleProof'
NS = 'SphericalCovering.AngularLoss.AngularRoot.Cell.MiddleTicks'
BOXES = ('positive', 'near', 'far')
ROWS = 89
WIDTH = 8


def save(name, imports, body):
    path = OUT / (name + '.lean')
    text = 'module\n\n' + ''.join(f'public import {i}\n' for i in imports)
    text += f'\n@[expose] public section\nnamespace {NS}\n\n{body}\nend {NS}\n'
    data = text.encode()
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)
    return 'AngularMiddleProof.' + name


def generate():
    OUT.mkdir(parents=True, exist_ok=True)
    chunks, proofs = [], []
    for box in BOXES:
        names = []
        for start in range(0, ROWS, WIDTH):
            count = min(WIDTH, ROWS-start)
            name = f'{box}{start}'
            chunks.append(save(name.capitalize(), ['AngularIntegerProof'], f'''set_option maxRecDepth 60000 in
set_option maxHeartbeats 64000000 in
theorem {name} : tested .{box} {start} {count} := by
  unfold tested
  decide +kernel
'''))
            names.append(name)
        term = names[0]
        # Pin the indices: inferring a partition of 89 from nested additions
        # can make elaboration unfold the entire signed lattice.
        for start, name in zip(range(WIDTH, ROWS, WIDTH), names[1:], strict=True):
            term = f'@join .{box} 0 {start} {min(WIDTH, ROWS-start)} ({term}) {name}'
        proofs.append(f'theorem {box}_checked : tables.Checked .{box} :=\n  @of_batches .{box} ({term})\n')
    save('Checked', chunks, '\n'.join(proofs))
    return chunks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate-only', action='store_true')
    parser.add_argument('--jobs', type=int, choices=(1, 2, 3), default=1,
                        help='simultaneous independent Lean processes; start with one on smaller hosts')
    parser.add_argument('--packages', type=Path, help='optional Lake dependency override')
    args = parser.parse_args()
    chunks = generate()
    if args.generate_only:
        return
    cmd = [os.environ.get('LAKE', 'lake')]
    if args.packages:
        cmd.append(f'--packages={args.packages.resolve()}')
    cmd += ['build', '--wfail']
    for group in batched(chunks, args.jobs):
        print('Checking', *group, flush=True)
        result = subprocess.run(cmd + ['+' + m for m in group], cwd=ROOT)
        if result.returncode:
            sys.exit(result.returncode)
    subprocess.run(cmd + ['+AngularBoxProof'], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
