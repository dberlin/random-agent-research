"""After angular_middle_states.py --emit, generate the finite proof chain.

Each edge imports just its endpoints. Only the inexpensive final theorem imports
all the edge proofs. The proposed error allowances and states are untrusted.
"""
import json
from angular_boxes import OUT

NS = 'SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.RowChain'


def emit(name, imports, proof):
    path = OUT / f'{name}.lean'
    text = 'module\n\npublic import AngularCheckpointProof\n'
    text += ''.join(f'public import AngularMiddleProof.{m}\n' for m in imports)
    text += f'\n@[expose] public section\nnamespace {NS}\n\n{proof}\nend {NS}\n'
    data = text.encode()
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)


def main():
    costs = json.loads((OUT.parent / 'checkpoint-costs.json').read_text())
    steps = []
    chain = ['theorem lattice_fits : MiddleTicks.tables.Fits := by',
             '  have h0 := begin_chain']
    prev = 0
    for start, stop, u, v in costs:
        if start != prev or not start < stop <= 145:
            raise ValueError(f'Invalid transition {start} → {stop} after {prev}')
        src = f'state{start}' if start else 'initial'
        imports = [f'State{i}' for i in (start, stop) if i]
        name = f'Edge{start}'
        emit(name, imports, f'''set_option maxRecDepth 60000 in
set_option maxHeartbeats 64000000 in
theorem edge{start} : checkRange {start} {stop-start} {src} state{stop} {u+1} {v+1} = true := by
  decide +kernel
''')
        steps.append(name)
        chain.append(f'  have h{stop} := h{start}.extend (count := {stop-start}) (by decide) edge{start}')
        prev = stop
    if prev != 145:
        raise ValueError(f'Missing final state, got {prev}')
    chain.append('  exact h145.finish (by decide) (by decide) (by decide +kernel)\n')
    emit('LatticeFits', steps, '\n'.join(chain))


if __name__ == '__main__':
    main()
