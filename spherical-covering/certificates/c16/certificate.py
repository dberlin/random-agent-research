"""Generate the finite proof modules from the three generate.py outputs.

    python3 certificates/c16/certificate.py OUT
    lake build +C16Proof

The generated sources live under .lake/c16. Each sample pair, cleared row,
seed test and final contraction is independently checked by the Lean kernel.
"""
import argparse
import json
from pathlib import Path
from samples import planes, sample


ROOT = Path(__file__).resolve().parents[2] / '.lake' / 'c16'
NS = 'SphericalCovering.AngularLoss.Exterior.C16.Laurent'
NAMES = ('First', 'Second', 'Third')
SIZE = '96 511'


def emit(module, imports, ns, body, *, base=NS):
    target = ROOT.joinpath(*module.split('.')).with_suffix('.lean')
    target.parent.mkdir(parents=True, exist_ok=True)
    header = '\n'.join(f'public import {name}' for name in imports)
    text = f'''module

{header}

@[expose] public section
namespace {base}{ns}
set_option maxRecDepth 8000
set_option maxHeartbeats 24000000
set_option Elab.async false

{body}
end {base}{ns}
'''
    data = text.encode('utf8')
    if not target.exists() or target.read_bytes() != data:
        target.write_bytes(data)


def series(path, name):
    values = planes(path, name)
    while values and not values[-1]:
        values.pop()
    return [sample(value) for value in values]


def sample_list(values):
    return '[\n  ' + ',\n  '.join(values) + ']'


def source(path, block):
    channels = [series(path, block + suffix) for suffix in ('', 'x')]
    chunks = []
    terms = []
    # Bound elaboration depth by the number of input row tuples. Keep the
    # two lists and their order definitionally identical after unfolding.
    split = sum(v.count('0x') for row in channels for v in row) > 1152
    for label, values in zip(('v', 'd'), channels):
        if not split:
            terms.append(sample_list(values))
            continue
        names = []
        for i in range(0, len(values), 12):
            name = f'src{block}_{label}{i}'
            chunks.append(f'def {name} : List Sample := {sample_list(values[i:i+12])}\n\n')
            names.append(name)
        terms.append(' ++ '.join(names) or '[]')
    return ''.join(chunks) + f'def src{block} : Witness.Row :=\n  ({terms[0]}, {terms[1]})'


def by_row(prefix, last):
    rows = ','.join(f'src{prefix}{k}' for k in range(1, last+1))
    proof = 'Witness.RowsValid.nil'
    for k in reversed(range(1, last+1)):
        proof = f'Witness.RowsValid.cons valid{prefix}{k} ({proof})'
    return f'[{rows}]', proof


def strip(path, name):
    meta = json.loads(path.read_bytes())
    index = NAMES.index(name) + 1
    last = 4 + 7*index
    if meta['through'] < last or meta['strip'] != index:
        raise ValueError(f'Expected orders 1 through {last} on {name}')
    prefix = 'C16Proof.' + name
    ns = '.' + name
    s = '.' + name.lower()
    sources = []
    for block in ['M', 'G'] + [f'{c}{k}' for k in range(1, last+1) for c in 'QY']:
        module = f'{prefix}.Source{block}'
        emit(module, ['ExteriorLaurentReplay'], ns, f'''{source(path, block)}

theorem valid{block} : Witness.RowValid {SIZE} src{block} := by
  constructor <;> decide +kernel
''')
        sources.append(module)
    q, qproof = by_row('Q', last)
    y, yproof = by_row('Y', last)
    emit(prefix+'.Input', sources, ns, f'''def data : Witness := Witness.ofLists srcM srcG {q} {y}

theorem valid : data.Valid {SIZE} :=
  Witness.valid_ofLists validM validG ({qproof}) ({yproof})
''')
    tests = []
    for label, check in [('Base', 'seeds'), ('Final', 'output')]:
        module = f'{prefix}.{label}'
        if label == 'Final' and name != 'First':
            # Serialize the large contractions. No cross-channel cancellation
            # is used, and the original joint predicate is proved at the join.
            deps = [prefix+'.Input', 'ExteriorLaurentParts']
            for channel in 'FJB':
                part = module + channel
                emit(part, deps, ns,
                     f'theorem final{channel} : (parts {s} (data.input {SIZE})).test{channel} {s}'
                     ' := by decide +kernel\n')
                deps = [part]
            emit(module, deps, ns,
                 f'theorem testFinal : output {s} (data.input {SIZE}) :=\n'
                 '  ChannelsOut.output_of_parts finalF finalJ finalB\n')
        else:
            emit(module, [prefix+'.Input'], ns,
                 f'theorem test{label} : {check} {s} (data.input {SIZE}) := by decide +kernel\n')
        tests.append(module)
    for k in range(last):
        parts = [f'theorem test{c}{k} : check{c} {s} (data.input {SIZE}) {k} := by decide +kernel'
                 for c in ('YQ' if k < last-1 else 'Y')]
        module = f'{prefix}.Row{k}'
        emit(module, [prefix+'.Input'], ns, '\n\n'.join(parts)+'\n')
        tests.append(module)
    def cases(c, count):
        return '\n'.join(f'    · exact test{c}{k}' for k in range(count))
    emit(prefix, tests, ns, f'''theorem checked : Replay {s} data {SIZE} := by
  refine ⟨valid,testBase,?_,?_,testFinal⟩
  · intro k hk
    change k < {last} at hk
    interval_cases k
{cases('Y',last)}
  · intro k hk
    change k < {last-1} at hk
    interval_cases k
{cases('Q',last-1)}
''')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    args = parser.parse_args()
    for i, name in enumerate(NAMES, 1):
        strip(args.folder / f'strip-{i}.json', name)
    emit('C16Proof', ['C16Proof.' + name for name in NAMES], '', '''theorem certified {s : Strip} {n : ℕ} {K : ℝ} (hs : s.Covers n K) : Bounds s n K := by
  cases s with
  | first => exact First.checked.bounds hs
  | second => exact Second.checked.bounds hs
  | third => exact Third.checked.bounds hs
''')


if __name__ == '__main__':
    main()
