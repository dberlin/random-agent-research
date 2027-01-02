"""Emit Lean price checks and contiguous-table proofs for a signed window.

From the Lean project root:
    python -B certificates/chart_high_window.py 101 45 56 44 --output .lake/chart/ChartWindowProof

The first and last window indices select the shared mesh. A starting index
one lower prepends an independently signed card. Price tapes and regular
rows come from separate generators; this command never writes their files.
"""

import argparse
from contextlib import redirect_stdout
from pathlib import Path
import sys

from chart_high_frame import interval, module_name


def namespace(n, first, last):
    return module_name(n, first, '') if first == last else f'ChartHighWindow{n}I{first}To{last}'


def panel(n, first, last, i):
    name = namespace(n, first, last)
    return name if first == last else name+f'.I{i}'


def delta(n, first, last, i, optional=False):
    if not first <= i <= last:
        raise ValueError('panel index outside window')
    _, left, right = interval(n, i, '')
    window = f'ChartWindowProof.Window{n}I{first}To{last}' if optional else namespace(n, first, last)
    caps = '' if first == last else '''
set_option maxRecDepth 30000 in
theorem caps : card.site = true ∧ card.massOK = true ∧ card.capOK = true ∧ card.psiOK = true := by
  decide +kernel
'''
    print(f'''module

public import {window}{'Caps' if first == last else ''}
public import ChartHighTemplateTrim
public import ChartWindowProof.I{i}.Data

@[expose] public section
namespace SphericalCovering.{panel(n, first, last, i)}
open ChartHighTemplate ChartHighRegularWindow{n}.I{i} ChartGaussian.Moments.Mass.Taylor.JetBall
{caps}

set_option maxRecDepth 30000 in
theorem delta : Trim.deltaOK card P Q = true := by decide +kernel

theorem checked_of_models {{order : ℕ}} (source : PricePath card.n order card.center)
    (hp : P.Fits ((Card.data (Card.affine_of_valid valid) source).input.price.row true))
    (hq : Q.Fits ((Card.data (Card.affine_of_valid valid) source).input.price.row false))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked {n} ({left}) ({right}) :=
  checked card.psi source (Trim.quotients caps.1 caps.2.1 caps.2.2.1 caps.2.2.2 hp hq delta) rows

end SphericalCovering.{panel(n, first, last, i)}''')


def checked(n, first, last, i, shared='Shared'):
    if not first <= i <= last:
        raise ValueError('panel index outside window')
    _, left, right = interval(n, i, '')
    print(f'''module

public import ChartWindowProof.I{i}.Delta
public import ChartWindowProof.I{i}.Regular
public import ChartWindowProof.{f'I{i}.Rows' if first == last else f'Rows{n}I{first}To{last}'}

@[expose] public section
namespace SphericalCovering.{panel(n, first, last, i)}

theorem checked_of_shared (h : ChartHighRegularWindow{n}.{shared}) :
    ChartPartition.Checked {n} ({left}) ({right}) :=
  checked_of_models (ChartHighRegularWindow{n}.I{i}.path h)
    (ChartHighRegularWindow{n}.I{i}.price_fits h true)
    (ChartHighRegularWindow{n}.I{i}.price_fits h false)
    (rows (ChartHighRegularWindow{n}.I{i}.inputs h))

end SphericalCovering.{panel(n, first, last, i)}''')


def batch(n, first, last, lo, hi, topology, shared='Shared'):
    if not first-1 <= lo <= hi <= last or first == last:
        raise ValueError('batch outside window')
    _, left, _ = interval(n, lo, '')
    _, _, right = interval(n, hi, '')
    ids = range(lo, hi+1)
    if not topology:
        imports = '\n'.join(f'public import ChartWindowProof.I{i}.Checked' for i in ids)
        sources = [f'I{i}' if i >= first else module_name(n, i, '') for i in ids]
        children = '\n    '.join(f'({name}.checked_of_shared h)' for name in sources)
        print(f'''module

public import ChartWindowProof.Topology{lo}To{hi}
{imports}

@[expose] public section
namespace SphericalCovering.ChartHighWindow{n}I{first}To{last}

theorem checked{lo}To{hi} (h : ChartHighRegularWindow{n}.{shared}) :
    ChartPartition.Checked {n} ({left}) ({right}) :=
  join{lo}To{hi}
    {children}

theorem panels{lo}To{hi} (h : ChartHighRegularWindow{n}.{shared}) :
    ChartWindowProof.Panels {n} {lo} {hi+1} :=
  panels_of_checked{lo}To{hi} (checked{lo}To{hi} h)

end SphericalCovering.ChartHighWindow{n}I{first}To{last}''')
        return

    def premise(i):
        _, a, b = interval(n, i, '')
        return f'(h{i} : Checked {n} ({a}) ({b}))'

    hypotheses = '\n    '.join(map(premise, ids))

    def tree(i, j):
        if i == j:
            return f'h{i}'
        k = (i+j)//2
        return f'(.split {tree(i,k)} {tree(k+1,j)})'

    print(f'''module

public import ChartHighTemplateRange

@[expose] public section
namespace SphericalCovering.ChartHighWindow{n}I{first}To{last}
open ChartPartition ChartWindowProof

theorem join{lo}To{hi}
    {hypotheses} :
    Checked {n} ({left}) ({right}) :=
  {tree(lo,hi)}

theorem panels_of_checked{lo}To{hi} (h : Checked {n} ({left}) ({right})) :
    Panels {n} {lo} {hi+1} := by
  apply Panels.of_checked (by decide) h <;>
    norm_num [start,stop,edge,highStart,exteriorCut,max_def,min_def]

end SphericalCovering.ChartHighWindow{n}I{first}To{last}''')


def generate(out, n, first, last, lo, optional, shared):
    if not first-1 <= lo <= first < last:
        raise ValueError('expected a window, optionally preceded by one independent panel')

    def write(name, build, *args):
        path = out / (name+'.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open('w', encoding='utf-8', newline='\n') as f, redirect_stdout(f):
            build(n, *args)

    for i in range(lo, last+1):
        a, b = (i, i) if i < first else (first, last)
        write(f'I{i}/Delta', delta, a, b, i, optional and a != b)
        write(f'I{i}/Checked', checked, a, b, i, shared)
    for start in range(lo, first+1):
        write(f'Topology{start}To{last}', batch, first, last, start, last, True)
        write(f'Batch{start}To{last}', batch, first, last, start, last, False, shared)


def terminal101(out):
    """Combine the three late windows with the initial two certificates."""
    with (out/'Join101.lean').open('w', encoding='utf-8', newline='\n') as f:
        f.write('''module

public import ChartHighTemplateRange

@[expose] public section
namespace SphericalCovering.ChartWindowProof
open ChartPartition

theorem close101 (first : Checked 101 18 18.4)
    (base : Checked 101 (92/5) (118/5))
    (late : Checked 101 (118/5) (1717/50)) : Table 101 := by
  rw [show (18.4 : ℝ) = 92/5 by norm_num] at first
  apply Panels.table
  apply Panels.of_checked (by decide) (.split first (.split base late))
  · apply le_max_of_le_left
    norm_num [start,highStart]
  · apply min_le_of_left_le
    norm_num [stop,exteriorCut]

end SphericalCovering.ChartWindowProof
''')
    with (out/'Tail101.lean').open('w', encoding='utf-8', newline='\n') as f:
        f.write('''module

public import ChartWindowProof.Join101
public import ChartWindowProof.Batch44To56
public import ChartWindowProof.Batch57To68
public import ChartWindowProof.Batch69To80
public import ChartWindowProof.Batch81To83

@[expose] public section
namespace SphericalCovering.ChartWindowProof
open ChartPartition ChartHighRegularWindow101

theorem tail101 (h : SharedLate) : Checked 101 (118/5) (1717/50) :=
  .split (ChartHighWindow101I57To68.checked57To68 h)
    (.split (ChartHighWindow101I69To80.checked69To80 h)
      (ChartHighWindow101I81To83.checked81To83 h))

theorem table101 (first : Checked 101 18 18.4) (base : Shared) (late : SharedLate) :
    Table 101 :=
  close101 first (ChartHighWindow101I45To56.checked44To56 base) (tail101 late)

end SphericalCovering.ChartWindowProof
''')


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8')
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('n', 'first', 'last', 'i'):
        parser.add_argument(name, type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--checked', action='store_true', help='join price and row proofs')
    mode.add_argument('--output', type=Path, help='generate the complete window in this directory')
    mode.add_argument('--through', type=int, help='join checked panels through this index')
    parser.add_argument('--topology', action='store_true', help='emit clipping proof for --through')
    parser.add_argument('--optional', action='store_true', help='use ChartWindowProof mesh modules')
    parser.add_argument('--terminal101', action='store_true', help='also emit the complete n=101 join')
    parser.add_argument('--shared', default='Shared', help='name of the common anchor assumption')
    args = parser.parse_args()
    if args.terminal101 and not (args.output and (args.n, args.first, args.last) == (101, 81, 83)):
        parser.error('--terminal101 requires the final n=101 window and --output')
    if args.through is not None:
        batch(args.n, args.first, args.last, args.i, args.through, args.topology, args.shared)
    elif args.topology:
        parser.error('--topology requires --through')
    elif args.output:
        generate(args.output, args.n, args.first, args.last, args.i, args.optional, args.shared)
        if args.terminal101:
            terminal101(args.output)
    elif args.checked:
        checked(args.n, args.first, args.last, args.i, args.shared)
    else:
        delta(args.n, args.first, args.last, args.i, args.optional)
