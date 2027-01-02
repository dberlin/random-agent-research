"""Generate and kernel-check the C16 certificates from the project root.

    python -B certificates/c16/replay.py
    python -B certificates/c16/replay.py --resume --batch 2

The default run uses GNU C++ on Linux to produce the witnesses. --resume
uses the existing .lake/c16 sources; Lake still checks their dependencies.
The largest diagonal checks run alone, regardless of the batch width.
"""
import argparse
from graphlib import TopologicalSorter
from itertools import batched
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCES = ROOT/'.lake'/'c16'
TARGET = 'C16Proof.Covering'


def generate():
    def run(script, *args):
        subprocess.run([sys.executable, '-B', HERE/(script+'.py'), *args], cwd=ROOT, check=True)

    from middle_net import build
    raw = ROOT/'.lake'/'c16-data'
    bank = raw/'homogeneous'
    slabs = bank/'slabs'
    run('generate', raw)
    run('certificate', raw)
    run('ray')
    run('homogeneous', bank)
    run('ordinary', bank)
    run('seed', bank)
    lib = build(bank)
    for script in ('middle_controls', 'middle_heads', 'slabs'):
        run(script, bank, '--lib', lib)
    run('slab_inputs', slabs)
    run('slab_mass')
    run('restriction', slabs)
    run('reference', slabs)
    run('field_approx', '--generate')
    run('moment_approx', bank, '--all')
    run('source_link')
    run('chunk_cache')


def schedule(target, width):
    # Only traverse reachable files: a previous pilot can have left other
    # modules in the build tree. Lake handles non-generated imports itself.
    graph = TopologicalSorter()
    seen = set()
    todo = [target]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        graph.add(name)
        path = SOURCES.joinpath(*name.split('.')).with_suffix('.lean')
        with path.open(encoding='utf8') as source:
            for line in source:
                line = line.strip()
                if not line or line == 'module' or line.startswith('--'):
                    continue
                if not line.startswith(('public import ', 'import ')):
                    break
                dep = line.split()[-1]
                if dep.partition('.')[0] == 'C16Proof':
                    graph.add(name, dep)
                    todo.append(dep)
    graph.prepare()
    while graph.is_active():
        ready = graph.get_ready()
        single = []
        regular = []
        for name in ready:
            if name.split('.')[-1].startswith('Final') or name.startswith('C16Proof.Prices.'):
                single.append(name)
            else:
                regular.append(name)
        yield from batched(regular, width)
        for name in single:
            yield (name,)
        graph.done(*ready)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--batch', type=int, default=2)
    parser.add_argument('--packages', type=Path, help='Lake package overrides')
    parser.add_argument('--target', default=TARGET, help='generated Lean module to check')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Assertions required')
    parts = args.target.split('.')
    if args.batch < 1 or parts[0] != 'C16Proof' or not all(p.isidentifier() for p in parts):
        parser.error('expected a positive batch size and a C16Proof module')
    if not args.resume:
        generate()
    lake = ['lake']
    if args.packages:
        lake.append(f'--packages={args.packages.resolve()}')
    for names in schedule(args.target, args.batch):
        subprocess.run([*lake, 'build', '--wfail', *('+'+n for n in names)], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
