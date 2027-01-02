"""Verify the generated regular windows, with at most two disjoint Lean jobs.

Prerequisites: verified bounds, geometry and root imports. The early batch
also needs Trunk and the I45 pilot. For I57..83 run --late-trunk before
--first 57 --last 83. Standard Lake dependency resolution is used unless
--packages supplies a local override. The generated Delta and Rows
modules belong to separate replay graphs.
"""
import argparse
import sys
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from subprocess import run
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
PROOF = Path('ChartWindowProof')
OUTPUT = ROOT / '.lake/build/lib/lean'
SOURCE = ROOT / '.lake/chart'


def available_commit():
    # Remaining commit allowance for this process, including the page file.
    if sys.platform != 'win32':
        return None
    import ctypes
    from ctypes import wintypes

    class MemoryStatus(ctypes.Structure):
        _fields_ = [('length', wintypes.DWORD), ('load', wintypes.DWORD)] + [
            (k, ctypes.c_ulonglong) for k in ('physical', 'free', 'limit', 'remaining',
                                              'virtual', 'available', 'extended')]

    status = MemoryStatus()
    status.length = ctypes.sizeof(status)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
        raise ctypes.WinError()
    return status.remaining / 2**30


def compile_module(name, *, packages=None):
    headroom = available_commit()
    if headroom is not None and headroom < 15:
        print(f'STOP {name}: {headroom:.2f} GiB commit remaining', flush=True)
        return 75
    source = SOURCE / PROOF / (name + '.lean')
    output = OUTPUT / PROOF / (name + '.olean')
    output.parent.mkdir(parents=True, exist_ok=True)
    start = monotonic()
    print('START', name, flush=True)
    lake = ['lake']
    if packages is not None:
        lake.append(f'--packages={packages}')
    result = run([*lake, 'env', 'lean', '-j1', '-R', str(SOURCE), '-DwarningAsError=true',
                  str(source), '-o', str(output)], cwd=ROOT)
    elapsed = monotonic() - start
    print('DONE' if result.returncode == 0 else 'FAIL', name, f'{elapsed:.2f}s', flush=True)
    return result.returncode


def graph(first, last):
    pending = {}
    for i in range(first, last+1):
        p = f'I{i}/'
        if i == 48:
            pending['Trunk22'] = set()
        pending[p+'Data'] = set()
        needs = {p+'Data'}
        if first <= 48 <= i:
            needs.add('Trunk22')
        pending[p+'Price'] = needs
        if i >= 57:
            pending[p+'Regular'] = {p+'Price'}
            continue
        pending[p+'Base'] = {p+'Data'}
        for j in ('Positive', 'Single'):
            pending[p+j] = {p+'Base'}
        pending[p+'Regular'] = {p+j for j in ('Price', 'Positive', 'Single')}
    return pending


def replay(first, last, completed_modules, packages=None, *, jobs=1, late_trunk=False):
    if late_trunk:
        pending = {f'Late{i}': {f'Late{i-1}'} if i > 9 else set() for i in range(9, 25)}
    else:
        pending = graph(first, last)
    running = {}
    done = set(completed_modules)
    for name in done:
        if name not in pending or not (OUTPUT / PROOF / (name + '.olean')).is_file():
            raise ValueError(f'cannot resume from {name}')
        del pending[name]
    next_ready = first
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            while len(running) < jobs:
                if running:
                    headroom = available_commit()
                    if headroom is not None and headroom < 25:
                        break
                name = next((k for k, needs in pending.items() if needs <= done), None)
                if name is None:
                    break
                del pending[name]
                running[pool.submit(compile_module, name, packages=packages)] = name
            if not running:
                raise ValueError(f'blocked tasks: {pending}')
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for f in completed:
                name = running.pop(f)
                if f.result() != 0:
                    return 1
                done.add(name)
            while f'I{next_ready}/Regular' in done:
                print(f'READY I{next_ready}', flush=True)
                next_ready += 1
    return 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages', type=Path, help='optional Lake dependency override JSON')
    parser.add_argument('--jobs', type=int, default=1, choices=(1, 2))
    parser.add_argument('--late-trunk', action='store_true', help='verify only stages 9..24')
    parser.add_argument('--data-ready', action='store_true', help='use precompiled panel Data imports')
    parser.add_argument('--first', type=int, default=46)
    parser.add_argument('--last', type=int, default=56)
    parser.add_argument('--done', nargs='*', default=[],
                        help='already checked modules inside the requested range, e.g. I48/Data Trunk22')
    args = parser.parse_args()
    if not (args.first == args.last == 44 or 46 <= args.first <= args.last <= 56
            or 57 <= args.first <= args.last <= 83):
        parser.error('expected panel 44 or a subrange of panels 46..56 or 57..83')
    if args.data_ready:
        if args.late_trunk:
            parser.error('no panel Data imports in the late trunk')
        args.done.extend(f'I{i}/Data' for i in range(args.first, args.last+1))
    override = args.packages.resolve() if args.packages is not None else None
    raise SystemExit(replay(args.first, args.last, args.done, override,
                            jobs=args.jobs, late_trunk=args.late_trunk))
