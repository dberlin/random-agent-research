"""Build the divisor theorem in place, using the local Lean 4.35.0 distribution."""
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile


root = Path(__file__).resolve().parent
bin_dir = root / '.toolchain/lean-4.35.0-windows/bin'
lake = bin_dir / 'lake.exe'
source = root / '.lake/packages/int-fac'
pin = 'd77c21fc89ce983e917282b5b6ba165292a8b0d4'


def run(*args, cwd=root, **options):
    subprocess.run(args, cwd=cwd, check=True, **options)


def prepare():
    if not source.exists():
        run('git', 'init', '-q', source)
        run('git', 'remote', 'add', 'origin', 'https://github.com/gldanoob/int-fac.git', cwd=source)
        run('git', 'fetch', '--depth=1', '--filter=blob:none', 'origin', pin, cwd=source)
        run('git', 'sparse-checkout', 'set', 'formal', cwd=source)
        run('git', 'checkout', '--detach', pin, cwd=source)
    if subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=source, text=True).strip() != pin:
        raise ValueError('Wrong revision of int-fac')
    run(sys.executable, 'formal/short-grh/prepare.py', cwd=source)
    for dep in json.loads((root / 'lake-manifest.json').read_text())['packages']:
        if dep['type'] != 'git':
            continue
        package = source.parent / dep['name']
        if not package.exists():
            run('git', 'init', '-q', package)
            run('git', 'remote', 'add', 'origin', dep['url'], cwd=package)
            run('git', 'fetch', '--depth=1', 'origin', dep['rev'], cwd=package)
            run('git', 'checkout', '--detach', dep['rev'], cwd=package)
    run(lake, 'exe', 'mathlib/cache', 'get')
    run(sys.executable, '-I', 'RestoreGRH.py')
    run(lake, 'build', '--no-build', 'GRH/+Main:olean')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--prepare', action='store_true', help='fetch dependencies and verify cache manifests')
    parser.add_argument('--replay', action='store_true', help='independently replay the transitive proof export')
    args = parser.parse_args()
    os.environ.update(GIT_CONFIG_COUNT='2', GIT_CONFIG_KEY_0='core.autocrlf', GIT_CONFIG_VALUE_0='false',
                      GIT_CONFIG_KEY_1='core.longpaths', GIT_CONFIG_VALUE_1='true', PYTHONUTF8='1',
                      MATHLIB_CACHE_DIR=str(root / '.lake/cache'), LAKE_CACHE_DIR=str(root / '.lake/cache'),
                      MATHLIB_CACHE_GET_URL='https://cache.mathlib.org/mathlib4')
    os.environ.setdefault('LEAN_NUM_THREADS', '12')
    if args.prepare:
        prepare()
    run(lake, 'build', '+Factoring')
    if args.replay:
        with tempfile.TemporaryDirectory(dir=root / '.lake') as directory:
            output = Path(directory) / 'Factoring.ndjson'
            with output.open('wb') as stream:
                run(lake, 'env', 'leanexport', 'Factoring', '--',
                    'Factoring.deterministic_divisor_two_thirds', stdout=stream)
            run(bin_dir / 'con-ron.exe', '--verified', '--jobs=6', output)


if __name__ == '__main__':
    main()
