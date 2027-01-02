"""Aquila §14 replay on an exact partition. Build the Schlaefli series once.

python -I -S -B -u cover.py 41 440 420 60 992:1056 ...
Endpoints are in units of 1/1600. Each log can also be recreated by
running its printed command directly with the original solver.
"""
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import pickle
import sys

BASE = Path(__file__).resolve().parent
SOLVER = BASE / 'extended' / 'solver'
assert __debug__, 'assertions required'


def configure(bits):
    # verify_ext initializes the common interval scale at import time.
    sys.argv[1:] = ['--prec=' + str(bits)]
    sys.path.insert(0, str(SOLVER))
    import verify_ext as v
    assert v.iv.P == bits and v.iv.ONE == (1 << bits)
    return v


def initialize(bits, encoded):
    global verifier
    # Delay importing orth3 until the correct precision is installed.
    verifier = configure(bits)
    family = pickle.loads(encoded)
    # Same constructor arguments, same exact coefficients. The three
    # per-point memo dictionaries are local to each spawned process.
    def prepared(n, bot, top, order, cache):
        assert (n, bot, top, order, cache) == (family.kmax, F(-1,n), F(975,1000), family.J, None)
        return family
    verifier.FamP = prepared


def run(n, bits, order, chi, a, b):
    args = [str(n), str(F(a,1600)), str(F(b,1600)), '--zones=1', f'--nchi={chi}',
            '--ref=2', '--ncell=32000', f'--prec={bits}', f'--J={order}', '--target=0.002', '--stop=1']
    path = BASE / f'n{n}_{a}_{b}_{chi}.log'
    with path.open('x', encoding='ascii') as out:
        def log(*args):
            print(*args, file=out, flush=True)
        log('python -I -S -B -u extended/solver/verify_ext.py', *args)
        _, o = verifier.options(args)
        ok = verifier.run(n, F(a,1600), F(b,1600), o, log)
    return path.name, ok, path.read_text().splitlines()[-1]


if __name__ == '__main__':
    n, bits, order, chi = map(int, sys.argv[1:5])
    intervals = [tuple(map(int, s.split(':'))) for s in sys.argv[5:]]
    assert intervals and all(0 < a < b < 1600 for a,b in intervals)
    assert (BASE / 'extended' / 'pat' / f'patterns_n{n}.json').is_file()
    for line in (BASE/'inputs.sha256').read_text().splitlines():
        digest, path = line.split()
        assert sha256((BASE/path).read_bytes()).hexdigest() == digest, path
    v = configure(bits)
    print('Computing exact common interval series for', n, bits, order, flush=True)
    fam = v.FamP(n, F(-1,n), F(975,1000), order, cache=None)
    print('Centres:', len(fam.centres), flush=True)
    with ProcessPoolExecutor(max_workers=min(len(intervals), 2), initializer=initialize, initargs=(bits, pickle.dumps(fam))) as pool:
        jobs = [pool.submit(run, n, bits, order, chi, a, b) for a,b in intervals]
        success = True
        for job in as_completed(jobs):
            path, ok, summary = job.result()
            print(path, ok, summary, flush=True)
            success &= ok
    sys.exit(0 if success else 1)
