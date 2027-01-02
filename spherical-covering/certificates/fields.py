"""Verify a dyadic angular field. Run once per field, with assertions enabled."""
import argparse
import json
from pathlib import Path
import sys


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required')
    files = {'bridge63': 'coeff2.json', 'last63': 'coeff.json'}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('field', choices=files)
    parser.add_argument('--workers', type=int, default=2)
    parser.add_argument('--stage', choices=('input', 'support', 'interior', 'all'), default='all')
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('workers must be positive')
    folder = Path(__file__).resolve().parent / args.field
    sys.path.insert(0, str(folder))
    from affine import middle
    from centers import center_test
    from check import K, P, T, approx_bound, encode, run, tensor
    from tails import tails

    with (folder / files[args.field]).open(encoding='ascii') as stream:
        packed = [list(map(tuple, row)) for row in json.load(stream)]
    assert len(packed) == T and all(len(row) == P * K for row in packed)
    values = tensor(packed)
    assert all(x.is_exact() for row in values for x in row)
    assert encode(values) == packed, 'coefficient changed on transfer to worker precision'
    del packed
    approx_bound(values)
    if args.stage in ('support', 'all'):
        center_test(values)
        tails(values)
    if args.stage in ('interior', 'all'):
        middle(run(values, args.workers), args.workers)
    print('PASS', args.field, args.stage)


if __name__ == '__main__':
    main()
