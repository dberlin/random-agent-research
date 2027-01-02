"""Read generate.py's sparse records and emit compact Laurent.Sample literals.

    python3 samples.py OUT/strip-1.json M

Each entry in the emitted list is one coefficient in increasing T degree.
Its rows are ordered from the highest reciprocal mode down to zero. Within
each row (count, word), 128-bit offset-binary lanes run from the negative
to the positive radius frequency. The zero mode occurs twice in the
symmetric sum. Storing the count avoids a bit-length scan in the kernel.
"""
import argparse
import json
from pathlib import Path


OFFSET = 1 << 127


def planes(path, name):
    meta = json.loads(path.read_bytes())
    if meta['format'] != 'c16-le18-v1' or meta['scale_bits'] != 115:
        raise ValueError('Incompatible C16 data')
    with path.with_suffix('.bin').open('rb') as stream:
        for block in meta['blocks']:
            if block['name'] != name:
                stream.seek(18 * sum(block['counts']), 1)
                continue
            result = [{} for _ in block['counts']]
            for d, count in enumerate(block['counts']):
                prev = (-1, -1)
                for _ in range(count):
                    record = stream.read(18)
                    if len(record) != 18:
                        raise EOFError('Short C16 record')
                    i, j = record[:2]
                    if i+j > d or (i, j) <= prev:
                        raise ValueError('Invalid C16 order')
                    prev = i, j
                    result[d-i-j][i, j] = int.from_bytes(record[2:], 'little', signed=True)
            return result
    raise ValueError(f'Block not found: {name}')


def sample(plane):
    cols = 2 * max((i for i, _ in plane), default=0) + 1
    heights = {}
    for i, j in plane:
        heights[j] = max(heights.get(j, 0), i+1)
    rows = []
    for j in range(max(heights, default=0), -1, -1):
        value = 0
        radius = heights.get(j, 1) - 1
        count = 2 * radius + 1 if j in heights else 0
        for lane in reversed(range(count)):
            i = abs(lane - radius)
            numerator = plane.get((i, j), 0) * (2 if i == 0 else 1)
            if not -OFFSET < numerator < OFFSET:
                raise OverflowError('Radius coefficient exceeds the signed lane')
            value = (value << 128) + OFFSET + numerator
        rows.append(f'({count},{hex(value)})')
    return f'⟨{cols},[{",".join(rows)}]⟩'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('metadata', type=Path)
    parser.add_argument('block')
    args = parser.parse_args()
    print('[', ',\n'.join(map(sample, planes(args.metadata, args.block))), ']')
