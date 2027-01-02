"""Emit C16Proof.Middle from homogeneous.py's fully mirrored Laurent planes.

    python -B certificates/c16/ordinary.py ../.git/covering-build/c16/homogeneous

Decode each compact Sample literal against every signed source lane before
emitting it. Validity and the two row checks are separate Lean obligations.
"""
import argparse
from functools import partial
import json
from pathlib import Path

from certificate import emit, sample_list
from samples import OFFSET, sample


PREFIX = 'C16Proof.Middle'
NS = '.Ordinary'
# Sample.spread adds two shifted copies before masking. At 256 bits
# a carry out of their overlap can enter the next retained lane.
LANE = 320
SIZE = f'80 {LANE-1}'
SHIFT = 117-100
write = partial(emit, base='SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z')


def spread(word, count):
    """Reproduce Sample.spread, including carries, before accepting a row."""
    if count < 2:
        return word
    k = (count-1).bit_length()
    ones = (1 << (LANE << k))-1
    for j in reversed(range(k)):
        h = 1 << j
        mask = ones // ((1 << (LANE*h))-1) * ((1 << (128*h))-1)
        word = (word + (word << ((LANE-128)*h))) & mask
    return word


def verify(literal, data, nt, nz):
    """Invert offset-binary rows, centering, z mirroring and dyadic rescaling."""
    cols, text = literal.removeprefix('⟨').removesuffix(']⟩').split(',[')
    rows = text.split('),(')
    width = int(cols)
    if width != 2*nt+1 or width > 80 or len(rows) != nz+1:
        raise ValueError('Wrong Sample support')
    for k, row in enumerate(rows):
        count, hex_word = row.strip('()').split(',')
        count, word = int(count), int(hex_word, 16)
        if count > width or (count and count % 2 == 0) or word.bit_length() > 128*count:
            raise ValueError('Invalid Sample lane count')
        word = spread(word, count)
        decoded = bytearray(width*16)
        start = nt-count//2
        for i in range(start, start+count):
            value = (word & ((1 << LANE)-1))-OFFSET
            word >>= LANE
            if k == nz:
                value *= 2
            raw, remainder = divmod(value, 1 << SHIFT)
            if remainder:
                raise ValueError('Inexact dyadic transfer')
            decoded[16*i:16*(i+1)] = raw.to_bytes(16, 'little', signed=True)
        if word:
            raise ValueError('Nonzero spill past scattered lanes')
        for j in (k, 2*nz-k) if k != nz else (k,):
            if decoded != data[j*width*16:(j+1)*width*16]:
                raise ValueError(f'Sample differs from source.bin at z mode {j-nz}')


def literal(stream, info):
    nt, nz = info['nt'], info['nz']
    width = 2*nt+1
    stream.seek(info['offset'])
    data = memoryview(stream.read(width*(2*nz+1)*16))
    plane = {}
    for j in range(nz+1):
        pos = ((nz+j)*width+nt)*16
        for i in range(nt+1):
            value = int.from_bytes(data[pos:pos+16], 'little', signed=True)
            pos += 16
            if value or (i == 0 and j == 0):
                # samples.sample doubles the tau center; Sample.mirror doubles
                # the z center. The binary file already contains both signs.
                plane[i, j] = value << (SHIFT-(i == 0)-(j == 0))
    result = sample(plane)
    verify(result, data, nt, nz)
    return result


def sources(folder):
    meta = json.loads((folder / 'source.json').read_bytes())
    if meta['format'] != 'c16-homogeneous-v1' or meta['scale_bits'] != 100:
        raise ValueError('Incompatible homogeneous source')
    planes = {}
    offset = 0
    for p in meta['planes']:
        key = p['name'], p['j']
        if p['offset'] != offset or key in planes or min(p['nt'], p['nz']) < 0:
            raise ValueError(f'Invalid plane metadata for {key}')
        planes[key] = p
        offset += (2*p['nt']+1)*(2*p['nz']+1)*16
    path = folder / 'source.bin'
    if path.stat().st_size != offset:
        raise ValueError('Wrong source.bin length')
    modules = []
    with path.open('rb') as stream:
        for n in range(26):
            body = []
            names = ('M', 'G') if n == 0 else (f'Q{n}', f'Y{n}')
            for name in names:
                terms = []
                for j in range(n or 1):
                    value = literal(stream, planes.pop((name, j)))
                    term = f'src{name}_{j}' if n else f'src{name}'
                    body.append(f'def {term} : Sample := {value}')
                    terms.append(term)
                if n:
                    body.append(f'def src{name} : List Sample := {sample_list(terms)}')
                    check = f'src{name}.all (Sample.valid {SIZE})'
                else:
                    check = f'src{name}.valid {SIZE}'
                body.append(f'theorem valid{name} : {check} = true := by decide +kernel')
            module = f'{PREFIX}.Source{n}'
            write(module, ['ExteriorConeBank'], NS, '\n\n'.join(body)+'\n')
            modules.append(module)
    if planes:
        raise ValueError('Extra homogeneous planes')
    print(f"Verified {len(meta['planes'])} Sample literals against all {offset//16} signed lanes")
    return modules


def bank_rows(label):
    rows = '['+', '.join(f'src{label}{n}' for n in range(1, 26))+']'
    proof = [f'  · change ∀ r ∈ {rows}, r.all (Sample.valid {SIZE}) = true']
    proof.extend(f'    refine List.forall_mem_cons.mpr ⟨valid{label}{n}, ?_⟩' for n in range(1, 26))
    proof.append('    exact List.forall_mem_nil _')
    return rows, '\n'.join(proof)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    modules = sources(parser.parse_args().folder)
    q, qproof = bank_rows('Q')
    y, yproof = bank_rows('Y')
    write(PREFIX+'.Input', modules, NS, f'''def data : Bank := ⟨srcM, srcG,
  {q},
  {y}⟩

theorem valid : data.Valid {SIZE} := by
  refine ⟨validM, validG, ?_, ?_⟩
{qproof}
{yproof}
''')
    rows = []
    for k in range(25):
        module = f'{PREFIX}.Row{k}'
        proofs = [f'theorem {name}{k} : data.{name}Check {SIZE} {k} = true := by decide +kernel'
                  for name in ('yq' if k < 24 else 'y')]
        write(module, [PREFIX+'.Input'], NS, '\n\n'.join(proofs)+'\n')
        rows.append(module)
    ys = '\n'.join(f'    · exact y{k}' for k in range(25))
    qs = '\n'.join(f'    · exact q{k}' for k in range(24))
    write(PREFIX, rows, NS, f'''theorem checked : data.Checked {SIZE} := by
  refine ⟨valid, ?_, ?_⟩
  · intro k hk
    interval_cases k
{ys}
  · intro k hk
    interval_cases k
{qs}
''')


if __name__ == '__main__':
    main()
