"""Emit C16Proof.Seed.{M,N,G} from homogeneous.py's mirrored Laurent planes.

    python -B certificates/c16/seed.py ../.git/covering-build/c16/homogeneous
"""
import argparse
import json
from pathlib import Path

from certificate import emit, sample_list


BASE = 'SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed'
SEEDS = (
    ('M', 'M', 'mass', 'srcM', 0),
    ('N', 'Q1', 'retained', 'srcQ1_0', 1),
    ('G', 'G', 'guide', 'srcG', 0),
)


def literal(stream, plane):
    nt, nz = plane['nt'], plane['nz']
    width = 2*nt+1
    stream.seek(plane['offset'])
    raw = stream.read(16*width*(2*nz+1))
    rows = []
    for j in range(nz+1):
        pos = 16*((j+nz)*width+nt)
        row = []
        for i in range(nt+1):
            # f supplies the z mirror; coeff uses the full reciprocal mode.
            value = int.from_bytes(raw[pos:pos+16], 'little', signed=True)
            row.append(value if i == 0 else 2*value)
            pos += 16
        while row and row[-1] == 0:
            row.pop()
        rows.append(str(row))
    text = sample_list(rows)
    # Decode the exact decimal literal, including omitted zeros and both
    # frequency reflections. No dyadic rescaling: coeff divides by 2^100.
    restored = bytearray()
    parsed = json.loads(text)
    for j in range(-nz, nz+1):
        row = parsed[abs(j)]
        for i in range(-nt, nt+1):
            value = row[abs(i)] if abs(i) < len(row) else 0
            value, rem = divmod(value, 1 if i == 0 else 2)
            if rem:
                raise ValueError('Odd nonconstant reciprocal coefficient')
            restored.extend(value.to_bytes(16, 'little', signed=True))
    if restored != raw:
        raise ValueError(f"Seed {plane['name']} does not reproduce source.bin")
    return text


def proof(name, tag, source):
    return f'theorem checked{name} : check .{tag} rows{name} {source} = true := by decide +kernel'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    folder = parser.parse_args().folder
    meta = json.loads((folder / 'source.json').read_bytes())
    if meta['format'] != 'c16-homogeneous-v1' or meta['scale_bits'] != 100:
        raise ValueError('Incompatible homogeneous source')
    planes = {p['name']: p for p in meta['planes'] if p['j'] == 0}
    with (folder / 'source.bin').open('rb') as stream:
        for name, key, tag, source, index in SEEDS:
            plane = planes[key]
            rows = literal(stream, plane)
            imports = ['ExteriorConeSeedCheck', f'C16Proof.Middle.Source{index}']
            emit(f'C16Proof.Seed.{name}', imports, '.Ordinary', f'''open Laurent.Z.Ordinary

def rows{name} : List (List ℤ) := {rows}

{proof(name, tag, source)}
''', base=BASE)
            print(name, 'verified', (2*plane['nt']+1)*(2*plane['nz']+1), 'signed lanes')
        tilted = literal(stream, planes['Y1'])
    emit('C16Proof.Seed.Weights', ['ExteriorConeSeedEnvelope', 'C16Proof.Middle.Input',
                                   'C16Proof.Seed.M', 'C16Proof.Seed.N'], '.Ordinary',
         f'''open Laurent.Z.Ordinary

def rowsY : Rows := {tilted}

theorem tilted_eq : ((series rowsY : Laurent 80 319) - srcY1_0.plane 80 319).data.charge = 0 := by
  decide +kernel

theorem weights : Weights data rowsM rowsN rowsY := by
  refine ⟨checkedM, ⟨srcQ1_0, rfl, checkedN⟩, tilted_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel
''', base=BASE)
    emit('C16Proof.Seed', ['ExteriorConeBankCompact', 'C16Proof.Middle.Input',
                           'C16Proof.Seed.M', 'C16Proof.Seed.N', 'C16Proof.Seed.G'],
         '.Ordinary', '''open Laurent.Z.Ordinary

theorem inputs (h : data.Checked 80 319) : Laurent.Z.Bank.Inputs data :=
  ⟨h, ⟨rowsM, checkedM⟩, ⟨rowsN, srcQ1_0, rfl, checkedN⟩, ⟨rowsG, checkedG⟩⟩
''', base=BASE)
    emit('C16Proof.Ordinary', ['C16Proof.Seed', 'C16Proof.Middle'], '.Ordinary',
         '''theorem certified : Bank.Inputs data := Cone.Seed.Ordinary.inputs checked
''', base='SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z')
    emit('C16Proof.Assembly', ['C16Proof', 'C16Proof.Ray', 'C16Proof.Output'], '',
         '''open Laurent.Z.Ordinary

theorem remaining_of_enclosures (h : Enclosures) (n : ℕ) (K : ℝ) : Remaining n K :=
  Remaining.of_compact (fun _ hs => Laurent.certified hs) Cone.Left.certified
    (fun _ hs => h.compact hs)
''', base='SphericalCovering.AngularLoss.Exterior.C16')


if __name__ == '__main__':
    main()
