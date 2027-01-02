"""Generate signed transpose certificates for the C16 ordinary slabs.

python -B certificates/c16/reference.py ../.git/covering-build/c16/homogeneous/slabs --strip First --channel U

The shared witness stores one τ line in ordinary Chebyshev R,T modes at
scale 2^50. Its two encodings are checked against Slab.Table and the exact
words consumed by the integer product comparison, respectively.
"""
import argparse
import json
from pathlib import Path

from certificate import NAMES, emit
from restrict_check import slab


BASE = 'SphericalCovering.AngularLoss.Exterior.C16.Cone.Reference.Ordinary'
DIRECT = ('M', 'V', 'G')
CHANNELS = ('U', 'Column', 'Auxiliary', *DIRECT)
DEGREE = dict(zip(NAMES, (11, 18, 25)))


def lines(data, i, j):
    if i >= 10 or j >= 16:
        return [[] for _ in range(32)]
    rows = []
    for k in range(32):
        coeff = list(map(int, data[k, i, :, j]))
        row = coeff[:0:-1]+[2*coeff[0]]+coeff[1:]
        while row and row[-1] == 0:
            row.pop()
        rows.append(row)
    return rows


def witness(row):
    if not row:
        return '0'
    assert all(abs(x) < 1 << 63 for x in row)
    return hex(sum((x+(1 << 63)) << (64*l) for l, x in enumerate((row[11:]+[0]*12)[:12])))


def reference(rows):
    words = [sum(x << (224*l) for l, x in enumerate(row)) for row in rows]
    while words and not words[-1]:
        words.pop()
    return words


def check_slab(words, grid, i):
    for k, source in enumerate(words):
        word = 0
        for j, rows in enumerate(grid):
            tau = sum(x << (128*l) for l, x in enumerate(rows[k]))
            word += (tau << (3200*(15+j)))+(tau << (3200*(15-j)))
        if i == 0:
            word *= 2
        if word != int(source[i], 16):
            raise ArithmeticError(f'Original slab does not match at k={k}, i={i}')


def dispatch(name, arg, domains, default):
    cases = '\n'.join(f'  | {i} => {rhs}' for i, rhs in enumerate(domains))
    return f'{name} :=\n  match {arg} with\n{cases}\n  | _ => {default}\n'


def emit_block(strip, name, folder):
    source = folder/strip.lower()
    data = slab(source, name)
    words = json.loads((source/f'{name}.json').read_bytes())
    d = 0 if name in DIRECT else DEGREE[strip]
    ns = f'.{strip}.{name}'
    mod = f'C16Proof.Reference{ns}'
    table = f'Slab.Ordinary.{strip}.table{name}'
    parts = []
    for i in range(10):
        grid = [lines(data, i, j) for j in range(min(d, 15)+1)]
        check_slab(words, grid, i)
        refs = [reference(rows) for rows in grid]
        body = []
        for j, rows in enumerate(grid):
            if refs[j]:
                literal = ',\n   '.join(witness(row) for row in rows)
                body.append(f'def tau{i}_{j} : List ℕ :=\n  [{literal}]\n')
        choices = [f'expand ((tau{i}_{j}[k]?).getD 0)' if z else '[]' for j, z in enumerate(refs)]
        if any(refs):
            body.append(dispatch(f'def line{i} (j k : ℕ) : List ℤ', 'j', choices, '[]'))
            chunks = ['wordOfRows ['+',\n     '.join(map(hex, r))+']' if r else '0' for r in refs]
            body.append(dispatch(f'def ref{i} (j : ℕ) : ℤ', 'j', chunks, '0'))
        else:
            body.append(f'def line{i} (_j _k : ℕ) : List ℤ := []\n')
            body.append(f'def ref{i} (_j : ℕ) : ℤ := 0\n')
        part = f'{mod}.Radius{i}'
        emit(part, ['ExteriorConeReferenceGrid'], ns, '\n'.join(body), base=BASE)
        parts.append(part)
    grid = dispatch('def ticks (j i k : ℕ) : List ℤ', 'i',
                    (f'line{i} j k' for i in range(10)), '[]')
    ref = dispatch('def word (j i : ℕ) : ℤ', 'i', (f'ref{i} j' for i in range(10)), '0')
    body = grid+'\n'+ref+'\ndef reference (j i : ℕ) : Ops.Data 53 223 := output (word j i)\n'
    emit(f'{mod}.Input', [*parts, f'C16Proof.Slabs.{strip}.{name}'], ns, body, base=BASE)
    proofs = []
    for i in range(14):
        body = ''
        if i < 10:
            body += f'''theorem old{i} (k : ℕ) (hk : k < 32) : checkOld ticks {d} {table} k {i} = true := by
  have h : (List.range 32).all (fun l => checkOld ticks {d} {table} l {i}) = true := by decide +kernel
  exact List.all_eq_true.mp h k (List.mem_range.mpr hk)

'''
        body += f'''theorem new{i} (j : ℕ) (hj : j ≤ {d}) : checkNew ticks reference j {i} = true := by
  have h : (List.range {d+1}).all (fun l => checkNew ticks reference l {i}) = true := by decide +kernel
  exact List.all_eq_true.mp h j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
'''
        proof = f'{mod}.Check{i}'
        emit(proof, [f'{mod}.Input'], ns, body, base=BASE)
        proofs.append(proof)
    old = '\n'.join(f'  · exact old{i} k hk' for i in range(10))
    new = '\n'.join(f'  · exact new{i} j hj' for i in range(14))
    body = f'''theorem checkedOld : ∀ k < 32, ∀ i < 10, checkOld ticks {d} {table} k i = true := by
  intro k hk i hi
  interval_cases i
{old}

theorem checkedNew : ∀ j ≤ {d}, ∀ i < 14, checkNew ticks reference j i = true := by
  intro j hj i hi
  interval_cases i
{new}

noncomputable section
open Finset Contraction

theorem realizes {{u v : ℂ}} {{X T : ℝ}} {{z : ℕ → ℂ}}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ht : v+v⁻¹ = 2*((2*T-1:ℝ):ℂ))
    (hz : Slab.Decodes u v X {table} z) :
    ∃ p : ℕ → ℕ → Plane,
      (∀ j ≤ {d}, ∀ i < 14, Ops.Models (reference j i) (p j i) ∧ Plane.Box (p j i) 53 36) ∧
      ∀ x, Slab.poly z x = ∑ j ∈ range {d+1}, ∑ i ∈ range 14,
        cheb X i * cheb (2*T-1) j * (spatial (p j i) u 26 x / 2^50) :=
  sound checkedOld checkedNew hu hv ht hz

end
'''
    emit(mod, ['ExteriorConeReference', *proofs], ns, body, base=BASE)
    print(f'{mod}: all 320 signed source blocks matched')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--strip', choices=NAMES)
    parser.add_argument('--channel', choices=CHANNELS)
    args = parser.parse_args()
    for strip in ([args.strip] if args.strip else NAMES):
        for channel in ([args.channel] if args.channel else CHANNELS):
            emit_block(strip, channel, args.folder)


if __name__ == '__main__':
    main()
