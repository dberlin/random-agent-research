"""Emit checked 44-bit C16 moments from the homogeneous source.

python -B certificates/c16/moment_approx.py ../.git/covering-build/c16/homogeneous
Pass --all for the full bank, or --plane Q12:4 (repeatable) for a subset.
"""
import argparse
import json
from pathlib import Path

from certificate import NAMES, emit, sample_list
from contract_check import Bank, D1, D2, NM, NZ, UNIT, ticks
from left import STRIPS
from seed import literal


BASE = 'SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.Moments'
PREFIX = 'C16Proof.Moments'
WIDTH, STRIDE = 224, 53
PILOT = [('M', 0), ('Q1', 0), ('Y1', 0)]


def packed(q):
    # There are two copies even at tau frequency zero. Only tau is mirrored.
    word = 0
    for k, row in enumerate(q):
        for i, raw in enumerate(row):
            v = int(raw)
            if not -(1 << 62) < v < (1 << 62):
                raise OverflowError('moment exceeds contract_check input range')
            if v:
                center = STRIDE*k+NM-1
                word += (v << (WIDTH*(center-i))) + (v << (WIDTH*(center+i)))
    return word


def cache(poly):
    if poly.d != 1 << 100 or poly.p.shape[0] > 72 or poly.p.shape[1] > 36:
        raise ValueError('unsupported moment source')
    norms, errors = [], []
    for weights in (None, D1, D2):
        q, norm, error = ticks(poly.p, poly.d, NZ, NM, weights)
        # ticks reports the error in 2^-44 units; cache in source units.
        numerator = error * (poly.d // UNIT)
        if numerator.denominator != 1:
            raise ArithmeticError('inexact error rescaling')
        norms.append(int(norm))
        errors.append(numerator.numerator)
    word = packed(q)
    budget = 2*norms[0]
    if budget > 1 << 76:
        raise OverflowError(f'packed mass budget is {budget.bit_length()} bits')
    ctor, word = ('Int.ofNat', word) if word >= 0 else ('Int.negSucc', -word-1)
    chunks = []
    while word:
        word, part = divmod(word, 1 << 4096)
        chunks.append(hex(part))
    signed = f'{ctor} (Moment.join {sample_list(chunks)})'
    return f'⟨{signed}, {", ".join(map(str, norms + errors))}⟩', budget


def source_rows(stream, plane):
    words = []
    for row in json.loads(literal(stream, plane)):
        if len(row) > 36 or any(abs(v) >= 1 << 128 for v in row):
            raise OverflowError('unsupported signed row')
        words.append(hex(sum((v+(1 << 128)) << (129*i) for i, v in enumerate(row))))
    return sample_list(words)


def generate(bank, stream, name, j):
    plane = bank.planes[name, j]
    rows = source_rows(stream, plane)
    cell, budget = cache(bank.get(name, j))
    if name in ('M', 'G'):
        tag = name
        value = f'v.{name}'
        proof = 'v.mass' if name == 'M' else 'v.guide'
    else:
        tag = f'{name}_{j}'
        value = f'(v.{name[0]} {name[1:]} {j})'
        proof = f'(v.{name[0].lower()} {name[1:]} {j})'
    text = f'''def rows{tag} : Cone.Seed.Rows := Moment.rows {rows}

def cache{tag} : Moment.Cache := {cell}

def moment{tag} : Moment := cache{tag}.value

theorem source{tag} : Moment.check rows{tag} src{tag} = true := by decide +kernel

theorem cached{tag} : cache{tag}.same rows{tag} = true := by decide +kernel

theorem correct{tag} {{u : ℂ}} {{τ : ℝ}} (v : Laurent.Z.Bank.Decodes data 80 319 u)
    (hu : ‖u‖ = 1) (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) : moment{tag}.Correct u {value} := by
  rw [moment{tag}, Moment.Cache.eq cached{tag}]
  exact Moment.correct hu he source{tag} {proof}
'''
    return tag, text, budget


def block(bank, stream, keys, module=None):
    parts = []
    maximum = 0
    for key in keys:
        tag, text, budget = generate(bank, stream, *key)
        maximum = max(maximum, budget)
        parts.append(text)
    if module is None:
        module = f'{PREFIX}.{tag}'
        print(module, 'packed budget', maximum, 'bits', maximum.bit_length())
    emit(module, ['ExteriorConeMomentApprox', 'C16Proof.Middle.Input'], '',
         'open Laurent.Z.Ordinary\n\n' + '\n'.join(parts), base=BASE)
    return maximum


def family(label, start, stop, previous):
    rows = [sample_list([f'moment{label}{n}_{j}' for j in range(n)])
            for n in range(start+1, stop+1)]
    values = f'(({label}Rows[k-{start+1}]?.getD [])[j]?.getD zeroMoment)'
    prefix = ''
    if previous:
        values = f'if k ≤ {start} then {previous}.moments.{label} k j else {values}'
        prefix = f'''    by_cases ho : k ≤ {start-1}
    · intro j hj
      change ({label} (k+1) j).Correct _ _
      rw [{label}, ite_eq_left (by omega : k+1 ≤ {start})]
      exact ({previous}.correct v hu he a).{label} k ho j hj
    have hlo : {start} ≤ k := by omega
'''
    declarations = f'''def {label}Rows : List (List Moment) := {sample_list(rows)}

def {label} (k j : ℕ) : Moment := {values}'''
    steps = []
    for n in range(start+1, stop+1):
        steps.append('    · intro j hj\n      interval_cases j')
        steps.extend(f'      · exact correct{label}{n}_{j} v hu he' for j in range(n))
    proof = f'''  · intro k hk
    change k ≤ {stop-1} at hk
{prefix}    interval_cases k
''' + '\n'.join(steps)
    return declarations, proof


def aggregate(name, modules, start, stop, previous):
    q, hq = family('Q', start, stop, previous)
    y, hy = family('Y', start, stop, previous)
    imports = ['ExteriorConeColumnChunks'] + modules
    if previous:
        imports.append(f'{PREFIX}.{previous}')
    emit(f'{PREFIX}.{name}', imports, f'.{name}', f'''open Laurent.Z.Ordinary

def zeroMoment : Moment := ⟨0, fun _ => 0, fun _ => 0⟩

{q}

{y}

def moments : MomentPack := ⟨momentG, momentM, Q, Y⟩

theorem correct {{u : ℂ}} {{τ : ℝ}} (v : Laurent.Z.Bank.Decodes data 80 319 u)
    (hu : ‖u‖ = 1) (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (a : ℝ) :
    moments.Correct u a (degree .{name.lower()}) v.G v.M v.Q v.Y := by
  refine ⟨correctG v hu he, correctM v hu he, ?_, ?_, v.guide.differentiable a,
    v.mass.differentiable a, fun k _ j _ => (v.q (k+1) j).differentiable a,
    fun k _ j _ => (v.y (k+1) j).differentiable a⟩
{hq}
{hy}
''', base=BASE)


def full(bank, stream):
    start, previous = 0, None
    visited = set()
    for strip, name in zip(STRIPS, NAMES):
        stop = strip.degree+1
        keys = [] if previous else [('M', 0), ('G', 0)]
        keys.extend((f'{label}{n}', j) for n in range(start+1, stop+1)
                    for label in 'QY' for j in range(n))
        # Balance the modules so a small remainder never costs a full import.
        count = (len(keys)+6)//12
        modules = []
        maximum = 0
        for i in range(count):
            module = f'{PREFIX}.{name}.B{i:02d}'
            chunk = keys[i*len(keys)//count:(i+1)*len(keys)//count]
            maximum = max(maximum, block(bank, stream, chunk, module))
            modules.append(module)
        aggregate(name, modules, start, stop, previous)
        print(name, len(keys), 'new planes in', count, 'blocks; maximum budget bits',
              maximum.bit_length())
        visited.update(keys)
        start, previous = stop, name
    if visited != bank.planes.keys():
        raise ValueError('unexpected source planes')
    emit(PREFIX, [f'{PREFIX}.{previous}'], '', '', base=BASE)


def plane_key(arg):
    name, _, j = arg.partition(':')
    return name, int(j or '0')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--all', action='store_true')
    group.add_argument('--plane', action='append', type=plane_key)
    args = parser.parse_args()
    meta = json.loads((args.folder/'source.json').read_bytes())
    if meta['format'] != 'c16-homogeneous-v1' or meta['scale_bits'] != 100:
        raise ValueError('incompatible homogeneous source')
    bank = Bank(args.folder)
    with (args.folder/'source.bin').open('rb') as stream:
        if args.all:
            full(bank, stream)
        else:
            for key in args.plane or PILOT:
                block(bank, stream, [key])


if __name__ == '__main__':
    main()
