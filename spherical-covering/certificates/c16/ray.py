"""Emit Lean proofs for the three negative-ray Bernstein nets and 16 cells.

Only the integer witnesses cross the trust boundary. Lean recomputes each
net from the literal coefficients, rounds its cell hulls outwards, and
checks both envelope and oriented corner predicates.
"""
from functools import partial
from math import ceil, floor

from certificate import NAMES, emit
from left import DATA, STRIPS, F, check_cell, controls, enclose


write = partial(emit, base='SphericalCovering.AngularLoss.Exterior.C16.Cone.Left')
PREFIX = 'C16Proof.Ray'
ROUND = 10**7


def net(s, head, tail):
    def row(j, k):
        return '⟨' + ', '.join(str(head[i, j][k]) for i in range(4)) + '⟩'

    def record(k):
        return f'⟨{row(0, k)}, {row(1, k)}, {tail[k]}⟩'

    d = s.degree
    offset = 0
    rows = []
    for length in (1, d+1, d+1, d+1, d, d):
        rows.append('[\n    ' + ',\n    '.join(record(k) for k in range(offset, offset+length)) + ']')
        offset += length
    if offset != len(tail):
        raise ValueError('Unexpected Bernstein net size')
    return ',\n  '.join(rows)


def fast_row(module, inputs, ns, tag, j, size):
    # Keep the kernel's reduction cache local to one control, and bound
    # each replay job to three consecutive controls of the long rows.
    deps = [inputs, 'ExteriorConeFastNet']
    parts = []
    cases = []
    for start in range(0, size, 3):
        proofs = []
        for i in range(start, min(size, start+3)):
            lemma = f'control{j}_{i}'
            proofs.append(f'theorem {lemma} : fastControlCheck {tag} {j} {i} data = true'
                          ' := by decide +kernel')
            cases.append(f'  · exact {lemma}')
        if size > 3:
            part = f'{module}Part{start//3}'
            write(part, deps, ns, '\n\n'.join(proofs))
            parts.append(part)
    join = f'''theorem row{j} : ∀ i < length {tag} {j}, fastControlCheck {tag} {j} i data = true := by
  intro i hi
  change i < {size} at hi
  interval_cases i
''' + '\n'.join(cases)
    write(module, parts or deps, ns, join if parts else '\n\n'.join([*proofs, join]))


def strip(s, name, source):
    head, tail = controls(s, source)
    prefix = f'{PREFIX}.{name}'
    ns = f'.{name}'
    tag = '.' + name.lower()
    inputs = prefix + '.Input'
    write(inputs, ['ExteriorConeLeftReplay'], ns, f'''def rows : List (List CubicData) := [
  {net(s, head, tail)}]

def data : Net := ⟨fun j i => ((rows[j]?.getD [])[i]?).getD ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩,0⟩⟩''')
    tests = []
    fast = name != 'First'
    d = s.degree
    for j, size in enumerate((1, d+1, d+1, d+1, d, d)):
        module = f'{prefix}.Row{j}'
        if fast:
            fast_row(module, inputs, ns, tag, j, size)
        else:
            write(module, [inputs], ns,
                  f'theorem row{j} : netCheck {tag} {j} data = true := by decide +kernel')
        tests.append(module)
    for k in range(s.cells):
        lo, hi = enclose(s, k, head, tail)
        lower = [F(floor(x*ROUND), ROUND) for x in lo]
        upper = [F(ceil(x*ROUND), ROUND) for x in hi]
        values, *_ = check_cell(s, k, lower, upper)
        witness = ', '.join(map(str, values))
        module = f'{prefix}.Cell{k}'
        write(module, [inputs], ns, f'''def w{k} : Witness := ⟨{witness}⟩

theorem env{k} : envCheck {tag} {k} (data.box {tag} {k}) w{k} = true := by decide +kernel

theorem corner{k} : cornerCheck {tag} {k} (data.box {tag} {k}) w{k} = true := by decide +kernel''')
        tests.append(module)
    valid = 'fast_valid_of_controls' if fast else 'net_valid'
    rows = '\n'.join(f'    · exact row{j}' for j in range(6))
    cases = '\n'.join(f'    · exact ⟨w{k},env{k},corner{k},by norm_num [Witness.fits, rightRow, w{k}]⟩'
                      for k in range(s.cells))
    write(prefix, tests + ['ExteriorConeRightFinish'], ns, f'''theorem certified : Certified {tag} ∧ RightRanges {tag} := by
  refine certify_both {tag} data ({valid} ?_) ?_
  · intro j hj
    interval_cases j
{rows}
  · intro k hk
    change k < {s.cells} at hk
    interval_cases k
{cases}''')


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required')
    source = DATA.read_text(encoding='utf8')
    for s, name in zip(STRIPS, NAMES, strict=True):
        strip(s, name, source)
    write(PREFIX, [PREFIX + '.' + n for n in NAMES], '', '''theorem certified (s : Strip) : Certified s ∧ RightRanges s := by
  cases s with
  | first => exact First.certified
  | second => exact Second.certified
  | third => exact Third.certified''')


if __name__ == '__main__':
    main()
