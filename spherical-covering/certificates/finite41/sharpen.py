"""Prepare an isolated copy for the stronger §14 mean and column estimates.
Run python -I -S -B sharpen.py from finite41, then use sharp/cover.py.
The original verifier, source manifest and records remain unchanged.
"""
from hashlib import sha256
from pathlib import Path
from shutil import copyfile

base = Path(__file__).resolve().parent
out = base / 'sharp'
target = Path('extended/solver/conc3.py')
assert __debug__


def refine(text):
    old = '                if not self.sharp and not r.k10.lo > e_k1.hi:'
    new = '''                if self.sharp:
                    # Mean only: |bar ell - ell_0 1|² <= -ell'_0 Delta/C.
                    # B_i <= Delta'/C h0; z_i >= -eta h0.
                    if (fac.sqr() / Qc + eta).hi <= cv(1).lo:
                        e_ell = e_ell.mini((-r.lp0 * Delta / r.C).sqrt().upper())
'''
    assert text.count(old) == 1
    text = text.replace(old, new + old)
    old = '                    beta = (r.k10 * S - e_km * S.sqrt() if self.sharp else q1 * S) + q2 * x2 - q3 * x'
    new = '''                    # 0 <= w_i/eps² <= 1 and sum = S in [1,2].
                    cost = e_km * (1 + (S-1).sqr()).sqrt()
                    beta = (r.k10 * S - cost if self.sharp else q1 * S) + q2 * x2 - q3 * x
                    if self.sharp:
                        # Keep q2*x² - q3*x together, via its support at the midpoint.
                        u = I((x.lo+x.hi)//2, (x.lo+x.hi)//2)
                        beta = beta.maxi(r.k10 * S - cost + (2*q2*u-q3)*x - q2*u.sqr())'''
    assert text.count(old) == 1
    return text.replace(old, new)


lines = []
for row in (base / 'inputs.sha256').read_text().splitlines():
    digest, name = row.split()
    path = Path(name)
    data = (base / path).read_bytes()
    assert sha256(data).hexdigest() == digest
    if path == target:
        assert digest == '49e6a8394307cfd5a75c6e0e44591f1668af99df4f733057260e620a06fac612'
        data = refine(data.decode()).encode()
    dst = out / path
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(data)
    lines.append(f'{sha256(data).hexdigest()}  {name}\n')
assert (out / target).read_bytes() != (base / target).read_bytes()
for path in (base / 'extended/pat').glob('patterns_n*.json'):
    copyfile(path, out / 'extended/pat' / path.name)
copyfile(base / 'cover.py', out / 'cover.py')
(out / 'inputs.sha256').write_text(''.join(lines), encoding='ascii')
print('Prepared', out, sha256((out / target).read_bytes()).hexdigest())
