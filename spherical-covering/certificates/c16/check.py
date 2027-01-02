"""Round-trip a small strip-I prefix; sample the defects with exact arithmetic.

This diagnoses generation/serialization mistakes, not uniform validity.
"""
from fractions import Fraction as F
import json
from pathlib import Path
from tempfile import TemporaryDirectory


def evaluate(folder, coords):
    meta = json.loads((folder / 'strip-1.json').read_text())
    data = (folder / 'strip-1.bin').read_bytes()
    # On {-1,0,1}, the Chebyshev basis and its derivative are integers.
    def table(x):
        p, q = [1, x], [0, 1]
        for _ in range(39):
            q.append(2*p[-1] + 2*x*q[-1] - q[-2])
            p.append(2*x*p[-1] - p[-2])
        return p, q

    (R, _), (tau, _), (Z, dZ) = map(table, coords)
    result = {}
    encoded = bytearray()
    for block in meta['blocks']:
        value = slope = 0
        for d, count in enumerate(block['counts']):
            prev = (-1, -1)
            for _ in range(count):
                off = len(encoded)
                i, j = data[off:off+2]
                k = d-i-j
                a = int.from_bytes(data[off+2:off+18], 'little', signed=True)
                assert a and k >= 0 and prev < (i, j)
                prev = i, j
                encoded.extend((i, j))
                encoded.extend(a.to_bytes(16, 'little', signed=True))
                value += a * R[i] * tau[j] * Z[k]
                slope += 2 * a * R[i] * tau[j] * dZ[k]
        result[block['name']] = F(value, 2**115), F(slope, 2**115)
    assert encoded == data
    return result


def sample(folder, coords):
    p = evaluate(folder, coords)
    r = F(483 + 83*coords[0], 400)
    t, T = F(1 + coords[1], 82), F(1 + coords[2], 2)
    U, u = (r-1/r)/(1-t), r*t
    x = U*T
    s, a = 1-t*x*x, T-u*x
    defects = []
    for name, c, b in [('M', 1-t, 1), ('Q1', 1, 1), ('G', 1-t, 0)]:
        y, yd = p[name]
        yx, yxd = p[name+'x']
        defects += [s*yd - U*(c*x*y-b), s*yx - c*x*y+b,
                    s*yxd - 2*t*U*x*yx - c*(U*y+x*yd)]
        if T == 0 and name == 'G':
            defects.append(y-1)
    P, Q = [(p['M'][0], p['Mx'][0])], [(0, 0)]
    for m in range(1, 4):
        q, qx, y, yx = (p[n][0] for n in (f'Q{m}', f'Q{m}x', f'Y{m}', f'Y{m}x'))
        f = 1+(m-2)*t
        v, vx = P[m-2] if m >= 2 else (0, 0)
        defects += [f*(y+x*q) - T**(m-1) - (m-1)*u*v,
                    f*(yx+q+x*qx) - (m-1)*u*vx]
        if m >= 2:
            z, zx = Q[m-2]
            h, hx = t*a*a+s*u*u, -2*t*u*T
            defects += [s*f*q - a*(1-t)*v - (m-2)*h*z - (u-t*x*T)*T**(m-2),
                        f*(s*qx-2*t*x*q) - (1-t)*(a*vx-u*v)
                        - (m-2)*(h*zx+hx*z) + t*T**(m-1)]
        P.append((T*q+u*y, T*qx+u*yx))
        Q.append((q, qx))
    return max(map(abs, defects))


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required')
    import generate
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        exe = generate.build(folder)
        generate.emit(exe, folder, 1, through=3, workers=1)
        first = [(folder / f'strip-1.{ext}').read_bytes() for ext in ('json', 'bin')]
        generate.emit(exe, folder, 1, through=3, workers=2)
        assert first == [(folder / f'strip-1.{ext}').read_bytes() for ext in ('json', 'bin')]
        error = max(sample(folder, xyz) for xyz in [(-1, -1, -1), (0, 0, 0), (1, 1, 1)])
        assert error < F(1, 10**22), error
        print('Strip I through Q3,Y3: deterministic; max sampled defect', float(error))


if __name__ == '__main__':
    main()
