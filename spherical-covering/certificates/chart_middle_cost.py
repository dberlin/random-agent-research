"""Emit the middle signed-cost kernel check for a specified radius row and price slab.

The solver proposes boxes only. The Lean proof checks the quartic samples, signed
contractions, radial multiplier, graph prices, and both endpoints of the lead.
The separate moment and concentration obligations are not certified here.
"""
import argparse
import sys
from pathlib import Path

from chart_middle import bands, emit


UNIT = 1 << 80


def setup(n):
    # The historical exit module takes its grid denominator from argv[5].
    sys.path.insert(0, str(Path(__file__).parent / ('upper100' if n == 100 else 'low63')))
    sys.argv[1:] = [str(n), '0', '0', '0', '40']
    import price
    if n in (98, 99):
        price.ctx.prec = 704
        price.pi = price.A.pi()

        def advance(c, r, u, initial):
            poly, bounds = price.step(c, r, 420, initial)
            h = abs(u)
            if not h < price.A('.35'):
                raise ArithmeticError('invalid propagation step')
            tail = h**421/(1-h)
            return [p(u)+price.A(0, m*tail) for p, m in zip(poly, bounds)]

        price.advance = advance
    import band
    from graph4 import set_partitions
    # Ask the same recurrence for each uncontracted cubic pattern. Do not
    # precombine signs: Lean performs the Möbius cancellation on the boxes.
    patterns = sorted({tuple(sorted((r.count(i) for i in set(r)), reverse=True))
                       for r in set_partitions(6)}, reverse=True)
    price.ALL3 = patterns
    price.COUNT3 = dict.fromkeys(patterns, 8)
    price.KAPPA3 = {p: {p: 1} for p in patterns}
    return band, patterns


def upper(x):
    return int((x*UNIT).upper().ceil().unique_fmpz())


def box(x):
    return f'⟨{-upper(-x)}/{UNIT}, {upper(x)}/{UNIT}⟩'


def certificate(n, k, j, i, t):
    band, patterns = setup(n)
    A = band.A
    N = 160 if n == 100 else 180
    over = A('.1') if n == 100 else A('.15')
    prices = band.prices(k, k+2)
    _, price = next(prices)
    cost = band.concentration(price, k)
    if i == 4:
        _, price = next(prices)
        lo, hi = A(k+1), A(k+1)+over
    else:
        lo, hi = k+A(i)/4, k+A(i+1)/4
    c0, c1 = price.moments(band.segment(lo, hi))
    p, q = band.pair(t)
    e, ell = (box(p*y-x/2) for x, y in zip(c0[:2], c1[:2]))
    raw = [box(q*y-x/6) for x, y in zip(c0[2:], c1[2:], strict=True)]
    ticks = A(1)/UNIT
    delta = upper(cost[-2])
    x = A(n-2).sqrt()*j/N
    y = A(n-2).sqrt()*(j+1)/N
    rad = upper(band.radius(cost, x, y))
    R = rad*ticks
    m = R.min((n-k+n*delta*ticks)/(n-1))
    z = ((1-4/A(n))*R**2+m**2).sqrt()
    factor = n*(n+2)*(n+4)*(n+6)*(A(n)/k)**4
    factor *= (1+(n-k)/(A(n+1)*k))**(A(n)/2)*(1-n*delta*ticks/k)**(-A(n+8)/2)
    print('''module
public import ChartMiddleCost
@[expose] public section
namespace SphericalCovering.ChartMiddle
set_option maxRecDepth 8000
set_option maxHeartbeats 24000000
''')
    emit(n, k)
    print(f'''namespace N{n}K{k}.R{j}S{i}T{t}

def cubes : Cost.Pattern → Cost.Box''')
    for pattern, val in zip(patterns, raw, strict=True):
        print(f'  | {list(pattern)} => {val}')
    print(f'''  | _ => ⟨0,0⟩

def row : Cost.Data :=
  ⟨{rad}/{UNIT}, {upper(y)}/{UNIT}, {upper(z)}/{UNIT},
    {delta}/{UNIT}, {upper(factor)}/{UNIT}, {t},
    {e}, {ell}, cubes⟩

theorem hat_pass : valid {n} (ChartMiddle.top {n} {k}) hats = true := by
  rw [show ChartMiddle.top {n} {k} = N{n}K{k}.top by norm_num [ChartMiddle.top, over, N{n}K{k}.top]]
  exact checked

theorem pass : Cost.valid {n} {k} {N} {j} hats row = true := by decide +kernel

theorem compressed (a : Fin 4 ↪ Fin {n}) : Cost.Compressed row a {k} {N} {j} hats :=
  Cost.sound pass (by decide) a

theorem comparison (a : Fin 4 ↪ Fin {n}) :
    let b := row.band a {k} {N} {j} hats
    b.input.radialFactor * b.quartic + b.cubic < min (b.second b.a) (b.second b.b) :=
  Cost.comparison pass (by decide) a

end N{n}K{k}.R{j}S{i}T{t}
end SphericalCovering.ChartMiddle''')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('n', type=int, choices=range(46, 101))
    p.add_argument('k', type=int)
    p.add_argument('j', type=int, help='zero-based row')
    p.add_argument('i', type=int, choices=range(5), help='quarter index or 4 for overhang')
    p.add_argument('t', type=int, choices=range(5, 21), help='twice the tangent argument')
    args = p.parse_args()
    if args.k not in bands(args.n) or not 0 <= args.j < (160 if args.n == 100 else 180):
        p.error('not a valid unit band or row')
    certificate(**vars(args))


if __name__ == '__main__':
    main()
