"""Propose a Lean high-chart card and signed plan for a clipped panel.

Usage: python -B certificates/chart_high_frame.py 101 44 > ChartHighFrame101I44.lean
Use --caps to emit the second module closing the nine cap-only quotients.
For a batch, prices(n, indices) streams the Schlaefli propagation once in
increasing order. Pass each result to propose with a shared Envelope(n).
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil, floor, log2, sqrt
import sys

from chart_high_mesh import A, B, N, S, Envelope, Planner, Price, charts, concentration, frame
from chart import center
from jet import targets
from terminal import comparison
from verify import start


def up(x, scale=10**9):
    return F(ceil(float(x)*scale)+1, scale)


def down(x, scale=10**9):
    return F(floor(float(x)*scale)-1, scale)


def arb(x):
    return A(x.numerator)/x.denominator


def interval(n, i, path):
    mid = 1000+4*i*(n-1)
    l = F(max(mid-2*(n-1), 1000*start(n)), 1000)
    u = F(min(mid+2*(n-1), targets(n)), 1000)
    if not l < u:
        raise ValueError('empty clip')
    for step in path:
        if step == '0':
            u = (l+u)/2
        elif step == '1':
            l = (l+u)/2
        else:
            raise ValueError('a split path uses only 0 and 1')
    return mid, l, u


def prices(n, indices):
    mids = {1000+4*i*(n-1): i for i in indices}
    for _, mid, data in charts([n], {n: list(mids)}):
        half = A(2*(n-1))/1000+A('.09')
        order = ceil((.80*n+115)/log2(mid/(2000*float(half))))
        yield mids[mid], Price(n, mid, data, order, half)


def module_name(n, i, path):
    return f'ChartHighFrame{n}I{i}'+('P'+path if path else '')


def caps(n, i, path):
    _, left, right = interval(n, i, path)
    namespace = module_name(n, i, path)
    print(f'''module

public import {namespace}
public import ChartHighTemplateQuotients

@[expose] public section
namespace SphericalCovering.{namespace}
open ChartHighTemplate ChartHighQuotient ChartGaussian.Moments.Mass.Taylor.JetBall

set_option maxRecDepth 30000 in
theorem caps : card.site = true ∧ card.massOK = true ∧ card.capOK = true ∧ card.psiOK = true := by
  decide +kernel

theorem checked_of_price {{order : ℕ}} (path : PricePath card.n order card.center) {{P Q : Model}}
    (hp : P.Fits ((Card.data (Card.affine_of_valid valid) path).input.price.row true))
    (hq : Q.Fits ((Card.data (Card.affine_of_valid valid) path).input.price.row false))
    (hd : card.deltaOK P Q = true)
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked {n} ({left}) ({right}) :=
  checked card.psi path (Card.quotients caps.1 caps.2.1 caps.2.2.1 caps.2.2.2 hp hq hd) rows

end SphericalCovering.{namespace}''')


@dataclass
class Clip:
    price: Price
    i: int
    path: str
    left: F
    right: F
    c: F
    v: F
    U: F
    drift: F
    boxes: tuple
    charge: F
    budget: tuple
    coeff: list


def clip(n, i, path, p, env):
    mid, left, right = interval(n, i, path)
    assert p.n == env.n == n and (1000*p.k).contains(mid)
    k, w = (left+right)/2, (right-left)/2
    state, pars = concentration(p, arb(k), arb(w))
    proposal = env.bound(arb(k), arb(w), state, pars, len(path))
    c, v, *_ = center(n, arb(k))
    c = F(int((c*10**18).mid().floor().unique_fmpz()), 10**18)
    v = F(int((v*arb(w)*10**18).mid().floor().unique_fmpz()), 10**18)
    h, ell, C, gap, ref, _, lo, hi = frame(state)
    H, L, k1, k2 = ref
    delta = up(float(pars[-1])*1.01)
    b = down(F(k2.lo*S, H.hi*gap.hi))
    upper = up(F(k2.hi*S, H.lo*gap.lo))
    curvature = F(C.lo*h.lo**2, S**3)*b
    eta = up(sqrt(delta/curvature))
    e = up(sqrt(upper*delta*S/C.lo))
    loss = eta
    for _ in range(2):
        loss = min(loss, delta/(4*curvature*(1-loss)))
    charge = up(delta/(1-loss))
    loss_root, dim_root = up(sqrt(delta*S/C.lo)), up(sqrt(n))
    drift = up(((loss_root+dim_root*e)*S/(n*ell.lo))**2)
    U = up(right+n*drift)
    mu = B(floor((n-U)*S/(n-1)), ceil((n-left)*S/(n-1)))
    # Recover the pruning targets from the original chart; use the rounded
    # frame, not those targets, for every component comparison below.
    fac, _, nu, *_ = map(float, pars)
    units = [float(state[7].lower()), 2*sqrt(k1.lo/S)/nu, sqrt(k1.lo/S), n*k1.lo/S]
    coeff = [float(proposal[j])*unit/fac for j, unit in zip((0, 3, 4, 5), units)]
    return Clip(p, i, path, left, right, c, v, U, drift, (h, ell, C, gap, *ref, mu, lo, hi),
                charge, (delta, b, upper, e, eta, loss_root, dim_root), coeff)


def join(clips):
    f = clips[0].boxes
    for c in clips[1:]:
        g = c.boxes
        f = (*[x.join(y) for x, y in zip(f[:9], g[:9])], min(f[9], g[9]), max(f[10], g[10]))
    return f


def plan(env, clips, pad, stride=8):
    h, ell, C, gap, H, L, k1, k2, mu, lo, hi = join(clips)
    planner = Planner(env, (h, ell, C, gap, (H, L, k1, k2), mu, lo, hi), stride)
    low = floor((2*clips[0].left/env.n-1)*N)
    charge = max(c.charge for c in clips)
    coeff = [max(xs) for xs in zip(*(c.coeff for c in clips))]
    z = min(50*S, (7*S//8-h.hi)*S//gap.hi-1)
    a, b0 = max(0, lo-pad), hi+max(pad, 76)
    targets0 = planner.derivative(a, b0)[1]
    coeff = [max(x*1.02, t*1.01) for x, t in zip(coeff, targets0)]
    while True:
        try:
            leaves = planner.plan(coeff, low, a, b0)
            break
        except ValueError as exc:
            _, _, direct = exc.args[0]
            if not direct:
                raise
            coeff = [max(x, t*1.01) for x, t in zip(coeff, direct[1])]
    coeff = [ceil(x*S) for x in coeff]
    errors = [ceil(x*sqrt(charge))+2 for x in coeff]
    return low, charge, leaves, coeff, z, errors


def cost(c, errors):
    n = c.price.n
    _, ell, _, _, _, L, k1, _, _, _, _ = c.boxes
    delta, _, _, e, *_ = c.budget
    op, root = up(sqrt(2*(1-1/n))), down(sqrt(k1.lo/S))
    ek, el, et, ej = errors
    costs = [up(F(ek, k1.lo)), up(-F(L.lo*ell.lo, S*k1.hi)), up(op*L.hi*e/k1.lo),
             up(op*el/(2*S*root)), up(et/(S*root)), up(F(ej, n*k1.lo))]
    margin = comparison(n, arb(c.left), arb(c.U), list(map(arb, [*costs, c.drift, delta])),
                        c.price.moments(arb(c.left).union(arb(c.U))), 92, [A('.81'), A('1.33')])[0]
    return [*costs, op, root], float(margin)


def frame_text(boxes):
    h, ell, C, gap, H, L, k1, k2, mu, lo, hi = boxes
    return f'''⟨{h.lean()},{ell.lean()},{C.lean()},
     {gap.lean()},
     ⟨{H.lean()},{L.lean()},
      {k1.lean()},{k2.lean()}⟩,
     {mu.lean()},{lo},{hi}⟩'''


def emit_card(c, low, charge, costs):
    n = c.price.n
    k, w = (c.left+c.right)/2, (c.right-c.left)/2
    delta, b, upper, e, eta, loss_root, dim_root = c.budget
    print(f'''def card : Card :=
  ⟨{n},{(k-1)/(n-1)},{w/(n-1)},{c.c},{c.v},
    {c.U},{c.drift},
    {frame_text(c.boxes)},
    {low},⟨0,{charge*S},true⟩,{delta},{b},{upper},{e},{eta},
    {loss_root},{dim_root}⟩

def costs : Costs :=
  ⟨{','.join(map(str, costs))}⟩
''')


def emit_mesh(low, leaves, coeff, z, errors, start):
    print(f'def plan : Plan ({low}) 3584 :=')
    for _, cut, method in leaves[:-1]:
        print(f'  .split {f"({cut})" if cut < 0 else cut} ({method}) <|')
    print(f'  {leaves[-1][2]}\n')
    print(f'def mesh : Mesh {start} :=\n  ⟨' + ',\n   '.join(
        f'⟨{d},{z},{e},plan⟩' for d, e in zip(coeff, errors)) + '⟩')


def emit_checked(n, left, right, namespace, proof):
    print(f'''
theorem checked (psi : Enclosure) {{order : ℕ}} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked {n} ({left}) ({right}) := by
  have result := {proof} signed bounds rows
  rw [show (card.left:ℝ) = {left} by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = {right} by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end {namespace}''')


def propose(n, i, path='', *, p=None, env=None):
    if p is None:
        _, p = next(prices(n, [i]))
    if env is None:
        env = Envelope(n)
    c = clip(n, i, path, p, env)
    low, charge, leaves, coeff, z, errors = plan(env, [c], 48, stride=1)
    costs, margin = cost(c, errors)
    if not margin > 0:
        raise ValueError(f'nonpositive quartic search margin {margin}, subdivide the clip')
    print(f'n={n} i={i} interval=[{c.left},{c.right}] leaves={len(leaves)} '
          f'quartic search margin={margin:.6g}', file=sys.stderr)
    namespace = module_name(n, i, path)
    print(f'''module

public import ChartHighTemplate

@[expose] public section
namespace SphericalCovering.{namespace}
open ChartHighTree ChartHighTemplate
open ChartGaussian.Moments.Mass.Taylor.JetBall ChartGaussian.TestData

/- Generated by certificates/chart_high_frame.py {n} {i}{' '+path if path else ''}. -/
''')
    emit_card(c, low, charge, costs)
    emit_mesh(low, leaves, coeff, z, errors, 'card.start')
    print('''
theorem valid : card.valid costs mesh = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem signed : mesh.pass card.n card.frame card.mass = true := by decide +kernel''')
    emit_checked(n, c.left, c.right, 'SphericalCovering.'+namespace, 'Card.checked psi path valid')


def grouped(n, first, last, pad, stride, proof, optional):
    if not first < last:
        raise ValueError('expected a window of two or more panels')
    namespace = f'ChartHighWindow{n}I{first}To{last}'
    module = f'ChartWindowProof.Window{n}I{first}To{last}' if optional else namespace
    if proof:
        print(f'''module

public import {module}Data
public import ChartHighTemplateFast

@[expose] public section
namespace SphericalCovering.{namespace}
open ChartHighTree ChartHighTemplate
open ChartGaussian.Moments.Mass.Taylor.JetBall ChartGaussian.TestData

set_option maxRecDepth 30000 in
theorem signed : Fast.pass {stride} mesh {n} outer mass = true := by decide +kernel''')
        for i in range(first, last+1):
            _, left, right = interval(n, i, '')
            print(f'\nnamespace I{i}')
            emit_checked(n, left, right, f'I{i}', f'Fast.grouped {stride} psi path valid I{i}.fits')
    else:
        env = Envelope(n)
        clips = [clip(n, i, '', p, env) for i, p in prices(n, range(first, last+1))]
        low, charge, leaves, coeff, z, errors = plan(env, clips, pad, stride)
        priced = [cost(c, errors) for c in clips]
        worst = min(margin for _, margin in priced)
        if not worst > 0:
            raise ValueError(f'window margin {worst}, increase padding or shorten the window')
        print(f'group {first}..{last}: leaves={len(leaves)}, margin={worst:.6g}', file=sys.stderr)
        print(f'''module

public import ChartHighTemplateGroup

@[expose] public section
namespace SphericalCovering.{namespace}
open ChartHighTree ChartHighTemplate

/- Generated by certificates/chart_high_frame.py {n} {first} --through {last} --pad {pad} --stride {stride}. -/

def outer : Frame :=
    {frame_text(join(clips))}

def mass : FixedBox := ⟨0,{charge*S},true⟩
''')
        emit_mesh(low, leaves, coeff, z, errors, f'({low})')
        for c, (costs, _) in zip(clips, priced):
            print(f'\nnamespace I{c.i}\n')
            emit_card(c, low, charge, costs)
            print(f'''theorem valid : card.valid costs mesh = true := by decide +kernel
theorem fits : window outer card.frame = true := by decide +kernel

end I{c.i}''')
    print(f'\nend SphericalCovering.{namespace}')


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, choices=range(101, 366))
    parser.add_argument('i', type=int, choices=range(12, 86))
    parser.add_argument('path', nargs='?', default='')
    parser.add_argument('--caps', action='store_true')
    parser.add_argument('--through', type=int, help='last index of a shared mesh, inclusive')
    parser.add_argument('--pad', type=int, default=144, help='number of extra derivative cells per side')
    parser.add_argument('--stride', type=int, default=8, help='maximum width of each derivative block')
    parser.add_argument('--proof', action='store_true', help='emit shared proof instead of window data')
    parser.add_argument('--optional', action='store_true', help='use ChartWindowProof modules')
    args = parser.parse_args()
    if args.through is not None:
        if args.path or args.caps or min(args.pad, args.stride) <= 0:
            parser.error('windows use unsplit clips, positive padding and positive strides')
        grouped(args.n, args.i, args.through, args.pad, args.stride, args.proof, args.optional)
    elif args.proof:
        parser.error('--proof requires --through')
    else:
        (caps if args.caps else propose)(args.n, args.i, args.path)
