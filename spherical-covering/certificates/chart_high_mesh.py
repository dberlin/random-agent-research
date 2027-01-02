"""Propose the first high-chart frame and signed meshes; only Lean accepts them.

Run python -B certificates/chart_high_mesh.py > ChartHighWitness101.lean.
The Schlaefli recurrence
is triangular in the dimension, so only the odd column up to n=101 for the
first target is needed.  No cached high63/seeds or verifier output is read.
"""
from functools import cache
from math import ceil, expm1, floor, log2, sqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / 'high63'))
from chart import concentration
from jet import A, Price, charts, ctx
from terminal import comparison
from envelope import Envelope

N = 4096
S = 10**12
n = 101


def first_chart():
    lo = 18
    i = next(j for j in range(12, 86) if 1000+(4*j+2)*(n-1) > 1000*lo)
    b = 1000+4*i*(n-1)
    assert b == 18200 and b-2*(n-1) == 1000*lo
    data = next(charts([n], {n: [b]}))[2]
    ctx.prec = 144
    half = A(2*(n-1))/1000 + A('.09')
    cap = ceil((.80*n+115)/log2(b/(2000*float(half))))
    p = Price(n, b, data, cap, half)
    k, w = p.k, A(2*(n-1))/1000
    state, pars = concentration(p, k, w)
    cost = Envelope(n).bound(k, w, state, pars, 0)
    top = k+w+n*cost[-2]
    result = comparison(n, k-w, top, cost, p.moments((k-w).union(top)), 92, [A('.81'), A('1.33')])
    assert result[0] > 0
    return p, state, pars


class B:
    """Small outward-rounded proposal intervals. Not a trusted checker."""
    __slots__ = 'lo', 'hi'

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi
        assert lo <= hi

    def __add__(self, b):
        return B(self.lo+b.lo, self.hi+b.hi)

    def __sub__(self, b):
        return B(self.lo-b.hi, self.hi-b.lo)

    def __mul__(self, b):
        p = self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi
        return B(min(p)//S, -(-max(p)//S))

    def __truediv__(self, b):
        assert b.lo > 0
        return self * B(S*S//b.hi, -(-S*S//b.lo))

    def join(self, b):
        return B(min(self.lo, b.lo), max(self.hi, b.hi))

    def mag(self):
        return max(-self.lo, self.hi)/S

    def lean(self):
        return f'⟨{self.lo},{self.hi},true⟩'


def q(a, b=1):
    return B(a*S//b, -(-a*S//b))


zero, one, two = q(0), q(1), q(2)


def rounded(x, digits):
    scale = 10**digits
    return B(floor(float(x.lower())*scale)*(S//scale), ceil(float(x.upper())*scale)*(S//scale))


def frame(state):
    c0, c1, h, H, gap, ell, L, k1, k2, C = state
    return (rounded(h, 5), rounded(ell, 6), rounded(C, 0), rounded(gap, 6),
            (rounded(H, 5), rounded(L, 6), rounded(k1, 8), rounded(k2, 8)),
            B(825400000000, 830000000000), int(float(c0)*N)-1, int(float(c1)*N)+1)


@cache
def node(env, i):
    alpha, inv = q(env.n-1, env.n), q(1, env.n)
    # Use Arb only to propose endpoint values. Charge extra width to avoid
    # relying on the last rounded digits of the Lean reciprocal recurrence.
    v = env.node(i)
    c = q(i, N)
    h, H = (rounded(x, 12) + B(-1000, 1000) for x in v[1:3])
    if i < 0:
        return h, H, rounded(v[-1], 9)
    g, G = h-c, H-c
    d = one-c*c
    e = h*(one-alpha*c/H)
    w = H*(g/d)
    return h, H, e, g, G, (H, w/h, inv-w, inv-H*e)


@cache
def group(env, a, b):
    n = env.n
    alpha = q(n-1, n)
    c = q(a, N).join(q(b, N))
    d = one-c*c
    left, right = node(env, a), node(env, b)
    h, H, g, G = (left[j].join(right[j]) for j in (0, 1, 3, 4))
    hc, Hc = q(n-1)*h*g/d, q(n)*H*G/d
    Lc = H/h/d*((q(n)*H-q(n-1)*h-c)*g/d+hc-one+two*c*g/d)
    kc = (zero-(Hc*g+H*(hc-one)+two*c*H*g/d))/d
    jc = (zero-hc)*(H-alpha*c)-h*(Hc-alpha)
    r = q((b-a+1)//2, N)
    dc = (zero-r).join(r)
    mid = node(env, (a+b)//2)[-1]
    return (H, *(x+dc*y for x, y in zip(mid[1:], (Lc, kc, jc)))), (Hc/hc, Lc/hc, kc/hc, jc/hc)


@cache
def wide(env, a, b, stride):
    if b-a <= stride:
        return group(env, a, b)[1]
    j = a + ((b-a+stride-1)//stride//2)*stride
    return tuple(x.join(y) for x, y in zip(wide(env, a, j, stride), wide(env, j, b, stride)))


def channels(Bs, mu, derivative=False):
    H, L, k, j = Bs
    return k.mag() if derivative else max(-k.lo, 0)/S, L.mag(), (H-mu*L).mag(), (j-mu*k).mag()


def southern(env, a, b):
    inv = q(1, env.n)
    c = q(a, N)
    d = one-c*c
    g = node(env, a)[0]-c
    x, y = node(env, a)[1], node(env, b)[1]
    L = g/q(floor(sqrt(d.lo/S)*S), S)
    return x.join(y), zero.join(L), (inv-y*g/d).join(inv-x*(node(env, b)[0]-q(b, N))), zero.join(inv)


class Planner:
    def __init__(self, env, F, stride=1):
        self.env = env
        self.stride = stride
        self.h, self.ell, self.C, self.g, self.ref, self.mu, self.lo, self.hi = F

    @cache
    def direct(self, a, b):
        if b <= self.lo:
            h, _, ell = node(self.env, b)[:3]
            p = (self.C*(self.h*ell-self.ell*h)-one).lo/S
            method = '.tangent'
            z = self.h-h
            if z.lo > 0:
                alt = (z*z/(self.g*(two*self.g+z))).lo/S
                if alt > p:
                    method, p = '.quadratic', alt
        elif a >= self.hi:
            z = min(50*S, (node(self.env, a)[0].lo-self.h.hi)*S//self.g.hi-10)
            if z <= 0:
                return None
            method = f'(.right {z})'
            p = expm1(z/S)-z/S
        else:
            return None
        if p <= 0:
            return None
        v = southern(self.env, a, b) if b <= 0 else group(self.env, a, b)[0]
        diff = tuple(x-y for x, y in zip(v, self.ref))
        return f'.direct {method}', tuple(t/sqrt(p) for t in channels(diff, self.mu))

    @cache
    def derivative(self, a, b):
        i, j = min(a, self.lo), max(b, self.hi)
        scale = self.g.hi*(2*self.g.hi+max(self.h.hi-node(self.env, a)[0].lo, 0))/S**2
        rates = wide(self.env, i, j, self.stride)
        return f'.deriv {i} {j-i-1}', tuple(t*sqrt(scale) for t in channels(rates, self.mu, True))

    def plan(self, coeffs, lo, a, b):
        leaves = []

        def fits(proposal):
            return all(x <= .998*d for x, d in zip(proposal[1], coeffs))

        def visit(a, b):
            direct = self.direct(a, b)
            if direct and fits(direct):
                leaves.append((a, b, direct[0]))
                return
            if b-a == 1:
                raise ValueError((a, b, direct))
            j = (a+b)//2
            visit(a, j)
            visit(j, b)

        # One common derivative hull using every intervening closed block.
        center = self.derivative(a, b)
        assert fits(center) and a <= self.lo <= self.hi <= b
        for i in range(lo//256*256, 3584, 256):
            if i < a:
                visit(max(i, lo), min(i+256, a))
            if i <= a < i+256:
                leaves.append((a, b, center[0]))
            if i+256 > b:
                visit(max(i, b), i+256)
        return leaves


def emit():
    p, state, pars = first_chart()
    F = frame(state)
    h, ell, C, gap, (H, L, k, j), mu, lo, hi = F
    coeffs = [100000000, 43000000000, 74000000000, 4400000000]
    errors = [(d*53+99)//100 for d in coeffs]
    leaves = Planner(Envelope(n), F).plan([d/S for d in coeffs], -2637, 1568, 1712)
    assert pars[0]**2 < A('.28') and pars[1] < A('.00352') and pars[3] < A('.0005')
    # Check the proposed rounding still leaves slack in the paper's last
    # test. This is a search criterion, not an assumption in the Lean proof.
    ek, el, et, ej = (A(t)/S for t in errors)
    kl, ku = A(k.lo)/S, A(k.hi)/S
    nu = pars[2]
    raw = [ek/kl, -A(L.lo)*ell.lo/S**2/ku, nu*L.hi/S*A('.00352')/kl,
           nu*el/(2*kl.sqrt()), et/kl.sqrt(), ej/(n*kl)]
    cost = list(map(A, ['.113', '-1.038', '.241', '.739', '1.81', '.049', '.0005', '.277']))
    assert all(x < bound for x, bound in zip(raw, cost))
    top, low = A('18.46'), A(18)
    assert comparison(n, low, top, cost, p.moments(low.union(top)), 92, [A('.81'), A('1.33')])[0] > 0
    print(f'''module

public import ChartHighTree

@[expose] public section
namespace SphericalCovering.ChartHighWitness101
open ChartHighTree

/- Generated by certificates/chart_high_mesh.py. Interval decisions are replayed
by the kernel, not by the generator. -/

def frame : Frame := ⟨{h.lean()},
  {ell.lean()},{C.lean()},
  {gap.lean()},
  ⟨{H.lean()},{L.lean()},
   {k.lean()},{j.lean()}⟩,
  {mu.lean()},{lo},{hi}⟩

def mass : FixedBox := ⟨0,280000000000,true⟩

def plan : Plan (-2637) 3584 :=''')
    for _, b, method in leaves[:-1]:
        cut = f'({b})' if b < 0 else str(b)
        print(f'  .split {cut} ({method}) <|')
    print(f'  {leaves[-1][2]}\n')
    print('def mesh : Mesh (-2637) :=\n  ⟨' + ',\n   '.join(
        f'⟨{d},23000000000000,{e},plan⟩' for d, e in zip(coeffs, errors)) + '⟩')
    print('''
set_option maxRecDepth 30000 in
theorem pass : mesh.pass 101 frame mass = true := by
  decide +kernel

end SphericalCovering.ChartHighWitness101''')


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8')
    emit()
