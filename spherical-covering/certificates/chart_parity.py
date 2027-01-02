"""Generate a parity-shared Schläfli trunk and regular moment certificates.

The root fixes the analytic radius, the level fixes how many mass rows are
needed. Full panels share a correlation center, regardless of dimension.
Set center and half explicitly for an exterior clip or a bisected panel.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from chart_high_anchor import COARSE, UNIT, OUTPUT, PROJECT, entries, jet
from chart_high_regular import P, RAW, product
from chart_high_regular_window import V, emit, estimate
from chart_middle_coupled import add, moments, partitions

DEST = OUTPUT / 'ChartParityProof'


@dataclass(frozen=True)
class Trunk:
    level: int
    order: int

    @property
    def root(self):
        return 364+self.level%2

    @property
    def dims(self):
        return range(self.level%2, self.level+1, 2)

    def center(self, t):
        return (F(97, 80)**t-1)/(self.root-1)

    def radius(self, c):
        return (c+F(1, self.root-1))*F(4, 5)

    def rows(self, c, state, order):
        # ChartJetPanel.column, in the 704-bit proposal units. In dimension
        # zero the first slope is negative, but error propagation uses |b|.
        previous = [(0, 0)]*(order+1)
        major = 0
        r = self.radius(c)
        for m, (x, e) in zip(self.dims, state, strict=True):
            A, B = 1+(m-2)*c, 1+(m-1)*c
            b = int(UNIT*(m-1)*r/B)
            g = int(UNIT*(m-2)*r/A) if m > 1 else 0
            w = int(UNIT*m*(m-1)*r*(1 << 2304)/(4*jet.PI*A*B))
            major = max(abs(x)+e, w*major*UNIT//((UNIT-abs(b))*(UNIT-g)))
            h, d = previous[0]
            series = [(x, e)]
            for k, (y, f) in enumerate(previous[1:]):
                div = 2*(k+1)*UNIT
                x = -(b*(2*k+1)*x+2*w*h)//div
                e = (abs(b)*(2*k+1)*e+2*w*d)//div
                h, d = y-g*h//UNIT, f+g*d//UNIT
                series.append((x, e))
            previous = series
            yield m, series, major

    def move(self, t, c, j):
        z = (c-self.center(t))/self.radius(self.center(t))
        if not 0 <= z <= F(27, 100):
            raise ValueError('shift outside the analytic panel')
        state = ((x*COARSE, e*COARSE) for x, e in self.seed(t, j))
        result = []
        for m, series, major in self.rows(self.center(t), state, self.order):
            x = e = 0
            for y, f in reversed(series):
                x = y+x*z.numerator//z.denominator
                e = f+e*z.numerator//z.denominator
            e += 2*major >> (28*((self.order+1)//15))
            if m and x <= e:
                raise ValueError(f'insufficient mass precision at stage {t}, row {m}')
            result.append((x//COARSE, e//COARSE+4))
        return result

    @cache
    def seed(self, t, j):
        if not t:
            return [((UNIT//COARSE)*(2*m if j else 1) >> m, 0) for m in self.dims]
        return self.move(t-1, self.center(t), j)


@dataclass(frozen=True)
class Panel:
    root: Trunk
    low: int
    center: F
    half: F
    width: F = V
    order: int = 74

    def __post_init__(self):
        if self.low not in self.root.dims or self.low < 6:
            raise ValueError('expected increasing levels of one parity')
        if not 0 <= self.center <= F(34, 100) or not 0 < self.half <= self.width:
            raise ValueError('invalid price domain')

    @property
    def source(self):
        return max(t for t in range(26) if self.root.center(t) <= self.center)

    @property
    def dims(self):
        return range(self.low, self.root.level+1, 2)

    @cache
    def starts(self, j):
        return self.root.move(self.source, self.center, j)

    @cache
    def anchors(self):
        result = {}
        for j in (False, True):
            state = ((x*COARSE, e*COARSE) for x, e in self.starts(j))
            for m, series, major in self.root.rows(self.center, state, self.order):
                if m < self.low-6:
                    continue
                for width in ((self.width, self.half) if m >= self.low else (self.width,)):
                    z = width/self.root.radius(self.center)
                    co = [x*z**k//COARSE for k, (x, _) in enumerate(series)]
                    e = major*z**(self.order+1)/(1-z)+sum(r*z**k for k, (_, r) in enumerate(series))
                    result[m, j, width] = co, e//COARSE+4
        return result

    def flatten(self):
        n = self.root.level
        q, _ = self.anchors()[n, False, self.width]
        p, _ = self.anchors()[n, True, self.width]
        slope = -(F(q[1], q[0])+F(p[1]-n*q[1], p[0]-n*q[0]))/16
        return 449-q[0].bit_length(), F(round(slope*10000), 10000)

    def base(self):
        exponent, slope = self.flatten()
        flat = [comb(8, k)*(1 << exponent)*slope**k for k in range(9)]
        inv = F(1 << 2304, 2*jet.PI)
        result = {}
        for (m, j, v), (xs, e) in self.anchors().items():
            if v != self.width:
                continue
            weight = flat
            for _ in range((self.root.level-m)//2):
                weight = product(weight, [(1-self.center)*inv, -v*inv])
            if j:
                ys, f = self.anchors()[m, False, v]
                xs = [x-m*y for x, y in zip(xs, ys, strict=True)]
                e += m*f
            poly = [x*P/RAW for x in product(weight, xs)]
            radius = sum(abs(x) for x in weight)*(e+2*(1+m*j)*len(xs))*P/RAW
            radius += sum(abs(x) for x in poly[25:])
            result[m, j] = [round(x) for x in poly[:25]], int(radius)+40
        return result

    @cache
    def table(self):
        # Generate only the union of the degree-six dependency cones. The
        # same (dimension, chamber, partition) has identical predecessors.
        base = self.base()
        out = {}
        for n in self.dims:
            source = {key: v for key, v in base.items() if n-6 <= key[0] <= n}
            result = moments(n, self.center, self.width, source, degree=12)
            out.update(result)
        return out

    @cache
    def bounds(self, n):
        if n not in self.dims:
            raise ValueError('dimension not in block')
        data, result = self.table(), {}
        for j in (True, False):
            den = data[n, j, ()]
            x, y, z = (data[n, j, p] for p in ((2, 2), (2, 1, 1), (1, 1, 1, 1)))
            result[j, 'E'] = estimate(add((1, x), (-2, y), (1, z)), den)
            result[j, 'L'] = estimate(add((1, x), (n-4, y), (3-n, z)), den)
            for p in partitions(6):
                result[j, p] = estimate(data[n, j, p], den)
        return result


def pilot(i=45):
    return Panel(Trunk(105, 269), 103, F(i, 250), F(1, 500))


def bounds(n, i):
    return pilot(i).bounds(n)


def module(path, ns, imports, body):
    text = 'module\n\n'+''.join(f'public import {k}\n' for k in imports)+f'''
@[expose] public section
namespace SphericalCovering.{ns}
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.JetBall
open ChartHighRegularWindow ChartHighQuotient

-- Generated by certificates/chart_parity.py.
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 60000
{body}
end SphericalCovering.{ns}
'''
    emit(path, text)


def seed(name, q, p):
    return f'''
def {name} : Seed :=
  ⟨[{entries(q)}],
   [{entries(p)}]⟩
'''


def included(root, target, source, t, z, name):
    def test(j):
        return f'''
private theorem {name}{'P' if j else 'Q'} :
    included {root.level} (move {root.root} {root.order} (Grid.center {root.root} {t}) {source} ({z}) {str(j).lower()})
      {target}.{'p' if j else 'q'} = true := by decide +kernel
'''
    return test(False)+test(True)


def trunk(root, stop):
    if not 1 <= stop <= 25:
        raise ValueError('expected one of the 25 trunk shifts')
    n, N, J = root.level, root.root, root.order
    ns = f'ChartParity.M{n}J{J}'
    key = f'M{n}J{J}'
    for t in range(1, stop+1):
        if t == 1:
            imports = ['ChartHighRegularWindowPrice']
            code = f'''
theorem stage0 : Chain {n} (panel {N} {J} (Grid.center {N} 0) start) := by
  rw [Grid.center_zero]
  exact ChartEarly.Concentration.Jet.beginChain ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
'''
        else:
            imports = [f'ChartParityProof.{key}.Stage{t-1}']
            code = ''
        code += seed(f'root{t}', root.seed(t, False), root.seed(t, True))
        source = 'start' if t == 1 else f'root{t-1}.starts'
        code += included(root, f'root{t}', source, t-1, '17/64', f'advance{t}')
        code += f'''
theorem stage{t} : Chain {n} (panel {N} {J} (Grid.center {N} {t}) root{t}.starts) :=
  advance_trunk (r := root{t}) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide)
    stage{t-1} advance{t}Q advance{t}P
'''
        module(DEST / key / f'Stage{t}.lean', ns, imports, code)


def model(a, m, sign, width):
    xs, e = a.anchors()[m, sign, width]
    return f'ChartHighAnchor.literal [{entries(xs)}] {e}'


def select(a, fn):
    return ''.join(f'  | {n if n != a.root.level else "_"} => {fn(n)}\n' for n in a.dims)


def data(a, name):
    code = '\nopen ChartMiddle.Cost\n'
    for j, label in ((False, 'Q'), (True, 'P')):
        code += f'\ndef {label} : ℕ → Model\n'+select(a, lambda n: model(a, n, j, a.half))
    for n in a.dims:
        values = a.bounds(n)
        def box(key, j):
            l, u = values[j, key]
            return f'⟨{l},{u}⟩'
        def choice(key):
            return f'if j then {box(key, True)} else {box(key, False)}'
        code += f'''
def E{n} (j : Bool) : Box := {choice('E')}
def L{n} (j : Bool) : Box := {choice('L')}
def cube{n} (j : Bool) : Pattern → Box
'''
        for p in partitions(6):
            code += f'  | {list(p)} => {choice(p)}\n'
        code += '  | _ => ⟨0,0⟩\n'
    code += '\ndef bounds : ℕ → Bounds\n'+select(a, lambda n: f'⟨E{n},L{n},cube{n}⟩')
    module(PROJECT / f'{name}Data.lean', name,
           ['ChartHighRegularWindow', 'ChartHighRegularWindowPrice'], code)


def domain(a):
    return ' ∨ '.join(f'n = {n}' for n in a.dims)


def cases(a):
    return 'rcases hn with '+'|'.join('rfl' for _ in a.dims)


def rows(a, tag):
    name = 'ChartParity'+tag
    n, low, N, d = a.root.level, a.low, a.root.root, a.order
    code = seed('localSeed', a.starts(False), a.starts(True))
    code += '''
open ChartMiddle.Cost ChartMiddle.Coupled

def rawModel : ℕ → Bool → Model
'''
    for m in range(low-6, n+1, 2):
        for j in (False, True):
            code += f'  | {m}, {str(j).lower()} => {model(a, m, j, a.width)}\n'
    exponent, slope = a.flatten()
    code += f'''  | _, _ => Model.scalar zero

def calibration : Flatten := ⟨{exponent},{slope},rawModel⟩

def dyad : ℕ → Bool → Pattern → Dyad
'''
    for (m, j, p), (xs, e) in a.table().items():
        code += f'''  | {m}, {str(j).lower()}, {list(p)} => ⟨
    [{entries(xs)}],
    {e}⟩
'''
    code += f'''  | _, _, _ => ⟨[],0⟩

def common : Window := ⟨{n},{a.center},{a.width},dyad,bounds {n}⟩

theorem raw_ok (j : Bool) :
    ChartParity.raw common {low} calibration {N} {d} localSeed.starts j = true := by
  cases j <;> decide +kernel
'''
    indices = range(low-5, n+1)
    for m in indices:
        code += f'''
private theorem row{m} (j : Bool) : ChartParity.pivot common {low} {m} j = true := by
  cases j <;> decide +kernel
'''
    code += f'''
theorem pivots : ChartParity.PivotProof common {low} := by
  intro m hl hu
  change m ≤ {n} at hu
  have hm : {' ∨ '.join(f'm = {k}' for k in indices)} := by omega
  rcases hm with {'|'.join('rfl' for _ in indices)}
'''
    for m in indices:
        code += f'  · exact row{m}\n'
    code += f'''
theorem ratios (n : ℕ) (hn : {domain(a)}) (j : Bool) :
    (ChartParity.view common n (bounds n)).ratios j = true := by
  {cases(a)} <;> cases j <;> decide +kernel

theorem scale_ok (n : ℕ) (hn : {domain(a)}) (j : Bool) :
    ChartParity.scale common n calibration j = true := by
  {cases(a)} <;> cases j <;> decide +kernel

theorem models (n : ℕ) (hn : {domain(a)}) (j : Bool) :
    fitsRow (parityRoot n) {d} n ({a.center}) ({a.half}) localSeed.starts j
      (if j then P n else Q n) = true := by
  {cases(a)} <;> cases j <;> decide +kernel
'''
    module(DEST / f'M{tag}Moments.lean', name, ['ChartParity', name+'Data'], code)


def join(a, tag, mesh, card):
    n, low, N, d, t = a.root.level, a.low, a.root.root, a.order, a.source
    root = f'M{n}J{a.root.order}'
    code = f'\nopen ChartParity.{root}\n'
    code += included(a.root, 'localSeed', f'root{t}.starts', t,
                     f'distance {N} ({a.center})', 'end')
    code += f'''
theorem chain : Chain {n} (panel {N} {d} ({a.center}) localSeed.starts) :=
  ChartParity.shift (r := localSeed) {d} ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    stage{t} (by decide +kernel) (by decide +kernel) (by decide +kernel) endQ endP

theorem active (n : ℕ) (hn : {domain(a)}) : Active {n} n := by
  {cases(a)} <;> exact ⟨by decide,by decide⟩

theorem lifted (n : ℕ) (hn : {domain(a)}) :
    Chain {n} (panel (parityRoot n) {d} ({a.center}) localSeed.starts) := by
  {cases(a)} <;> exact chain

def path (n : ℕ) (hn : {domain(a)}) : PricePath n {d} ({a.center}) :=
  ChartParity.path (active n hn) (lifted n hn)

theorem price_fits (n : ℕ) (hn : {domain(a)}) (j : Bool) :
    (if j then P n else Q n).Fits ((JetBall.price (path n hn) ({a.half})).row j) :=
  ChartParity.price_fits (active n hn) (lifted n hn) (models n hn j)

theorem inputs (n : ℕ) (hn : {domain(a)}) :
    (bounds n).Inputs n ({card} n).left ({card} n).U := by
  have ha : Active common.n n := active n hn
  have hl : {low} ≤ n := by omega
  exact Window.inputs (lo := ({card} n).left) (hi := ({card} n).U)
    (ChartParity.verified ha hl (by decide) pivots (ratios n hn))
    (ChartParity.ledger ha hl (by decide +kernel) raw_ok (scale_ok n hn) chain)
    (by {cases(a)} <;> decide +kernel)
'''
    module(DEST / f'M{tag}.lean', 'ChartParity'+tag,
           [f'ChartParityProof.{root}.Stage{t}', f'ChartParityProof.M{tag}Moments', mesh], code)


def generate(a, tag, mesh, card):
    trunk(a.root, a.source)
    data(a, 'ChartParity'+tag)
    rows(a, tag)
    join(a, tag, mesh, card)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--low', type=int, default=103)
    parser.add_argument('--level', type=int, default=105)
    parser.add_argument('--order', type=int, default=269)
    parser.add_argument('--center', type=F, default=F(9, 50))
    parser.add_argument('--half', type=F, default=F(1, 500))
    parser.add_argument('--width', type=F, default=V)
    parser.add_argument('--price-order', type=int, default=74)
    parser.add_argument('--tag', default='105I45')
    parser.add_argument('--mesh', default='ChartParityMeshData')
    parser.add_argument('--card', default='ChartParityMesh.card')
    args = parser.parse_args()
    generate(Panel(Trunk(args.level, args.order), args.low, args.center, args.half,
                   args.width, args.price_order), args.tag, args.mesh, args.card)
