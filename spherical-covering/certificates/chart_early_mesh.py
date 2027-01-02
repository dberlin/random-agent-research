"""Propose the low-chart join meshes; only Lean certifies the emitted intervals.

python -B -X utf8 certificates/chart_early_mesh.py > ChartEarlyConcentrationMesh.lean
"""
import chart_high_mesh as grid


SITES = {41: 617, 42: 609, 43: 601, 44: 594, 45: 587}
COEFFS = (1080000000, 135000000000, 162000000000, 22000000000)


def frame_at(n, site):
    """Propose a padded frame by the forward sine-integral recurrence."""
    c = grid.A(site)/2000
    d = 1-c*c
    b = d.sqrt()
    integrals = [c.acos(), 1-c]
    for m in range(2, n):
        integrals.append(((m-1)*integrals[-2]-c*b**(m-1))/m)
    h, H = (b**m/(m*integrals[m-1]) for m in (n-1, n))
    gap = h-c
    ell = h*(1-(n-1)*c/(n*H))
    L = H*gap/(d*h)
    k = grid.A(1)/n-H*gap/d
    j = grid.A(1)/n-H*ell
    mult = 1/(gap*(ell+h*j/(H*gap)))
    mu = grid.q(100*n-609, 100*(n-1)).join(grid.q(n-6, n-1))
    lo = grid.N*site//2000

    def padded(x, pad=100000):
        return grid.rounded(x, 12) + grid.B(-pad, pad)

    return (padded(h), padded(ell), padded(mult, 10**9), padded(gap),
            (padded(H), padded(L), padded(k, 5000), padded(j, 5000)), mu, lo, lo+1)


def propose(n, site, *, frame=None, coeffs=COEFFS, shoulder=10):
    # Use the same 4096 grid and derivative estimator as the high charts.
    grid.ctx.prec = 144
    if frame is None:
        frame = frame_at(n, site)
    planner = grid.Planner(grid.Envelope(n), frame)
    leaves = []

    def fits(row):
        return row and all(x*grid.S <= .998*d for x, d in zip(row[1], coeffs))

    def visit(a, b):
        row = planner.direct(a, b)
        if fits(row):
            leaves.append((a, b, row[0]))
            return
        if b == a+1:
            raise ValueError((n, a, b, row))
        mid = (a+b)//2
        visit(a, mid)
        visit(mid, b)

    lo = (12-n)*grid.N//n
    a, b = frame[-2]-shoulder, frame[-1]+shoulder
    visit(lo, 0)
    visit(0, a)
    center = planner.derivative(a, b)
    assert fits(center)
    leaves.append((a, b, center[0]))
    visit(b, 3584)
    return frame, leaves


def emit():
    print('''module

public import ChartHighTree

@[expose] public section
namespace SphericalCovering.ChartEarly.Concentration.ExitMesh
open ChartHighTree

-- Proposed by certificates/chart_early_mesh.py. All intervals use units of 1/10^12.
structure Data where
  frame : Frame
  start : ℤ
  plan : Plan start 3584

-- The kappa column has a sharper far-tail proof using the reference kappa.
def Data.pass (d : Data) (n : ℕ) :=
  evaluate n d.frame .kappa (FixedBox.point 1080000000) d.plan &&
  verify n d.frame .line (FixedBox.point 135000000000) (FixedBox.point 306000000000)
    (FixedBox.point 75000000000) 9500000000000 d.plan &&
  verify n d.frame .transverse (FixedBox.point 162000000000) (FixedBox.point 306000000000)
    (FixedBox.point 90000000000) 9500000000000 d.plan &&
  verify n d.frame .correction (FixedBox.point 22000000000) (FixedBox.point 306000000000)
    (FixedBox.point 13000000000) 9500000000000 d.plan

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000''')
    for n, site in SITES.items():
        (h, ell, mult, gap, (H, L, k, j), mu, lo, hi), leaves = propose(n, site)
        print(f'''
def data{n} : Data :=
  ⟨⟨{h.lean()},
    {ell.lean()},{mult.lean()},
    {gap.lean()},
    ⟨{H.lean()},{L.lean()},
     {k.lean()},{j.lean()}⟩,
    {mu.lean()},{lo},{hi}⟩,
    {leaves[0][0]},''')
        for _, b, method in leaves[:-1]:
            cut = f'({b})' if b < 0 else str(b)
            print(f'    .split {cut} ({method}) <|')
        print(f'    {leaves[-1][2]}⟩\n')
        print(f'theorem pass{n} : data{n}.pass {n} = true := by decide +kernel')
    print('''
def data : ℕ → Data
  | 41 => data41
  | 42 => data42
  | 43 => data43
  | 44 => data44
  | _ => data45

theorem pass {n : ℕ} (hn : 41 ≤ n) (hu : n ≤ 45) : (data n).pass n = true := by
  interval_cases n
  · exact pass41
  · exact pass42
  · exact pass43
  · exact pass44
  · exact pass45

end SphericalCovering.ChartEarly.Concentration.ExitMesh''')


if __name__ == '__main__':
    emit()
