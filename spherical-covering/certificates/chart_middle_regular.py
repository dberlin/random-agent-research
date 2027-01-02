"""Emit the 46-dimensional regular-ledger pilot at the 22nd Schläfli center.

All proposed moment intervals are checked against the analytic chain at the
center, including both denominators. Concentration is a separate obligation.
"""
import argparse

from chart_middle import emit
from chart_middle_cost import box, setup, upper, UNIT


def pilot(j):
    n, k, N = 46, 9, 180
    b, patterns = setup(n)
    A = b.A
    _, price = next(b.prices(k, k+1))
    cost = b.concentration(price, k)
    # The solution of the Schläfli system at panel 22 has K in [9.25, 9.5].
    c0, c1 = price.moments(b.segment(k+A(1)/4, k+A(1)/2))
    p, q = b.pair(5)
    e, ell = (box(p*y-x/2) for x, y in zip(c0[:2], c1[:2]))
    raw = [box(q*y-x/6) for x, y in zip(c0[2:], c1[2:], strict=True)]
    delta = upper(cost[-2])
    x = A(n-2).sqrt()*j/N
    y = A(n-2).sqrt()*(j+1)/N
    r = upper(b.radius(cost, x, y))
    R = A(r)/UNIT
    m = R.min((n-k+A(n)*delta/UNIT)/(n-1))
    z = ((1-4/A(n))*R**2+m**2).sqrt()
    factor = n*(n+2)*(n+4)*(n+6)*(A(n)/k)**4
    factor *= (1+(n-k)/(A(n+1)*k))**(A(n)/2)*(1-A(n)*delta/(k*UNIT))**(-A(n+8)/2)
    print('''module
public import ChartMiddleRegular
public import ChartMiddleRegularData
@[expose] public section
namespace SphericalCovering.ChartMiddle
set_option maxRecDepth 10000
set_option maxHeartbeats 24000000
''')
    emit(n, k)
    print(f'''namespace Regular.Pilot{j}
open ChartGaussian.Moments ChartGaussian.Moments.Mass.Taylor
open ChartEarly.Concentration.Jet

def point := Grid.center 364 22
def base := normalized 46 point (load q22 n22)
def cubes : Cost.Pattern → Cost.Box''')
    for pattern, value in zip(patterns, raw, strict=True):
        print(f'  | {list(pattern)} => {value}')
    print(f'''  | _ => ⟨0,0⟩

def row : Cost.Data :=
  ⟨{r}/{UNIT}, {upper(y)}/{UNIT}, {upper(z)}/{UNIT}, {delta}/{UNIT}, {upper(factor)}/{UNIT},
    5, {e}, {ell}, cubes⟩

theorem positive_mass : positive base 46 = true := by decide +kernel
theorem accepted : accepts 46 point base row = true := by decide +kernel

theorem regular (w : Fin 4 ↪ Fin 46) :
    Certified (fun F => RegularChecks F ((row.choice w).input 9 row.δ)
      (1+((46:ℕ)-1:ℝ)*point)) :=
  rounded stage22 (by decide +kernel) (by decide +kernel) (by decide) positive_mass accepted w 9

theorem pass : Cost.valid 46 9 180 {j} N46K9.hats row = true := by decide +kernel

theorem comparison (w : Fin 4 ↪ Fin 46) :
    let b := row.band w 9 180 {j} N46K9.hats
    b.input.radialFactor * b.quartic + b.cubic < min (b.second b.a) (b.second b.b) :=
  Cost.comparison pass (by decide) w

theorem sample_inside : 1+((46:ℕ)-1:ℝ)*point ∈ slab 46 9 1 := by
  have h : (37/4:ℚ) ≤ 1+45*point ∧ 1+45*point ≤ 19/2 := by decide +kernel
  have hl := Rat.cast_le (K := ℝ) |>.mpr h.1
  have hu := Rat.cast_le (K := ℝ) |>.mpr h.2
  push_cast at hl hu
  norm_num [slab,cut]
  constructor <;> linarith only [hl,hu]

theorem certified_band (w : Fin 4 ↪ Fin 46) :
    let b := row.band w 9 180 {j} N46K9.hats
    b.Scalar ∧ Certified (fun F => RegularChecks F b.input (1+((46:ℕ)-1:ℝ)*point)) := by
  have hp : valid 46 (ChartMiddle.top 46 9) N46K9.hats = true := by
    rw [show ChartMiddle.top 46 9 = N46K9.top by norm_num [ChartMiddle.top,over,N46K9.top]]
    exact N46K9.checked
  refine ⟨⟨?_,?_,?_,?_,le_rfl,rfl,interpolates (by decide) _ rfl rfl,support,
    fun _ hj => valid_sound hp hj,comparison w⟩,regular w⟩
  all_goals norm_num [Cost.Data.band,Choice.band,Choice.input,row,ChartMiddle.top,over]

end Regular.Pilot{j}
end SphericalCovering.ChartMiddle''')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('j', type=int, choices=range(180), nargs='?', default=90)
    pilot(parser.parse_args().j)
