"""Emit Lean hat certificates for one unit band or a complete middle dimension."""
import argparse
from fractions import Fraction as F
from math import isqrt


SCALE = 1 << 96
STEP = F(1, 12)
NODES = [(0, F(0)), (0, F(81, 100)), (1, F(81, 100)), (0, F(133, 100)), (1, F(133, 100))]


def bands(n):
    start = next(k for stop, k in [(54, 8), (67, 9), (77, 10), (88, 11), (101, 12)] if n < stop)
    cut = next(c for stop, c in [(50, 380), (60, 370), (80, 360), (100, 350), (101, 340)] if n < stop)
    return range(start, (n*cut+999)//1000)


def side(n, j, g, v, a, d):
    hat = a**3/144 + 3*a**2*d/432 + 3*a*d**2/864 + d**3/1440
    w = hat * (a*g*(F(n, 2)+4) if j else 1)
    if w < 0:
        raise ValueError('negative hat weight')
    square = (w*SCALE)**2 / (1+a*g*v)**(n+8+2*j)
    # The zero derivative at the left endpoint must have lower tick zero.
    return isqrt(square.numerator // square.denominator) + 1


def sample(n, j, g, v):
    return [(side(n, j, g, v, i*STEP, STEP), side(n, j, g, v, (i+1)*STEP, -STEP))
            for i in range(12)]


def emit(n, k):
    u = k+1+(F(1, 10) if n == 100 else F(3, 20))
    g = (n-u)/((n-1)*u)
    values = ',\n   '.join(str(sample(n, j, g, v)) for j, v in NODES)
    print(f'''namespace N{n}K{k}

def top : ℚ := {u}

def hats : Five Witness :=
  ⟨{values}⟩

theorem checked : valid {n} top hats = true := by decide +kernel

theorem enclosure {{j : ℕ}} (hj : j ∈ Finset.range 5) :
    (bounds hats j).Contains (((polynomial {n} top).comp (Polynomial.X-1)).coeff j) :=
  valid_sound checked hj

end N{n}K{k}
''')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('n', type=int, choices=range(46, 101))
    p.add_argument('k', type=int, nargs='*', help='band starts (default: all bands in the dimension)')
    args = p.parse_args()
    schedule = bands(args.n)
    if any(k not in schedule for k in args.k):
        p.error(f'band start must belong to {schedule}')
    print('''module
public import ChartMiddleHats
@[expose] public section
namespace SphericalCovering.ChartMiddle
set_option maxRecDepth 4000
set_option maxHeartbeats 8000000
''')
    for k in args.k or schedule:
        emit(args.n, k)
    print('end SphericalCovering.ChartMiddle')


if __name__ == '__main__':
    main()
