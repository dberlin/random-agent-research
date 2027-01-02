"""Float pilot for ExteriorConeMiddle.MiddleCheck. Run with Python and NumPy.

Only split x at zero, not at the moving diagonal. Report pointwise slacks and
an enclosure experiment on signed Chebyshev interpolants. The latter charges
all discarded modes, all shift channels, and an extra 0.01 per function. The
interpolation/series errors are NOT certified; this is not a proof.
"""
import ast
from functools import cache
from math import comb
import re

import numpy as np
from numpy.polynomial.chebyshev import chebvander
from numpy.polynomial.polynomial import polyval

from generate import initial_values
from left import DATA, SCALE, STRIPS, weights


# Axes R, tau, T, x. Rows are negative then positive for each strip.
# First tuple: retained Chebyshev degrees. Second: common Bernstein degrees.
DEGREES = (
    (((3, 3, 3, 8), (3, 3, 3, 8)), ((2, 1, 2, 4), (2, 1, 2, 4))),
    (((3, 3, 5, 8), (3, 3, 5, 8)), ((3, 3, 4, 8), (3, 3, 4, 12))),
    (((4, 6, 8, 10), (4, 6, 8, 14)), ((3, 4, 7, 11), (3, 4, 8, 16))),
)
GRIDS = ((6, 5, 8, 13), (7, 7, 11, 16), (8, 9, 15, 21))


@cache
def seeds():
    mid, den, rows = initial_values()
    return [float(mid)*np.array([1]+[v/den for v in row]) for row in rows]


def coefficients(s, source):
    data = ast.literal_eval(re.search(
        rf'def {s.table} : List \(List Nat\) :=\s*(\[\[.*?\]\])', source, re.S)[1])
    return np.array([[weights(z, 3*s.degree+4) for z in row] for row in data], float) / float(SCALE)


def evaluate(index, co, r, t, T, x, positive):
    """Return signed A,J,R*N,W_lower, five perturbations and exact-form W.

    Represent f by (f(a), f'(a), D_a^2 f(x)). Hermite Horner and the moment
    recurrences then never divide by x-a, even when it is tiny or exactly 0.
    """
    s = STRIPS[index]
    theta = .22 if index else .33
    beta_max = (.85, .75, .78)[index]
    u = r*t
    a = (r-1/r)*T/(1-t)
    dx = x-a
    X = chebvander(2*(1000*r-s.r0)/(s.r1-s.r0)-1, co.shape[0]-1)
    Y = chebvander(s.y_scale*t-1, co.shape[1]-1)
    fields = np.einsum('ni,nj,ijk->kn', X, Y, co, optimize=True)
    L = fields[0]
    H, C, B = np.split(fields[1:], 3)

    def power(seed, c, linear):
        # (1-t*x^2) f' = c*x*f + linear, as in moments.cpp.
        p = [seed, linear]
        for k in range(118):
            p.append(p[k]*(c+k*t)/(k+2))
        v = b = d = 0
        for z in reversed(p):
            v, b, d = a*v+z, a*b+v, x*d+b
        return np.array([v, b, d])

    def times_x(p):
        return np.array([a*p[0], a*p[1]+p[0], x*p[2]+p[1]])

    def divide_radial(p):
        v = p[0]/(1-t*a*a)
        b = (p[1]+2*t*a*v)/(1-t*a*a)
        d = (p[2]+t*((x+a)*b+v))/(1-t*x*x)
        return np.array([v, b, d])

    def first(p):
        return p[1]+dx*p[2]

    def value(p):
        return p[0]+dx*first(p)

    m0, n0 = seeds()
    M = power(polyval(t, m0), 1-t, -1)
    N = power(polyval(t, n0), 1, -1)
    G = power(np.ones_like(t), 1-t, 0)
    # P_m = [S^m], Q_m = [Z S^(m-1)], Y_m = [Y S^(m-1)] / R.
    # Only the two parity predecessors are needed. t*(T-u*x)^2+u^2*(1-t*x^2)
    # is affine, so no multiplication of two general Hermite rows is needed.
    Q = [np.zeros_like(M), N]
    P = [M, 0]
    one = np.zeros_like(M)
    one[0] = 1
    lin = u*one-t*T*times_x(one)
    power_T = np.ones_like(t)
    hcol = hy = ccol = cy = bb = 0
    for k in range(s.degree+1):
        m = k+1
        i = m % 2
        f = 1+(m-2)*t
        if m >= 2:
            Q[i] = divide_radial((1-t)*(T*P[i]-u*times_x(P[i])) + power_T*lin +
                                 (m-2)*((t*T*T+u*u)*Q[i]-2*t*T*u*times_x(Q[i])))/f
            power_T *= T
        y = (power_T*one+(m-1)*u*P[i])/f-times_x(Q[i])
        if m == 1:
            y1 = y
        bb += B[k]*P[1-i]
        hy += H[k]*y
        cy += C[k]*y
        hcol += H[k]*Q[i]
        ccol += C[k]*Q[i]
        P[i] = T*Q[i]+u*y

    A = L*G[2]-T*hcol[2]+(1-t)*r*hy[2]-M[2]-r*first(ccol)
    J = r*first(cy)-first(bb)+theta*r*value(ccol)
    # Use the wider Lean allowances, including |j0| <= .005. D^2 M >= 0,
    # so only the upper bound F <= 1.00001 is needed for a lower price.
    eh, ec = (5e-7, 1.2e-6) if index else (4e-7, 1e-6)
    errors = (eh*(T*N[2]-(1-t)*r*y1[2]), 1e-5*M[2], (ec+1e-5)*r*first(N),
              .005*first(M), ec*r*(first(y1)+theta*value(N)))
    mass, V = value(M), r*value(N)
    d = r*((r*r-1)/(1-t)-r*x*V)
    price = L*value(G)-1.01*mass
    beta_d = float(s.beta)*d
    W = mass+s.ap*np.maximum(0, price+np.minimum(beta_d, beta_max*d))
    # On x <= 0, d >= 0; drop max(0,...) but retain the lower beta endpoint.
    # On x >= 0 dropping the entire excess gives a smooth minorant too.
    lower = mass if positive else mass+s.ap*(price+beta_d)
    return np.stack((A, J, V, lower, *errors, W), axis=-1)


def margins(s, A, J, V, W):
    return np.stack((A, W, s.av*A*W-V*V, float(s.aj)*A*W-J*J), axis=-1)


def pointwise(s, rows, r, t, T, x):
    A, J, V = rows[:, :3].T
    slack = margins(s, A-abs(rows[:, 4:7]).sum(1), abs(J)+abs(rows[:, 7:9]).sum(1), V, rows[:, 9])
    feasible = T <= r*x*t+np.sqrt((1-t*r*r)*(1-t*x*x))+1e-14
    return np.array([slack.min(0), slack[feasible].min(0)])


@cache
def nodes(n):
    return np.cos(np.linspace(0, np.pi, n))


@cache
def transform(n):
    # Chebyshev-Lobatto interpolation, with unhalved constant coefficients.
    c = chebvander(nodes(n), n-1).T * (2/(n-1))
    c[[0, -1]] *= .5
    c[:, [0, -1]] *= .5
    return c


@cache
def bernstein(n, degree):
    # T_j(2z-1) expressed directly in elevated degree, no power conversion.
    return np.array([[sum((-1)**(j-k)*comb(2*j, 2*k)*comb(degree-j, i-k)
                          for k in range(min(i, j)+1))/comb(degree, i)
                      for j in range(n)] for i in range(degree+1)])


def tensor(data, matrices):
    for i, matrix in enumerate(matrices):
        data = np.moveaxis(np.tensordot(matrix, data, axes=(1, i)), 0, i)
    return data


def pilot(index, co, positive):
    s = STRIPS[index]
    grid = GRIDS[index]
    head, degree = DEGREES[index][positive]
    x_range = (0, (2, 2.625, 3.25)[index]) if positive else (-float(s.cutoff), 0)
    ranges = ((s.r0/1000, s.r1/1000), (0, 1/41), (0, 1), x_range)
    axes = [(a+b)/2+(b-a)/2*nodes(n) for (a, b), n in zip(ranges, grid)]
    points = [v.ravel() for v in np.meshgrid(*axes, indexing='ij')]
    rows = evaluate(index, co, *points, positive)
    direct = pointwise(s, rows, *points)
    signed = tensor(rows[:, :9].reshape(*grid, 9), map(transform, grid))
    kept = signed[tuple(slice(n+1) for n in head) + (slice(4),)]
    axes4 = (0, 1, 2, 3)
    norm = abs(signed).sum(axes4)
    error = norm[:4]-abs(kept).sum(axes4)+.01
    error[0] += norm[4:7].sum()
    error[1] += norm[7:9].sum()
    controls = tensor(kept, [bernstein(n+1, d) for n, d in zip(head, degree)]).reshape(-1, 4)
    A, J, V, W = controls.T
    slack = margins(s, A-error[0], abs(J)+error[1], abs(V)+error[2], W-error[3])
    return direct, len(controls), error, slack.min(0)


def near_axis(index, co):
    s = STRIPS[index]
    r, t, T, step = (v.ravel() for v in np.meshgrid(
        np.linspace(s.r0/1000, s.r1/1000, 4), [0, 1/73, 1/41],
        np.linspace(0, 1, 6), [-1e-10, 0, 1e-10], indexing='ij'))
    x = (r-1/r)*T/(1-t)+step
    return pointwise(s, evaluate(index, co, r, t, T, x, True), r, t, T, x)


def main():
    source = DATA.read_text(encoding='utf8')
    np.set_printoptions(precision=7, suppress=True)
    print('Float pilot only. Slacks A, W, avAW-V^2, ajAW-J^2; budgets A, J, V, W.')
    for i, s in enumerate(STRIPS):
        co = coefficients(s, source)
        axis = near_axis(i, co)
        print(s.table, 'grid', GRIDS[i], 'axis +/- 1e-10', axis[0])
        for positive in (False, True):
            direct, count, budget, slack = pilot(i, co, positive)
            print(' x >= 0' if positive else ' x <= 0', 'all', direct[0], 'feasible', direct[1])
            print(' ', DEGREES[i][positive], count, 'controls; budget', budget, 'slack', slack)
            if not (np.all(axis > 0) and np.all(direct > 0) and np.all(slack > 0)):
                raise ArithmeticError(f'nonpositive middle margin: {s.table} positive={positive}')


if __name__ == '__main__':
    main()
