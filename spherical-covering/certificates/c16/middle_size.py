"""Strip III storage pilot (NumPy/SciPy), not a residual certificate.

Compare direct 4D Hermite interpolation to homogeneous ordinary rows in two
Chebyshev variables. Float64 counts, especially near 1e-14, are estimates;
the finite transforms, seed series and fixed point solves are truncated.
A certificate must replay *signed residuals* on the rounded source integers.
"""
from math import prod

import numpy as np
from numpy.polynomial.polynomial import polyval
from scipy.fft import dctn

from middle import nodes, seeds


CUTS = (1e-10, 1e-14)
GRID = (16, 21, 28, 34)  # R,tau,T,x nodes for the direct pilot
NT, NZ = 36, 76  # retained mode counts for the homogeneous pilot


class Sizes:
    """Count slots in the support, per-row bounding boxes, and one common box."""
    def __init__(self, dim):
        self.count = 0
        self.sparse = np.zeros(len(CUTS), dtype=int)
        self.boxes = np.zeros(len(CUTS), dtype=int)
        self.extent = np.zeros((len(CUTS), dim), dtype=int)
        self.edge = np.zeros(dim)

    def add(self, data):
        self.count += 1
        mag = abs(data)
        for i in range(data.ndim):
            self.edge[i] = max(self.edge[i], np.moveaxis(mag, i, 0)[-1].max())
        for k, eps in enumerate(CUTS):
            support = np.nonzero(mag > eps)
            lengths = [v.max(initial=-1)+1 for v in support]
            self.sparse[k] += support[0].size
            self.boxes[k] += prod(lengths)
            self.extent[k] = np.maximum(self.extent[k], lengths)

    def report(self, label):
        print(label, self.count, 'rows; peak outer faces', self.edge)
        for k, eps in enumerate(CUTS):
            print(f' {eps:g}: sparse {self.sparse[k]}, boxes {self.boxes[k]},',
                  'common', self.extent[k], 'x', self.count, '=', prod(self.extent[k])*self.count)


def direct(positive):
    """Stream M,G,Q1,Y1,...,Q25,Y25 on the two middle.py half-domains.

    For each (R,tau,T), pack v,b once, then d at all x nodes. In particular
    the common diagonal coordinates v,b need only one 3D transform per row.
    """
    nr, nt, nT, nx = GRID
    r = 2.225+.225*nodes(nr)[:, None, None, None]
    t = (nodes(nt)[None, :, None, None]+1)/82
    T = (nodes(nT)[None, None, :, None]+1)/2
    x = (nodes(nx)+1)*1.625 if positive else (nodes(nx)-1)*1.125
    a, u = (r-1/r)*T/(1-t), r*t

    def power(seed, c, linear):
        p = [seed, linear]
        for j in range(118):
            p.append((c+j*t)*p[j]/(j+2))
        v = b = d = 0
        for h in reversed(p):
            v, b, d = a*v+h, a*b+v, x*d+b
        return np.concatenate((v, b, d), axis=-1)

    def times_x(p):
        out = np.empty_like(p)
        out[..., :1] = a*p[..., :1]
        out[..., 1:2] = a*p[..., 1:2]+p[..., :1]
        out[..., 2:] = x*p[..., 2:]+p[..., 1:2]
        return out

    def divide_radial(p):
        v = p[..., :1]/(1-t*a*a)
        b = (p[..., 1:2]+2*t*a*v)/(1-t*a*a)
        d = (p[..., 2:]+t*((x+a)*b+v))/(1-t*x*x)
        return np.concatenate((v, b, d), axis=-1)

    m0, n0 = seeds()
    M = power(polyval(t, m0), 1-t, -1)
    yield M
    yield power(1, 1-t, 0)
    q = [np.zeros_like(M), power(polyval(t, n0), 1, -1)]
    p = [M, 0]
    one = np.zeros_like(M)
    one[..., 0] = 1
    lin = u*one-t*T*times_x(one)
    mono = 1
    for m in range(1, 26):
        i = m % 2
        f = 1+(m-2)*t
        if m > 1:
            q[i] = divide_radial((1-t)*(T*p[i]-u*times_x(p[i])) + mono*lin +
                                 (m-2)*((t*T*T+u*u)*q[i]-2*t*T*u*times_x(q[i])))/f
            mono = mono*T
        y = (mono*one+(m-1)*u*p[i])/f-times_x(q[i])
        p[i] = T*q[i]+u*y
        yield q[i]
        yield y


def cosine_modes(data):
    out = dctn(data, type=1, workers=1)
    out /= prod(n-1 for n in data.shape)
    for i in range(data.ndim):
        np.moveaxis(out, i, 0)[[0, -1]] *= .5
    return out


def affine(p, b, a, axis):
    """Multiply a truncated Chebyshev tensor by b+a*coordinate."""
    v = np.moveaxis(p, axis, 0)
    out = b*v
    out[:-1] += (a/2)*v[1:]
    out[1:] += (a/2)*v[:-1]
    out[1] += (a/2)*v[0]
    return np.moveaxis(out, 0, axis)


def tau(p):
    return affine(p, 1/82, 1/82, -2)


def w(p):
    return 2.45*tau(p)


def z(p):
    # One interval containing every x and a in every strip.
    return affine(p, .5, 2.75, -1)


def ordinary_seeds(one):
    p = np.zeros((3, NT, NZ))
    for j, row in enumerate(seeds()):
        for h in reversed(row):
            p[j] = tau(p[j])+h*one
    p[2] = one
    linear = np.zeros_like(p)
    linear[:2] = -one
    coef = [p, linear]
    offset = np.array([1, 0, 1])[:, None, None]
    for j in range(180):
        coef.append((coef[j]+(j-offset)*tau(coef[j]))/(j+2))
    result = coef[-1]
    for c in coef[-2::-1]:
        result = z(result)+c
    return result


def divide_factor(p, m):
    # Solve (1+m*tau)q=p by a centered Neumann series; |m/(82+m)| <= 23/105.
    out = p
    for _ in range(40):
        out = p-affine(out, 0, m/(82+m), -2)
    return out/(1+m/82)


def radial(p):
    out = p
    for _ in range(48):
        out = p+tau(z(z(out)))
    return out


def homogeneous():
    """Q_n,Y_n = sum_j T^(n-1-j) (R/2.45)^j f[n,j](tau,z).

    Multiplication by T preserves the j index; multiplication by u=R*tau
    shifts it by one and multiplies the plane by w=2.45*tau. Each residual
    coefficient uses only low-degree shifts of a few bivariate planes.
    """
    one = np.zeros((NT, NZ))
    one[0, 0] = 1
    M, N, G = ordinary_seeds(one)
    yield M[None]
    yield G[None]
    q = [None, N[None]]
    y1 = divide_factor(one, -1)-z(N)
    yield q[1]
    yield y1[None]
    p = [M[None], np.stack((N, w(y1)))]
    for m in range(24):
        i = m % 2
        rhs = np.zeros((m+2, NT, NZ))
        rhs[:-1] = p[i]
        rhs[1:] -= w(z(p[i]))
        rhs -= tau(rhs)
        if m:
            rhs[:-2] += m*tau(q[i])
            rhs[1:-1] -= 2*m*w(tau(z(q[i])))
            rhs[2:] += m*w(w(q[i]))
        rhs[0] -= tau(z(one))
        rhs[1] += w(one)
        q[i] = radial(divide_factor(rhs, m))
        rhs[0] = one
        rhs[1:] = (m+1)*w(p[i])
        y = divide_factor(rhs, m)-z(q[i])
        p[i] = np.zeros((m+3, NT, NZ))
        p[i][:-1] = q[i]
        p[i][1:] += w(y)
        yield q[i]
        yield y


def main():
    np.set_printoptions(precision=3)
    print('Float estimates only. Coefficient cutoffs are not residual bounds.')
    for positive in (False, True):
        diagonal, divided = Sizes(3), Sizes(4)
        for row in direct(positive):
            if not positive:
                diagonal.add(cosine_modes(row[..., 0]))
                diagonal.add(cosine_modes(row[..., 1]))
            divided.add(cosine_modes(row[..., 2:]))
        if not positive:
            diagonal.report('Shared v,b')
        divided.report('Positive d' if positive else 'Negative d')

    # For z=.5+2.75 Z the Hermite norm is bounded using the first and
    # second derivative maxima of T_k(Z), with the Taylor factor 1/2.
    k2 = np.arange(NZ+2)**2
    factor = np.maximum(1, np.maximum(k2/11, k2*(k2-1)/(96*2.75**2)))
    planes = Sizes(2)
    targets = (*CUTS, 1e-16)
    retained = np.zeros(len(targets), dtype=int)
    for row in homogeneous():
        for plane in row:
            planes.add(plane)
        # Drop the smallest weighted modes until the per-row budget is reached.
        mass = np.sort((abs(row)*factor[:NZ]).ravel()).cumsum()
        retained += mass.size-np.searchsorted(mass, targets, side='right')
    planes.report('Homogeneous, all strips')
    for eps, count in zip(targets, retained):
        print(f' Weighted truncation {eps:g} per row: {count} retained')
    # Conditional only: a rounded integer replay must actually pass this cap.
    # At most 25 homogeneous slices; residual multiplication expands the
    # two mode ranges to [-3,NT+2],[-2,NZ+1] before folding negative modes.
    lanes = 25*(NT+6)*(NZ+4)
    print('Source rectangle:', planes.count*NT*NZ, 'slots before packing and guards')
    print(f'If residual lanes <= 2^-80, Hermite norm <= {lanes*factor.max()*2**-80:.3g}')


if __name__ == '__main__':
    main()
