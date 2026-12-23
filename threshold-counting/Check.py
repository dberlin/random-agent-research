"""Small independent checks for the finite reductions (standard library only)."""

from cmath import exp, pi
from fractions import Fraction as Q
from itertools import product
from math import prod


def phase(x):
    return exp(2j*pi*x)


def fourier(values, twist=0):
    m = len(values)
    return [sum(x*phase((twist-u/m)*i) for i, x in enumerate(values))/m for u in range(m)]


def grouped(score, modulus, positive):
    blocks = [[0.5]]
    for i in range(modulus.bit_length()-2):
        scale = 1 << i
        for sign in (-1, 1):
            freqs = [sign*r for r in range(scale, 2*scale) if r % 2]
            block = []
            for r in freqs:
                c = 2/(modulus*(1-phase(-r/modulus)))
                value = len(freqs)*c*phase((r*score % modulus)/modulus)
                assert abs(value) <= 0.500001
                block.append(value if positive else -value)
            blocks.append(block)
    return blocks


def check_thresholds():
    for modulus in (4, 8, 16, 32, 64, 128):
        for score in range(1-modulus//2, modulus//2):
            for positive in (False, True):
                estimate = sum(sum(b)/len(b) for b in grouped(score, modulus, positive))
                assert abs(estimate - ((score >= 0) == positive)) < 1e-11
    ties = 0
    for bits in product((-1, 1), repeat=5):
        a, b, c, d, e = bits
        scores = (a*b-c*d, b*c+d*e-2, a-c+e)
        ties += int(0 in scores)
        # An arbitrary nonmonotone Boolean operation on overlapping quadratic tests.
        exact = sum(s >= 0 for s in scores) == 2
        estimate = 0
        for z in product((False, True), repeat=3):
            if sum(z) != 2:
                continue
            groups = [grouped(s, m, b) for s, m, b in zip(scores, (8, 16, 32), z)]
            estimate += prod(sum(sum(block)/len(block) for block in group) for group in groups)
        assert abs(estimate-exact) < 1e-11
    assert 0 < ties < 32
    print('Half-grid reconstruction, both signs and overlapping predicates:', ties, 'tie inputs')


def check_packing():
    # Include noncoprime lengths, singleton axes, and non-grid twists.
    for lengths in ((1, 1, 1), (1, 4, 2), (3, 2, 5), (4, 4, 2), (3, 3, 3)):
        blocks = [[phase((j+1)/(m+3))/(1+j) for j in range(m)] for m in lengths]
        low, mid, high = blocks
        upper = [x*y for y in high for x in mid]
        packed = [x*y for y in upper for x in low]
        direct = fourier(packed)
        higher = fourier(upper)
        for u, value in enumerate(direct):
            a, v = divmod(u, len(upper))
            predicted = higher[v]*fourier(low, -v/len(packed))[a]
            assert abs(value-predicted) < 1e-11
        assert abs(direct[0]-prod(sum(b)/len(b) for b in blocks)) < 1e-12
    print('Mixed-radix twisted Fourier identities passed')


def check_gram():
    # Two future laws in a direct sum, arbitrary conjugate phases and a zero factor.
    vectors = [(0, 1j, 1, -1), (1, -1j, 0, 1), (1j, 1, -1, 0), (-1, 0, 1, 1j)]
    weights = [Q(i, 10) for i in (1, 2, 3, 4)]
    gram = [[Q(int(sum((a*b.conjugate()).real for a, b in zip(v, w))), 4)
             for v in vectors] for w in vectors]
    gamma = Q(1, 1024)
    approx = [[x + (-1)**(i+j)*gamma for j, x in enumerate(row)]
              for i, row in enumerate(gram)]
    counts = [0]*len(weights)
    last = 0
    for k in range(1, 97):
        def score(i):
            return approx[i][i]+2*sum((c-k*w)*a for c, w, a in zip(counts, weights, approx[i]))
        counts[min(range(4), key=score)] += 1
        delta = [c-k*w for c, w in zip(counts, weights)]
        energy = sum(x*y*gram[i][j] for i, x in enumerate(delta) for j, y in enumerate(delta))
        assert 0 <= energy <= last+1+8*k*gamma
        assert energy/k**2 <= Q(1, k)+8*gamma
        last = energy
    print('96 noisy Gram choices checked against the exact quadratic form')


def check_roots():
    # Separate strict and weak jumps at a repeated root on a discretized slice.
    for a, b in product(range(-2, 3), repeat=2):
        grid = range(-4, 5)
        h = lambda x: (-(x-a)**2 >= 0) != (x >= b)
        for x in grid:
            y = int(h(-5))
            for r in {a, b}:
                y += (int(h(r))-int(h(r-Q(1, 2))))*(x >= r)
                y += (int(h(r+Q(1, 2)))-int(h(r)))*(x > r)
            assert y == h(x)
    print('Strict and weak cumulative conventions, including coincident roots, passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    check_gram()
    check_thresholds()
    check_packing()
    check_roots()
