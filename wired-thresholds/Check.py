"""Small exact checks for collisions, joint characters and kernel averaging."""

from collections import Counter
from itertools import product


def dot(mask, x):
    return (mask & x).bit_count() % 2


def check_rows():
    # Each mask is constant on at least one eight-bit block, not a fixed common block.
    words = [sum(((1 << (2*z))-1) << (8*i) for i, z in enumerate(values))
             for values in product(range(5), repeat=3)]
    groups = [[x for x in words if x.bit_count() % 5 == r] for r in range(5)]
    assert all(len(group) == 25 for group in groups)
    for mask in product((0, 255, 1, 91, 142), repeat=3):
        if not {0, 255}.intersection(mask):
            continue
        u = sum(x << (8*i) for i, x in enumerate(mask))
        assert len({sum(dot(u, x) for x in group) for group in groups}) == 1
    # Without the constant block, even one sign can separate two laws.
    assert len({sum(dot(0x010101, x) for x in group) for group in groups}) > 1


def check_wires():
    # A shared table occurs with different coefficients in two modular tests.
    for a, b in product(range(6), repeat=2):
        for x in range(64):
            shared = dot(7, x) * dot(25, x)
            other = dot(17, x) ^ dot(10, x)
            u, v = 1+2*shared+other, 5+5*shared-2*other
            merged = a+5*b+(2*a+5*b)*shared+(a-2*b)*other
            assert (a*u+b*v-merged) % 6 == 0
            assert (3*(merged % 2)+4*(merged % 3)-merged) % 6 == 0
    # Recording only ports that themselves touch the row loses this table.
    columns = [tuple(dot(1, r) * dot(2, y) for r in range(2)) for y in (0, 2)]
    assert columns == [(0, 0), (0, 1)]


def check_cosets():
    # Integer Gaussian phases give an exact square; include duplicate and zero rows.
    for a, b in product(range(16), repeat=2):
        fibers = Counter()
        f = [1j ** ((x.bit_count()+2*dot(11, x)*dot(7, x)) % 4) for x in range(16)]
        kernel = [x for x in range(16) if not (dot(a, x) or dot(b, x))]
        for x, value in enumerate(f):
            fibers[dot(a, x)+2*dot(b, x)] += value
        square = sum((v*v.conjugate()).real for v in fibers.values())
        differences = sum(f[x]*f[x ^ h].conjugate() for h in kernel for x in range(16))
        assert square == differences
        weighted = sum((0, 1, -1, 1j)[key]*v for key, v in fibers.items())
        assert (weighted*weighted.conjugate()).real <= len(fibers)*square
    # Full marginal projections do not imply independence of complete blocks.
    diagonal = [(x, x) for x in range(4)]
    assert all(len({pair[i] for pair in diagonal}) == 4 for i in (0, 1))
    assert all(a == b for a, b in diagonal)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    check_rows()
    check_wires()
    check_cosets()
    print('Five row laws, 36 characters, 256 kernel squares and dependent blocks passed.')
