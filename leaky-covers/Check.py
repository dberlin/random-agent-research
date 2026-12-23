"""Exact controls for certificate selection under atomic product measures."""

from fractions import Fraction as Q
from itertools import product


def hit(term, x):
    mask, value, _, _ = term
    return x & mask == value


def conflicts(t, u):
    return bool(t[0] & u[0] & (t[1] ^ u[1]))


def check_cover(terms, truth, rho):
    n = (len(truth)-1).bit_length()
    points = range(len(truth))
    weight = sum(t[3] for t in terms)
    correct = [[t for t in terms if t[2] == truth[x] and hit(t, x)] for x in points]
    for x in points:
        assert sum(t[3] for t in correct[x]) >= 1
        for c in {u[2] for u in terms} - {truth[x]}:
            assert sum(u[3] for u in terms if u[2] == c and hit(u, x)) <= rho
    count = 0
    for law in product((Q(0), Q(1, 3), Q(1, 2), Q(1)), repeat=n):
        probs = []
        for x in points:
            p = Q(1)
            for i, q in enumerate(law):
                p *= q if x >> i & 1 else 1-q
            probs.append(p)
        large = [t for t in terms if 4*weight*sum(probs[x] for x in points if hit(t, x)) >= 1]
        score = [sum(t[3] for t in large if t[2] == truth[x] and hit(t, x)) for x in points]
        z = max((x for x in points if probs[x]), key=score.__getitem__)
        assert score[z] >= Q(3, 4)
        draws = [t for t in large if hit(t, z) and t[2] == truth[z]]
        # Purity must hold also at points of product probability zero.
        assert all(truth[x] == truth[z] or not all(hit(t, x) for t in draws) for x in points)
        for y in points:
            if truth[y] == truth[z]:
                continue
            diff = y ^ z
            if any(((x ^ z) & ~diff) == 0 and x != y and truth[x] != truth[z] for x in points):
                continue
            marked = Q(0)
            for u in correct[y]:
                h = sum(t[3] for t in draws if conflicts(t, u)) / score[z]
                if (1-h <= 4*rho if rho <= Q(1, 16) else h >= Q(1, 12)):
                    marked += u[3]
            assert marked >= Q(1, 12)
            count += 1
        # Projection onto a pure certificate: the surviving wrong-label mass
        # NOT conflicting with its literal assignments is bounded per label.
        mask = 0
        for t in draws:
            mask |= t[0]
        for y in points:
            if truth[y] != truth[z]:
                projected = (y & ~mask) | (z & mask)
                assert truth[projected] == truth[z]
                assert sum(t[3] for t in correct[y] if hit(t, projected)) <= rho
    return count


def main():
    checks = 0
    for truth in ((0, 1, 1, 1), (0, 1, 2, 2), (0, 1, 1, 0)):
        for rho in (Q(0), Q(1, 32), Q(1, 16), Q(1, 2)):
            terms = [(3, x, c, 1-rho) for x, c in enumerate(truth)]
            # Several false labels can simultaneously attain the individual cap.
            terms += [(0, 0, c, rho) for c in range(6) if rho]
            checks += check_cover(terms, truth, rho)
    # The AND of two literals and its complement, with genuinely nonpure hits.
    terms = [(1, 1, 1, Q(1, 2)), (2, 2, 1, Q(1, 2)),
             (1, 0, 0, Q(1)), (2, 0, 0, Q(1))]
    checks += check_cover(terms, (0, 0, 0, 1), Q(1, 2))
    print(f'{checks} minimal flip checks, including zero-probability endpoints, passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    main()
