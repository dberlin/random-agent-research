"""Finite checks for the paper (standard library only).

Sets are bitmasks over a small ground set; a box is a pair (X, Y) of tuples of bitmasks.

Checks:
  * The protocol of Section 3, run on every rectangle it reaches, for random families X, Y of
    subsets of ground sets of 5 to 10 elements (families of 2 to 16 sets) and for a few structured families: the trace count
    (at most d traces per player), the many-subsets cut (at most d - ceil(d/2) + 1 <= 3d/4
    answers), the bound 7d/8 after every announcement, the crossed-witness step (more than 3d/4
    common partners, and S u T below an answer of the pre-stage box), the emptiness of the box
    after 2b silent stages, the phase cost <= 5b, terminal rectangles with one answer, and the total worst-case cost
    <= 30 b^2 + 6. The largest number of silent stages and of phases seen are printed.
  * The trivial protocol (2d bits): equal traces on P determine the answer.
  * The arithmetic of Section 4: 7^6 * 2 < 8^6, (3d+1)^2 > 8 (d-1)^2, and the phase budget.
  * The partition encoding of Section 5 and the promise example (n + 1 answers under the
    unique-intersection promise).
None of this is part of a proof.
"""

import random
import time
from functools import lru_cache
from itertools import product


def clog(d):
    """ceil(log2 d) for d >= 1."""
    return (d - 1).bit_length()


def image(X, Y):
    return frozenset(x & y for x in X for y in Y)


def sub(a, b):
    return a & b == a


def canon(X, Y):
    return (tuple(sorted(set(X))), tuple(sorted(set(Y))))


STATS = {"phases": 0, "stages": 0, "many": 0, "few": 0}


@lru_cache(maxsize=None)
def run(X, Y, depth=0):
    """Worst-case number of bits of the protocol on the box X x Y, asserting every step."""
    P = image(X, Y)
    d = len(P)
    STATS["phases"] = max(STATS["phases"], depth)
    if d <= 1:
        return 0
    b = clog(d)
    if d <= 3:
        # terminal: each player reports {S in P : S subset of input}; the answer is the largest
        # member of P passing all reports
        for x in X:
            for y in Y:
                passing = [S for S in P if sub(S, x) and sub(S, y)]
                assert (x & y) in passing and all(sub(S, x & y) for S in passing)
        return 2 * d
    Pl = sorted(P)
    down = {U: sum(1 for T in Pl if sub(T, U)) for U in Pl}
    U = max(Pl, key=lambda u: (down[u], -u))
    if 2 * down[U] >= d:
        STATS["many"] += 1
        gx, gy = {}, {}
        for x in X:
            gx.setdefault(x & U, []).append(x)
        for y in Y:
            gy.setdefault(y & U, []).append(y)
        assert len(gx) <= d and len(gy) <= d, "trace count"
        traces = {S & U for S in P}
        assert set(gx) <= traces and set(gy) <= traces
        worst = 0
        for xs in gx.values():
            for ys in gy.values():
                c = image(xs, ys)
                assert len(c) <= d - (d + 1) // 2 + 1, "many cut"
                assert 4 * len(c) <= 3 * d and 8 * len(c) <= 7 * d
                worst = max(worst, run(*canon(xs, ys), depth + 1))
        return 2 * b + worst
    STATS["few"] += 1
    k = 2 * b
    cX, cY = X, Y
    worst = 0
    for j in range(k):
        NA = {S: image([x for x in cX if sub(S, x)], cY) for S in Pl}
        NB = {S: image(cX, [y for y in cY if sub(S, y)]) for S in Pl}
        weakA = [S for S in Pl if 8 * len(NA[S]) <= 7 * d]
        weakB = [S for S in Pl if 8 * len(NB[S]) <= 7 * d]
        silA = tuple(x for x in cX if not any(sub(S, x) for S in weakA))
        silB = tuple(y for y in cY if not any(sub(S, y) for S in weakB))
        # Alice speaks: 2j bits of earlier silence, 1 + b bits now
        spokeA = {}
        for x in cX:
            S = next((S for S in weakA if sub(S, x)), None)
            if S is not None:
                spokeA.setdefault(S, []).append(x)
        for S, xs in spokeA.items():
            c = image(xs, cY)
            assert c <= NA[S] and 8 * len(c) <= 7 * d
            assert 2 * j + 1 + b <= 5 * b
            worst = max(worst, 2 * j + 1 + b + run(*canon(xs, cY), depth + 1))
        # Bob speaks after Alice was silent: 2j + 2 + b bits
        if silA:
            spokeB = {}
            for y in cY:
                S = next((S for S in weakB if sub(S, y)), None)
                if S is not None:
                    spokeB.setdefault(S, []).append(y)
            for S, ys in spokeB.items():
                c = image(silA, ys)
                assert c <= NB[S] and 8 * len(c) <= 7 * d
                assert 2 * j + 2 + b <= 5 * b
                worst = max(worst, 2 * j + 2 + b + run(*canon(silA, ys), depth + 1))
        if not silA or not silB:
            STATS["stages"] = max(STATS["stages"], j + 1)
            return worst
        prev = image(cX, cY)
        for S in image(silA, silB):
            I = NA[S] & NB[S]
            assert 4 * len(I) > 3 * d, "crossed-witness intersection"
            for T in I:
                assert any(sub(S | T, W) for W in prev), "crossed witness"
        cX, cY = silA, silB
    raise AssertionError("silent box survived 2b stages")


def random_family(rng, n, m, density):
    return tuple(sorted({sum(1 << i for i in range(n) if rng.random() < density)
                         for _ in range(m)}))


def check_protocol(rng):
    count = 0
    worst_ratio = 0.0
    for _ in range(400):
        n = rng.randint(5, 10)
        X = random_family(rng, n, rng.randint(2, 16), rng.choice([0.3, 0.5, 0.7, 0.85]))
        Y = random_family(rng, n, rng.randint(2, 16), rng.choice([0.3, 0.5, 0.7, 0.85]))
        d = len(image(X, Y))
        b = clog(d)
        cost = run(X, Y)
        assert cost <= 30 * b * b + 6
        assert d <= 2 ** max(cost, 0) or d <= 1
        if b:
            worst_ratio = max(worst_ratio, cost / (b * b))
        count += 1
    # structured: all subsets on one side, chains, partitions
    n = 6
    allsets = tuple(range(1 << n))
    chain = tuple((1 << i) - 1 for i in range(n + 1))
    for X, Y in [(allsets, chain), (chain, chain), (allsets[:20], allsets[30:50]),
                 (tuple(1 << i for i in range(n)), allsets)]:
        d = len(image(X, Y))
        assert run(*canon(X, Y)) <= 30 * clog(d) ** 2 + 6
        count += 1
    return (f"protocol: {count} rectangles, all steps verified, cost <= 30 b^2 + 6 "
            f"(largest cost / b^2 = {worst_ratio:.2f}; most silent stages in a phase "
            f"{STATS['stages']}; deepest phase {STATS['phases']}; many/few phases "
            f"{STATS['many']}/{STATS['few']})")


def check_trivial(rng):
    for _ in range(200):
        n = rng.randint(3, 7)
        X = random_family(rng, n, rng.randint(1, 6), 0.5)
        Y = random_family(rng, n, rng.randint(1, 6), 0.5)
        P = image(X, Y)
        tr = {}
        for x in X:
            for y in Y:
                key = (frozenset(S for S in P if sub(S, x)), frozenset(S for S in P if sub(S, y)))
                tr.setdefault(key, set()).add(x & y)
        assert all(len(v) == 1 for v in tr.values())
    return "trivial protocol: equal traces on P determine the answer (200 random rectangles)"


def check_arithmetic():
    assert 2 * 7 ** 6 < 8 ** 6 and 7 ** 6 < 2 ** 17
    for d in range(0, 5000):
        dm = max(d - 1, 0)
        assert (3 * d + 1) ** 2 > 8 * dm ** 2
    for B in range(0, 60):
        assert 2 ** B * 7 ** (6 * B) < 4 * 8 ** (6 * B)
        assert 5 * B * (6 * B) + 6 == 30 * B * B + 6
    for d in range(4, 2000):
        assert 8 * (d - (d + 1) // 2 + 1) <= 7 * d and 4 * (d - (d + 1) // 2 + 1) <= 3 * d
    return "arithmetic: 2*7^6 < 8^6, (3d+1)^2 > 8(d-1)^2, phase budget, many-subsets cut"


def check_encodings(rng):
    # a partition of a random function into monochromatic rectangles gives singleton answers
    for _ in range(50):
        rows, cols = rng.randint(2, 6), rng.randint(2, 6)
        rects = []

        def split(R, C):
            if rng.random() < 0.35 or (len(R) == 1 and len(C) == 1):
                rects.append((R, C))
                return
            if len(R) > 1 and (len(C) == 1 or rng.random() < 0.5):
                k = rng.randint(1, len(R) - 1)
                split(R[:k], C)
                split(R[k:], C)
            else:
                k = rng.randint(1, len(C) - 1)
                split(R, C[:k])
                split(R, C[k:])

        split(list(range(rows)), list(range(cols)))
        X = tuple(sum(1 << i for i, (R, _) in enumerate(rects) if r in R) for r in range(rows))
        Y = tuple(sum(1 << i for i, (_, C) in enumerate(rects) if c in C) for c in range(cols))
        P = image(X, Y)
        assert all(bin(S).count("1") == 1 for S in P) and len(P) <= len(rects)
    # unique-intersection promise on n elements: n + 1 possible answers
    for n in range(1, 8):
        P = {x & y for x in range(1 << n) for y in range(1 << n) if bin(x & y).count("1") <= 1}
        assert len(P) == n + 1
    return "encodings: partitions give singleton answers (d <= chi); the promise has n + 1 answers"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    rng = random.Random(20261222)
    start = time.time()
    for fn in (lambda: check_protocol(rng), lambda: check_trivial(rng), check_arithmetic,
               lambda: check_encodings(rng)):
        t0 = time.time()
        msg = fn()
        print(f"{msg}  [{time.time() - t0:.1f}s]")
    print(f"all checks passed in {time.time() - start:.1f}s")
