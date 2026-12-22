"""Exact certificates for Sections 9 to 12 of the paper.

Run with

    python CoverCertificates.py

The script needs only the standard library and takes a few seconds. All tests use integers or
exact fractions. It computes the table W(a, b) of Lemma 21, runs the finite enumerations quoted in
the text and compares every result with the list printed there; an assertion fails if they
differ. Unlike Check.py, this script is part of the proofs that quote it. At the end it checks
the graphs of Proposition 17 edge by edge for 2 <= k <= 7 (not part of a proof), and that the
96 vectors of Q_7 whose last two entries are not both 1 induce a subgraph of minimum degree 6
(Theorem 34; also proved in the text without the script). It repeats the arithmetic of Lemmas 34.2
to 34.4 (degree seven), which use the values T(s) and the results above but no further enumeration.

For graphs of average degree at least k (Sections 12.3 to 12.5) it checks the seven integer
certificates of Theorem 35.2, the prices of Lemma 35.5, and the numerical inequalities of Lemma 35.4,
Theorem 35.3 and Lemma 35.6. These checks do not use the table W. It also tests the inequalities of
Sections 12.2 to 12.4 on cubes, on the graphs of Proposition 17 and on random irregular
covers with a fixed seed, and checks the example of order 7 for k = 2; these tests are not part of a proof.
For graphs that are not bipartite (Section 12.6) it checks the graphs of Proposition 35.8 edge by edge for
k = 5, 7, 9 and the orders 6 and 8 of Proposition 35.10, and, on a few explicit graphs, Lemma 35.11 and the
edge count (16.14) of Proposition 35.12, the graphs of Proposition 35.13 for k = 4, 6 and the Kneser graph of
order 35; these checks are not part of a proof. For Theorem 35.14 it checks the two irregular graphs of order 16
(not part of a proof), and it carries out the finite step in Lemma 35.17, on which the statement on 4-regular
graphs of order 16 that are not bipartite depends. For Proposition 35.18 it lists all induced matchings with four
edges of these two graphs, computes all fractional covers of total weight 8 in exact fractions, and counts the l-fold
covers by 8l induced matchings for l = 1, 2, 3 (not part of a proof).
For Theorem 35.19 (degree six) it repeats the small tables and the arithmetic of Lemmas 35.22, 35.23, 35.26 and 35.27,
which are also proved in the text, and tests Lemmas 35.21, 35.22(a), 35.24 and 35.25(a), (c) and inequality (16.22) on examples (not part of a proof). Lemma 35.25(b)
depends on the table W through Lemmas 23 and 29.3. For the orders 58 to 63 it checks the finite steps of
Lemmas 35.28 to 35.45: all systems of blank neighbours and the deletions from the 5-cube in Lemma 35.28, the numbers of
Lemma 35.30(a), all types of pairs of matchings with 14 to 17 edges, the deficits, the six edges at a vertex and the final
sums. They are also proved in the text, except the value W(6, 7) = 22 and the enumeration of profiles in Lemma 35.40, which
use the table. It tests Lemma 35.30 and the inequalities (16.35) and (16.36) on Q_6, and it checks the four 4-regular graphs
of Proposition 35.46 (not part of a proof).

Conventions for Sections 9 to 12.1. H has a rows and b columns, together at most 51 vertices. For one
coordinate, x rows and y columns are covered, m edges of H lie in the matching and h edges of H have
both ends uncovered. The two sides of the coordinate are (x covered rows, b - y uncovered columns) and
(a - x uncovered rows, y covered columns).
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
from random import Random

LIMIT = 47
TABLE = 51


def pairs(t, e):
    """Smallest sum of binom(d_i, 2) over t integers d_i >= 0 with sum e."""
    q, r = divmod(e, t)
    return t * q * (q - 1) // 2 + q * r


def splits(a, b):
    """All varying coordinates: x, y, bound for m, bound for h, D = ab - bx - ay."""
    for x in range(a + 1):
        for y in range(b + 1):
            if 0 < x + b - y < a + b:
                yield x, y, min(x, y), (a - x) * (b - y), a * b - b * x - a * y


def table():
    """The table W(a, b), a + b <= TABLE, of Lemma 21."""
    W = {}
    for a in range(TABLE + 1):
        W[a, 0] = W[0, a] = 0
    for n in range(2, TABLE + 1):
        for b in range(1, n // 2 + 1):
            a = n - b
            rows = []
            for x, y, M, L, D in splits(a, b):
                inner = W[x, b - y] + W[a - x, y]
                s = x + b - y
                cap = inner + min(M + L, min(s, n - s) + (a - b) * b // n)
                rows.append((inner, M, L, D, cap))
            value = 0
            for e in range(min(a * b, max(t[4] for t in rows)), 0, -1):
                if 4 ** e > n ** n or pairs(a, e) > b * (b - 1) or pairs(b, e) > a * (a - 1):
                    continue
                zero, pos, neg = False, [], []
                for inner, M, L, D, _ in rows:
                    if e > inner + M + L:
                        continue
                    z = max(-M, e - inner - 2 * M)
                    if D == 0:
                        zero = zero or z <= 0
                    elif D > 0:
                        pos.append(Fraction(z, D))
                    else:
                        neg.append(Fraction(z, -D))
                if zero or (pos and neg and min(pos) + min(neg) <= 0):
                    value = e
                    break
            W[a, b] = W[b, a] = value
    return W


def equal_rows(W, a, b, d):
    """Coordinates of a graph with all row degrees d, with h <= m."""
    out = []
    for x, y, M, L, D in splits(a, b):
        for m in range(M + 1):
            P = d * x - m
            if not 0 <= P <= W[x, b - y]:
                continue
            for h in range(min(L, d * (a - x), m) + 1):
                Q = d * (a - x) - h
                if Q <= W[a - x, y]:
                    out.append((x, y, m, h, P, Q))
    return out


def crowded(r, s):
    """r >= s rows of degree >= 4 on s = 9, 10, 11 columns: excluded by Lemma 23 and W(9, 9) < 36."""
    return 9 <= s <= 11 and r >= s


def centre_profiles(W, u):
    """Lemma 23(c), u rows of degree 4 on u columns: the tuples (r, t, f)."""
    out = []
    for r in range(5, 2 * (u - 1) // 3 + 1):
        for t in range(u):
            f = 3 * r - (u - 1 - t)
            s = u - 1 - t - f
            if s < 0 or not 0 <= f <= comb(r, 2):
                continue
            nb = 3 if f > 2 + 2 * (r - 4) + comb(r - 4, 2) else 4
            for light in range(u - r + 1):
                heavy = u - r - light
                if heavy and f < 2:
                    continue
                if W[light, s + t] < 3 * light:
                    continue
                blank = min(r * t, heavy * t, heavy + t * (t - 1))
                if nb == 3 and blank < heavy:
                    continue
                if 4 * u <= 4 * r + light + W[light, s + t] + nb * heavy + blank:
                    out.append((r, t, f))
                    break
    return out


def pair_table(W, L):
    """The two opposite cells of two coordinates in Lemma 32."""
    A = {22: 1, 24: -1} if L == 46 else {22: 4, 25: -4} if L == 47 else {}
    ordinary = zero = special = 0
    best_F = best_S = best_E = None

    def bad(r, s):
        cap = W[r, s] if r + s <= LIMIT else r * s
        return 4 * r > cap or crowded(r, s)

    for X in range(22, L - 21):
        for x in range(X, L - 21):
            for a in range(max(0, X + x - L), min(X, x) + 1):
                for c in range(max(0, X + x - L), min(X, x) + 1):
                    u, v = L - X - x + c, L - X - x + a
                    if bad(a, c) or bad(u, v):
                        continue
                    if a + u == 0:
                        zero += 1
                        assert a == c == u == v == 0
                        continue
                    if (a, c, u, v) == (8, 8, 8, 8):
                        special += 1
                        continue
                    ordinary += 1
                    S = 5 * (a + u) + (A.get(X, 0) + A.get(x, 0)) * (c - a)
                    best_F = a + u if best_F is None else min(best_F, a + u)
                    if a == c:
                        best_E = a + u if best_E is None else min(best_E, a + u)
                    best_S = S if best_S is None else min(best_S, S)
    B = 5 * (22 ** 2 + (L - 22) ** 2)
    return ordinary, zero, special, best_F, best_E, best_S, L * best_S - B


def narrow(r, s):
    """r rows of degree >= 3 on s columns excluded by Lemma 22."""
    return s == 5 and r >= 5


def wide(r, s):
    """r rows of degree >= 4 on s columns excluded by Lemma 23 or by Lemma 29.3(b)."""
    return crowded(r, s) or (s == 12 and r >= 13)


def profiles(W, a, b, e, r, caps=None, reject=None, cheap=True):
    """Profiles (x, y, m, h, P, Q) of the varying coordinates of a subgraph with a rows, b columns,
    e edges and all row degrees at least r: x, y covered rows and columns, P and Q the edges in the
    side of the covered rows (x rows, b - y columns) and in the other side. With cheap, only h <= m.
    caps bounds P on given sizes of the side of the covered rows; reject excludes such sizes."""
    caps = caps or {}
    out = []
    for x in range(a + 1):
        for y in range(b + 1):
            if not 0 < x + b - y < a + b or (reject and reject(x, b - y)):
                continue
            p, q = min(W[x, b - y], caps.get((x, b - y), a * b)), W[a - x, y]
            if cheap and p + q + 2 * min(x, y) < e:
                continue
            for P in range(p + 1):
                for m in range(max(0, r * x - P), min(x, y) + 1):
                    for h in range((a - x) * (b - y) + 1):
                        Q = e - P - m - h
                        if (cheap and h > m) or Q < 0:
                            break
                        if Q <= q and Q + h >= r * (a - x):
                            out.append((x, y, m, h, P, Q))
    return out


def imbalance(a, b, t):
    """D = ab - bx - ay for a profile t."""
    return a * b - b * t[0] - a * t[1]


def new_bounds(W, top):
    """Lemmas 29.2 to 29.5."""
    def ties(got, a, b, e):
        """Profiles with h = m that can occur with m <= e / (ceil(e/a) + ceil(e/b))."""
        v = -(-e // a) - (-e // b)
        return [t for t in got if t[2] == t[3] and t[2] * v <= e]

    def strict(got):
        return [t for t in got if t[3] < t[2]]

    def run(a, b, e, r, want, caps=None, reject=None):
        got = profiles(W, a, b, e, r, caps, reject)
        assert sorted(got) == sorted(want), (a, b, e, r, got)
        print(f"{a} x {b} with {e} edges, row degrees >= {r}:", got)
        return got

    def split(n):
        """Most edges on n vertices in two nonempty parts without edges between them."""
        return max(top[i] + top[n - i] for i in range(1, n))

    # Lemma 29.2
    got = run(4, 3, 9, 0, [(2, 2, 2, 1, 2, 4), (2, 2, 2, 2, 1, 4), (2, 2, 2, 2, 2, 3)])
    assert all(imbalance(4, 3, t) == -2 for t in got)
    got = run(4, 4, 11, 0, [(2, 2, 2, 1, 4, 4), (2, 2, 2, 2, 3, 4), (2, 2, 2, 2, 4, 3),
                            (2, 3, 2, 2, 2, 5), (3, 2, 2, 2, 5, 2)])
    assert ties(got, 4, 4, 11) == []
    got = run(8, 8, 31, 0, [(4, 4, 4, 3, 12, 12), (4, 4, 4, 4, 11, 12), (4, 4, 4, 4, 12, 11)])
    assert ties(got, 8, 8, 31) == []
    got = run(6, 6, 20, 0, [(2, 4, 2, 2, 4, 12), (3, 3, 3, 3, 7, 7), (3, 4, 3, 3, 5, 9),
                            (4, 2, 2, 2, 12, 4), (4, 3, 3, 3, 9, 5), (4, 4, 4, 4, 6, 6)])
    assert ties(got, 6, 6, 20) == [(2, 4, 2, 2, 4, 12), (4, 2, 2, 2, 12, 4)]
    got = run(12, 12, 52, 0, [(4, 8, 4, 4, 12, 32), (6, 6, 6, 6, 20, 20), (7, 7, 7, 7, 19, 19),
                              (8, 4, 4, 4, 32, 12), (8, 8, 8, 8, 18, 18)])
    assert ties(got, 12, 12, 52) == [(4, 8, 4, 4, 12, 32), (8, 4, 4, 4, 32, 12)]
    got = run(7, 7, 25, 0, [(3, 4, 3, 3, 7, 12), (4, 3, 3, 3, 12, 7), (4, 4, 4, 3, 9, 9),
                            (4, 4, 4, 4, 8, 9), (4, 4, 4, 4, 9, 8)])
    assert [imbalance(7, 7, t) for t in got] == [0, 0, -7, -7, -7]
    assert split(6) == 5

    # Lemma 29.3
    caps3, caps4 = {}, {(7, 6): 21}
    got = run(5, 4, 13, 2, [(2, 2, 2, 2, 4, 5), (2, 3, 2, 2, 2, 7), (3, 2, 2, 2, 5, 4),
                            (3, 3, 3, 2, 3, 5)])
    assert ties(got, 5, 4, 13) == []
    caps3[5, 4] = 12
    got = run(9, 7, 29, 3, [(4, 4, 4, 3, 9, 13), (4, 4, 4, 4, 8, 13), (4, 4, 4, 4, 9, 12)], caps3)
    assert all(imbalance(9, 7, t) == -1 for t in got)
    caps4[9, 7] = 28
    run(9, 8, 32, 3, [(4, 4, 4, 3, 12, 13), (4, 4, 4, 4, 11, 13), (4, 4, 4, 4, 12, 12),
                      (4, 5, 4, 4, 9, 15), (5, 4, 4, 4, 12, 12), (5, 5, 5, 4, 10, 13),
                      (5, 5, 5, 5, 10, 12)], caps3)
    assert W[4, 4] == 12
    caps4[9, 8] = 31
    run(13, 12, 52, 4, [(4, 8, 4, 3, 12, 33), (4, 8, 4, 4, 12, 32), (6, 6, 6, 6, 18, 22),
                        (8, 5, 5, 5, 27, 15)], caps4, narrow)
    got = run(13, 13, 57, 4, [(6, 7, 6, 6, 20, 25), (7, 6, 6, 6, 25, 20), (7, 7, 7, 7, 21, 22),
                              (8, 5, 5, 5, 32, 15), (8, 6, 6, 6, 28, 17)], caps4, narrow)
    assert strict(got) == [] and ties(got, 13, 13, 57) == [(8, 5, 5, 5, 32, 15)]
    got = run(15, 13, 63, 4, [(7, 7, 7, 7, 21, 28)], caps4, narrow)
    assert imbalance(15, 13, got[0]) == -1
    got = run(17, 15, 76, 4, [(8, 8, 8, 7, 28, 33), (8, 8, 8, 8, 27, 33), (8, 8, 8, 8, 28, 32),
                              (9, 8, 8, 8, 28, 32)], caps4, narrow)
    assert [imbalance(17, 15, t) for t in got] == [-1, -1, -1, -16]
    got = run(17, 16, 79, 4, [(8, 8, 7, 7, 32, 33), (8, 8, 8, 6, 32, 33), (8, 8, 8, 7, 31, 33),
                              (8, 8, 8, 7, 32, 32), (8, 8, 8, 8, 30, 33), (8, 8, 8, 8, 31, 32),
                              (8, 8, 8, 8, 32, 31), (8, 9, 8, 8, 28, 35), (9, 8, 8, 8, 31, 32),
                              (9, 9, 9, 9, 28, 33)], caps4, narrow)
    assert ties(got, 17, 16, 79) == [(8, 8, 7, 7, 32, 33)]

    # Lemma 29.4
    assert W[13, 11] == 50 and split(9) == 12 and top[9] == 13 and split(13) == 20
    got = run(12, 13, 54, 4, [(6, 6, 6, 6, 22, 20), (6, 7, 6, 6, 20, 22), (7, 6, 6, 6, 25, 17),
                              (7, 7, 7, 7, 21, 19), (8, 5, 5, 4, 32, 13), (8, 5, 5, 5, 31, 13),
                              (8, 5, 5, 5, 32, 12), (8, 6, 6, 6, 28, 14)], caps4, narrow)
    assert strict(got) == [(8, 5, 5, 4, 32, 13)]
    assert ties(got, 12, 13, 54) == [(8, 5, 5, 5, 31, 13), (8, 5, 5, 5, 32, 12)]
    got = run(12, 12, 51, 4, [(4, 8, 4, 3, 12, 32), (4, 8, 4, 4, 12, 31), (6, 6, 6, 5, 20, 20),
                              (6, 6, 6, 6, 19, 20), (6, 6, 6, 6, 20, 19), (8, 4, 4, 4, 31, 12),
                              (8, 5, 5, 5, 28, 13)], caps4, narrow)
    assert [imbalance(12, 12, t) for t in got] == [0] * 6 + [-12]
    assert ties(got, 12, 12, 51) == [(4, 8, 4, 4, 12, 31), (8, 4, 4, 4, 31, 12),
                                     (8, 5, 5, 5, 28, 13)]
    got = run(14, 13, 59, 4, [(6, 7, 6, 5, 20, 28), (6, 7, 6, 6, 19, 28), (6, 7, 6, 6, 20, 27),
                              (7, 6, 6, 6, 25, 22), (7, 7, 7, 6, 21, 25), (7, 7, 7, 7, 21, 24),
                              (8, 6, 6, 5, 28, 20), (8, 6, 6, 6, 27, 20), (8, 6, 6, 6, 28, 19)],
              caps4, narrow)
    assert ties(got, 14, 13, 59) == []

    # Lemma 29.5
    caps5 = {(13, 13): 56, (14, 13): 59, (15, 13): 62, (17, 15): 75, (17, 16): 78}
    got = run(25, 24, 127, 5, [(8, 16, 8, 6, 32, 81), (8, 16, 8, 7, 32, 80), (8, 16, 8, 8, 32, 79),
                               (12, 12, 11, 11, 51, 54), (12, 12, 12, 11, 50, 54),
                               (12, 12, 12, 12, 49, 54), (12, 12, 12, 12, 50, 53),
                               (15, 10, 10, 10, 67, 40), (16, 10, 10, 10, 70, 37)], caps5, wide)
    assert W[12, 9] == 42 < 50 - 3 * 2
    rest = [t for t in got if t[0] > 8 and t[2] == t[3]]
    assert min(t[2] for t in rest) == 10 and max(t[1] - t[2] for t in rest) == 1
    assert 24 * -(-127 // 24) - 127 == 17
    got = run(26, 25, 134, 5, [(12, 13, 11, 11, 52, 60), (12, 13, 12, 10, 52, 60),
                               (12, 13, 12, 11, 51, 60), (12, 13, 12, 11, 52, 59),
                               (12, 13, 12, 12, 50, 60), (12, 13, 12, 12, 51, 59),
                               (12, 13, 12, 12, 52, 58), (13, 12, 12, 12, 56, 54),
                               (14, 12, 12, 11, 59, 52), (14, 12, 12, 12, 58, 52),
                               (14, 12, 12, 12, 59, 51), (15, 11, 11, 11, 67, 45),
                               (16, 10, 10, 10, 74, 40), (16, 11, 11, 11, 70, 42)], caps5, wide)
    rest = [t for t in got if t[2] == t[3] and t != (12, 13, 11, 11, 52, 60)]
    assert min(t[2] for t in rest) == 10 and max(t[1] - t[2] for t in rest) == 1
    assert 25 * -(-134 // 25) - 134 == 16


def degree_seven(top):
    """The arithmetic of Lemmas 34.2 to 34.4, with T(s) = top[s]."""
    # Lemma 34.2
    assert [B for B in range(1, 24) if 5 * (B + 1) <= top[2 * B + 1]] == [22, 23]
    assert [p for p in range(1, 22) if 5 * p <= top[2 * p]] == [16, 20, 21]
    assert top[32] == 80 and 5 * 25 + 2 == 127 and 5 * 26 + 4 == 134

    # Lemma 34.3, Step 1: shores of size N, largest matching of size s > N / 2
    left = [(N, s) for N in range(65, 96) for s in range(N // 2 + 1, N + 1)
            if s >= 7 * (52 + 3 * s - 2 * N)]
    assert left == [(95, 48)]
    # Step 4, for g / ell between 7 and 8 (linear in g), and Step 5
    assert 49 * Fraction(195, 7) == 1365 < 37 ** 2
    assert min(27 * g + 22 * (14 - g) - 11 * (g - 7) for g in (7, 8)) == 337 > 48 * 7
    assert 2 * (48 + 8) - 48 - 47 == 17 and 16 * 7 > 48 + 47

    # Lemma 34.4, Step 2: squares of the d for one row, 21 rows with a common neighbour
    margin = {s: Fraction(49, 4) + 21 * Fraction(9, 4) + Fraction(35 ** 2, 2 * s - 22)
              - Fraction(49 * (s - 44), 2) for s in range(33, 48)}
    assert min(margin.values()) == margin[47] == Fraction(217, 72)
    # Step 3: p, q equal to 16 or at least 22
    ok = lambda p: p == 16 or p >= 22
    third = {(s, drop, min(p, s - drop - p)) for s in range(33, 48) for drop in (8, 16)
             for p in range(s - drop + 1) if ok(p) and ok(s - drop - p)}
    assert third == {(40, 8, 16), (46, 8, 16), (47, 8, 16)}
    # Step 4 and the first case of Step 6
    assert [p for p in range(41) if ok(p) and ok(40 - p)] == [16, 24] and 6 * 8 > 2 * 8
    assert 4 * 6 > top[12] == 20 and 4 * 7 > top[14] == 25
    print("degree seven:", left, "least margin", margin[47], sorted(third))


HEX = {
    0: {(0, 1): "a", (1, 2): "b", (2, 3): "c", (3, 4): "a", (4, 5): "b", (0, 5): "d"},
    1: {(0, 3): "b", (2, 5): "a", (0, 1): "c", (4, 5): "c", (1, 2): "d", (3, 4): "d"},
}


def second_family(k):
    """Check of Proposition 17 for one k."""
    j = k - 2
    par = lambda q: bin(q).count("1") % 2
    vertices = [(q, r) for q in range(2 ** j) for r in range(6)]
    shore = {v: (par(v[0]) + v[1]) % 2 for v in vertices}
    classes = {}
    edges = {}
    for q, r in vertices:
        for i in range(j):
            q2 = q ^ (1 << i)
            if q < q2:
                even = (q, r) if shore[q, r] == 0 else (q2, r)
                label = (i, (even[0] >> i) & 1)
                edges[frozenset({(q, r), (q2, r)})] = label
        if r == 0:
            for (s, t), label in HEX[par(q)].items():
                edges[frozenset({(q, s), (q, t)})] = label
    degree = dict.fromkeys(vertices, 0)
    for e, label in edges.items():
        u, w = e
        assert shore[u] != shore[w]
        degree[u] += 1
        degree[w] += 1
        classes.setdefault(label, []).append(e)
    assert set(degree.values()) == {k} and len(vertices) == 3 * 2 ** (k - 1)
    assert len(classes) == 2 * k
    for label, cl in classes.items():
        covered = [v for e in cl for v in e]
        assert len(covered) == len(set(covered))
        cov = set(covered)
        assert all(edges[e] == label for e in edges if e <= cov)
        if k >= 3:
            assert 4 * len(cl) == len(vertices)


def halves_graph(k):
    """Check of Proposition 35.8 for one odd k >= 5. A word is a set of slots, stored as a bit mask:
    slot 2t + c_t for t < d = k - 4, then four slots for P and four for Q."""
    d = k - 4
    parts = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]

    def word(c, A, B):
        return (sum(1 << (2 * t + (c >> t & 1)) for t in range(d))
                + sum(1 << (2 * d + x) for x in A) + sum(1 << (2 * d + 4 + x) for x in B))

    words = [word(c, A, B) for c in range(2 ** d) for i in range(3) for A in parts[i]
             for B in parts[(i + (-1) ** bin(c).count("1")) % 3]]
    n = len(words)
    assert n == len(set(words)) == 3 * 2 ** (k - 2)
    assert all(bin(w).count("1") == k for w in words)
    nbr = {w: [] for w in words}
    classes = {}
    for u, w in combinations(words, 2):
        s = u & w
        if s and s & (s - 1) == 0:
            nbr[u].append(w)
            nbr[w].append(u)
            classes.setdefault(s, []).append((u, w))
    assert all(len(near) == k for near in nbr.values())
    assert sorted(classes) == [1 << s for s in range(2 * k)]
    for s, cl in classes.items():
        cov = {y for e in cl for y in e}
        assert len(cov) == 2 * len(cl) and 4 * len(cl) == n
        assert all(u & w == s for u in cov for w in nbr[u] if w in cov)
    m = sum(map(len, classes.values()))
    assert 2 * m == k * n
    side, stack, odd = {words[0]: 0}, [words[0]], False
    while stack:
        u = stack.pop()
        for w in nbr[u]:
            if w not in side:
                side[w] = 1 - side[u]
                stack.append(w)
            odd = odd or side[w] == side[u]
    assert len(side) == n and odd
    if k == 5:
        cycle = [word(0, (0, 1), (0, 2)), word(0, (2, 3), (1, 3)), word(1, (0, 1), (0, 3)),
                 word(0, (2, 3), (0, 2)), word(1, (0, 3), (1, 3))]
        assert len(set(cycle)) == 5 and set(cycle) <= set(words)
        assert [u & w for u, w in zip(cycle, cycle[1:] + cycle[:1])] == [
            1 << s for s in (0, 2 + 4 + 3, 2 + 4 + 0, 2 + 3, 2 + 0)]
    return n, m


def degree_three():
    """Proposition 35.10: the order 6 (all 3-regular graphs on six vertices) and the example of order 8."""
    def induced(e, f, edges):
        return not set(e) & set(f) and not any(tuple(sorted((x, y))) in edges for x in e for y in f)

    count = 0
    for es in combinations(list(combinations(range(6), 2)), 9):
        if any(sum(y in e for e in es) != 3 for y in range(6)):
            continue
        edges = set(es)
        if any(all((c >> x ^ c >> y) & 1 for x, y in es) for c in range(32)):
            continue
        count += 1
        assert not any(induced(e, f, edges) for e, f in combinations(es, 2))
    assert count == 60
    one = list(combinations(range(4), 2))
    two = [(x + 4, y + 4) for x, y in one]
    assert all(induced(e, f, set(one + two)) for e, f in zip(one, two))
    print("k = 3, not bipartite:", count, "labelled 3-regular graphs of order 6, none with an induced",
          "matching of 2 edges; order 8 occurs")


def degree_four():
    """Lemma 35.11 and the count (16.14) on explicit graphs, and the Kneser graph of order 35."""
    def circulant(n, steps):
        return n, {tuple(sorted((x, (x + s) % n))) for x in range(n) for s in steps}

    sets = [sum(1 << i for i in c) for c in combinations(range(7), 3)]
    edges = [(x, y) for x, y in combinations(range(35), 2) if not sets[x] & sets[y]]
    graphs = {
        "K_4": (4, set(combinations(range(4), 2))),
        "prism": (6, {(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3), (1, 4), (2, 5)}),
        "wheel": (6, {(0, i) for i in range(1, 6)} | {(1, 2), (2, 3), (3, 4), (4, 5), (1, 5)}),
        "K_5": circulant(5, (1, 2)), "octahedron": circulant(6, (1, 2)),
        "C_12(1, 2)": circulant(12, (1, 2)), "C_12(3, 4)": circulant(12, (3, 4)),
        "C_12(1, 5)": circulant(12, (1, 5)), "C_13(1, 5)": circulant(13, (1, 5)),
        "C_14(1, 4)": circulant(14, (1, 4)),
        "Q_4": (16, {(x, x | 1 << i) for x in range(16) for i in range(4) if not x >> i & 1}),
        "Kneser": (35, set(edges)),
    }
    triangles, regular = {}, 0
    for name, (n, es) in graphs.items():
        nbr = [{x + y - z for x, y in es if z in (x, y)} for z in range(n)]

        def together(e, f):
            """Two different edges that some induced matching contains."""
            return not set(e) & set(f) and not any(y in nbr[x] for x in e for y in f)

        found = [t for t in combinations(range(n), 3) if all(y in nbr[x] for x, y in combinations(t, 2))]
        for t in found:
            star = [e for e in es if set(e) & set(t)]
            assert len(star) == sum(len(nbr[x]) for x in t) - 3
            assert not any(together(e, f) for e, f in combinations(star, 2))
        triangles[name] = len(found)
        if all(len(near) == 4 for near in nbr):
            regular += 1
            meets = {e: {f for f in es if set(e) & set(f)} for e in es}
            assert all(len(near) == 7 for near in meets.values())
            assert all(meets[e].isdisjoint(meets[f]) for e, f in combinations(es, 2) if together(e, f))
    assert triangles["K_4"] == 4 and triangles["K_5"] == 10 and triangles["Q_4"] == triangles["Kneser"] == 0
    assert regular == 9
    print("Lemma 35.11, number of triangles checked:", triangles, "; seven edges at an edge:", regular, "graphs")

    classes = {}
    for x, y in edges:
        classes.setdefault(127 - (sets[x] | sets[y]), []).append((x, y))
    assert sorted(classes) == [1 << i for i in range(7)] and len(edges) == 70
    assert all(sum(z in e for e in edges) == 4 for z in range(35))
    for cl in classes.values():
        cov = {z for e in cl for z in e}
        assert len(cl) == 10 and len(cov) == 20 and sum(cov.issuperset(e) for e in edges) == 10
    arcs = [sum(1 << (3 * j + i) % 7 for i in range(3)) for j in range(7)]
    assert len(set(arcs)) == 7 and all(not arcs[j] & arcs[j - 1] for j in range(7))
    print("Kneser graph of order 35: 4-regular, 7 induced matchings of 10 edges, a cycle of length 7")


def even_degree(k):
    """Check of Proposition 35.13 for one even k >= 4: Q_k^+ without M_(1,0) and M_(2,0). Coordinate i of
    a vertex is bit i - 1."""
    n, full = 2 ** k, 2 ** k - 1
    classes = {}
    for x in range(n):
        for i in range(1, k + 1):
            if not x >> (i - 1) & 1:
                classes.setdefault((i, bin(x).count("1") % 2), []).append((x, x | 1 << (i - 1)))
        if x < full - x:
            classes.setdefault((k + 1, bin(x).count("1") % 2), []).append((x, full - x))
    assert len(classes) == 2 * k + 2
    del classes[1, 0], classes[2, 0]
    edges = [e for cl in classes.values() for e in cl]
    assert len(classes) == 2 * k and len(edges) == len(set(edges)) == k * n // 2
    for cl in classes.values():
        cov = {z for e in cl for z in e}
        assert 4 * len(cl) == n and len(cov) == 2 * len(cl)
        assert sum(x in cov and y in cov for x, y in edges) == len(cl)
    nbr = [[] for _ in range(n)]
    for x, y in edges:
        nbr[x].append(y)
        nbr[y].append(x)
    degrees = [len(near) for near in nbr]
    assert [degrees.count(d) for d in (k - 1, k, k + 1)] == [n // 4, n // 2, n // 4]
    cycle = [4, 5, 1, 3]
    for i in range(4, k + 1):
        cycle.append(cycle[-1] | 1 << (i - 1))
    assert len(set(cycle)) == k + 1 and k % 2 == 0
    assert all(cycle[j] in nbr[cycle[j - 1]] for j in range(k + 1))
    seen, stack = {0}, [0]
    while stack:
        for y in nbr[stack.pop()]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    assert len(seen) == n
    return n, len(edges)


def overlap_template(p, omitted, inner):
    """The graph of Lemma 35.17 before the edges between U and A + B and between A and B are chosen.
    Vertices: c_i = i, u_j = p + j, then the 8 - p vertices of A and the 8 - p vertices of B, on both sides
    first the partners of c_0, ..., c_(p-1) and then the pairs of the other matched edges. Returns the edges
    and the symmetries: permutations that preserve the edges, the sets C, U and {A, B} and the partners."""
    U, A, B = range(p, 2 * p), range(2 * p, 8 + p), range(8 + p, 16)
    edges = {(i, p + j) for i in range(p) for j in range(p) if j != omitted[i]}
    edges |= {(i, side[i]) for i in range(p) for side in (A, B)}
    edges |= {(side[i], side[i + 1]) for side in (A, B) for i in range(p, 8 - p, 2)}
    if inner:
        edges.add((U[1], U[2]))

    def moves(side):
        """The images of the pairs of a side: permute the pairs and exchange the ends of any of them."""
        two = [(side[i], side[i + 1]) for i in range(p, 8 - p, 2)]
        for order in permutations(two):
            for flip in product((0, 1), repeat=len(two)):
                yield [e[f ^ j] for e, f in zip(order, flip) for j in (0, 1)]

    group = []
    for r in permutations(range(p)):
        for s in permutations(U):
            for X, Y in ((A, B), (B, A)):
                for g, h in product(moves(X), moves(Y)):
                    group.append([*r, *s, *(X[i] for i in r), *g, *(Y[i] for i in r), *h])
    return edges, [g for g in group if {tuple(sorted((g[x], g[y]))) for x, y in edges} == edges]


def sparse(nbr, near):
    """No triangle with a vertex of near, and no vertex of near has three common neighbours with another
    vertex; nbr holds the neighbourhoods as bit masks."""
    for x in near:
        for y in range(len(nbr)):
            if y != x and (nbr[x] & nbr[y]).bit_count() > (0 if nbr[x] >> y & 1 else 2):
                return False
    return True


def in_four(nbr, x, y):
    """Whether the edge xy of a triangle-free 4-regular graph on 16 vertices is in an induced matching with
    four edges: two of the eight vertices far from it can be deleted so that three disjoint edges remain."""
    far = [z for z in range(16) if not (nbr[x] | nbr[y]) >> z & 1]
    assert len(far) == 8
    whole = sum(1 << z for z in far)
    return any(all((nbr[z] & whole & ~(1 << s | 1 << t)).bit_count() == 1 for z in far if z not in (s, t))
               for s, t in combinations(far, 2))


def short_overlaps(p, omitted, inner):
    """Lemma 35.17 for one configuration. Returns the number of symmetries, of placements of the edges between
    U and A + B, of these placements up to symmetry, of their completions, of all completions (with the
    placements counted without symmetry), and of the completions in which every edge is in an induced
    matching with four edges."""
    fixed, group = overlap_template(p, omitted, inner)
    U, A, B = range(p, 2 * p), range(2 * p, 8 + p), range(8 + p, 16)

    def graph(edges):
        nbr = [0] * 16
        for x, y in edges:
            nbr[x] |= 1 << y
            nbr[y] |= 1 << x
        return nbr

    parts = [[s for s in combinations([(u, x) for u in U for x in side], p - inner)
              if sparse(graph(fixed | set(s)), U)] for side in (A, B)]
    starts = set()
    for s, t in product(*parts):
        nbr = graph(fixed | set(s) | set(t))
        if all(nbr[u].bit_count() == 4 for u in U) and sparse(nbr, range(16)):
            starts.add(frozenset(s + t))
    found = [0, 0]

    def complete(nbr, left):
        if not left:
            assert all(near.bit_count() == 4 for near in nbr) and sparse(nbr, range(16))
            found[0] += 1
            found[1] += all(in_four(nbr, x, y) for x in range(16) for y in range(x) if nbr[x] >> y & 1)
            return
        x = left[0]
        free = [y for y in B if nbr[y].bit_count() < 4 and not nbr[y] & nbr[x]]
        for row in combinations(free, 4 - nbr[x].bit_count()):
            new = nbr[:]
            for y in row:
                new[x] |= 1 << y
                new[y] |= 1 << x
            if sparse(new, (x, *row)):
                complete(new, left[1:])

    placements, classes, completions, everything, good = len(starts), 0, 0, 0, 0
    while starts:
        s = next(iter(starts))
        orbit = {frozenset(tuple(sorted((g[x], g[y]))) for x, y in s) for g in group}
        assert orbit <= starts
        starts -= orbit
        found[:] = 0, 0
        complete(graph(fixed | s), list(A))
        classes += 1
        completions += found[0]
        everything += found[0] * len(orbit)
        good += found[1]
    return len(group), placements, classes, completions, everything, good


def order_sixteen():
    """Theorem 35.14: the two irregular graphs Y_2 and Y_4 on 16 vertices, and the finite step in Lemma 35.17
    (only the latter is part of a proof)."""
    # Y_2: h, h', a, b = 0, 1, 2, 3; x_i = 4 + i; y_i = 7 + i; z_j = 10 + j
    x, y, z = [4, 5, 6], [7, 8, 9], list(range(10, 16))
    diamond = [[(2, 3)] + [(x[i], y[(i + 1) % 3]) for i in range(3)]]
    for q, (r, s) in enumerate(((0, 2), (0, 3), (1, 2), (1, 3))):
        side = y if r == 0 else x
        diamond.append([(r, s)] + [(side[j % 3], z[j]) for j in range(q % 2, 6, 2)])
    diamond += [[(0, x[i]), (1, y[i]), (z[i + 1], z[i + 2]), (z[(i + 4) % 6], z[(i + 5) % 6])]
                for i in range(3)]
    # Y_4: h_i = i, l_i = 4 + i, u_(i, s) = 8 + 2i + s
    def u(i, s):
        return 8 + 2 * i + s
    four = [[(i, u(i, s)) for i in range(4)] for s in (0, 1)]
    for i, j in combinations(range(4), 2):
        g, k = (q for q in range(4) if q not in (i, j))
        four.append([(u(i, 0), u(j, 1)), (u(i, 1), u(j, 0)), (g, 4 + k), (k, 4 + g)])

    graphs = {}
    for name, classes, count, arms in (("Y_2", diamond, 2, (3, 1)), ("Y_4", four, 4, (2, 0))):
        edges = {tuple(sorted(e)) for cl in classes for e in cl}
        assert len(classes) == 8 and all(len(cl) == 4 for cl in classes) and len(edges) == 32
        graphs[name] = sorted(edges), {frozenset(tuple(sorted(e)) for e in cl) for cl in classes}
        nbr = [{p + q - v for p, q in edges if v in (p, q)} for v in range(16)]
        for cl in classes:
            cov = {v for e in cl for v in e}
            assert len(cov) == 8 and sum(cov.issuperset(e) for e in edges) == 4
        deg = [len(near) for near in nbr]
        assert [deg.count(d) for d in (3, 4, 5)] == [count, 16 - 2 * count, count]
        assert any(all(q in nbr[p] for p, q in zip(c, c[1:] + c[:1]))
                   for c in ([0, 2, 3], [0, u(0, 0), u(1, 1), u(2, 0), u(0, 1)]))
        lows = [v for v in range(16) if deg[v] == 3]
        e33 = sum(deg[p] == deg[q] == 3 for p, q in edges)
        e34 = sum(sorted((deg[p], deg[q])) == [3, 4] for p, q in edges)
        spent = 0
        for o in (v for v in range(16) if deg[v] == 5):
            i = sum(deg[v] == 4 for v in nbr[o])
            t = sum(q in nbr[p] for p, q in combinations(nbr[o], 2))
            assert (i, t) == arms and 16 - 6 >= 5 + 2 * i - t
            spent += 5 - i
        assert 3 * len(lows) == 2 * e33 + e34 + spent and e34 == 0
        if name == "Y_4":
            # the isomorphism with Q_4^-; coordinate i of a vertex of Q_4 is bit 4 - i
            hubs = [0b0001, 0b0010, 0b1100, 0b1111]
            image = hubs + [v ^ 0b1100 for v in hubs] + [0] * 8
            for i, v in enumerate(hubs):
                for w in (v ^ 0b1000, v ^ 0b0100):
                    image[u(i, (w >> 3 ^ w >> 1 ^ w) & 1)] = w
            assert sorted(image) == list(range(16))
            target = {tuple(sorted((v, v ^ 15))) for v in range(16)}
            for i in range(1, 5):
                bit = 1 << (4 - i)
                target |= {(v, v | bit) for v in range(16) if not v & bit
                           and not (i <= 2 and v.bit_count() % 2 == 0)}
            assert {tuple(sorted((image[p], image[q]))) for p, q in edges} == target
    print("two irregular graphs of order 16: 32 edges, 8 induced matchings of 4 edges; Y_4 is Q_4^-")

    cube = [sum(1 << (v ^ 1 << i) for i in range(4)) for v in range(16)]
    assert sparse(cube, range(16)) and all(in_four(cube, v, v ^ 1 << i) for v in range(16) for i in range(4))
    got = [short_overlaps(*c) for c in ((2, (None, None), 0), (3, (0, 1, 2), 0), (3, (2, 2, 1), 0),
                                        (3, (2, 2, 1), 1))]
    assert got == [(512, 176, 4, 680, 30656, 0), (48, 845, 31, 99, 3072, 0),
                   (16, 648, 48, 169, 2384, 0), (16, 176, 16, 71, 928, 0)]
    print("Lemma 35.17, (symmetries, placements, up to symmetry, completions, all completions, good):", got)
    return graphs


def induced_matchings(edges, size):
    """All induced matchings with the given number of edges."""
    have = set(edges)
    free = {(e, f) for e, f in combinations(edges, 2)
            if not set(e) & set(f) and not any((min(p, q), max(p, q)) in have for p in e for q in f)}
    found = [(e,) for e in edges]
    for _ in range(size - 1):
        found = [c + (e,) for c in found for e in edges if all((f, e) in free for f in c)]
    return [frozenset(c) for c in found]


def solve(rows):
    """Reduced row echelon form of a list of equations (coefficients, then the right side): {pivot: row}."""
    rows, done = [[Fraction(q) for q in row] for row in rows], {}
    for c in range(len(rows[0])):
        row = next((r for r in rows if r[c]), None)
        if row is None:
            continue
        rows.remove(row)
        row = [q / row[c] for q in row]
        rows = [[p - r[c] * q for p, q in zip(r, row)] if r[c] else r for r in rows]
        done = {d: [p - r[c] * q for p, q in zip(r, row)] if r[c] else r for d, r in done.items()}
        done[c] = row
    return done


def exact_covers(edges, slots):
    """The vertices of the polytope of all w >= 0 on the slots with sum 1 at every edge, and the dimension
    of the solution space of the equations. The polytope is bounded, so it is the convex hull."""
    n = len(slots)
    echelon = solve([[int(e in M) for M in slots] + [1] for e in edges])
    assert n not in echelon
    free = [c for c in range(n) if c not in echelon]
    # w_c as an affine function of the free coordinates: coefficients, then the constant
    forms = [[-echelon[c][f] for f in free] + [echelon[c][n]] if c in echelon
             else [Fraction(int(f == c)) for f in free] + [Fraction(0)] for c in range(n)]
    corners = set()
    for tight in combinations(range(n), len(free)):
        point = solve([forms[c][:-1] + [-forms[c][-1]] for c in tight]) if free else {}
        if sorted(point) == list(range(len(free))):
            at = [point[i][-1] for i in range(len(free))] + [1]
            w = tuple(sum(p * q for p, q in zip(form, at)) for form in forms)
            if min(w) >= 0:
                corners.add(w)
    return corners, len(free)


def exact_lists(edges, slots, ell):
    """All ways to choose multiplicities of the slots so that every edge is covered exactly ell times."""
    last = {e: max(i for i, M in enumerate(slots) if e in M) for e in edges}
    lists = []

    def extend(i, chosen, need):
        if i == len(slots):
            lists.append(tuple(chosen))
            return
        for q in range(min(need[e] for e in slots[i]) + 1):
            left = {e: need[e] - q * (e in slots[i]) for e in edges}
            if not any(left[e] for e in slots[i] if last[e] == i):
                extend(i + 1, chosen + [q], left)

    extend(0, [], dict.fromkeys(edges, ell))
    return lists


def automorphisms(edges):
    nbr = [{p + q - v for p, q in edges if v in (p, q)} for v in range(16)]
    order = [0]
    while len(order) < 16:
        order.append(min(v for u in order for v in nbr[u] if v not in order))
    maps = [{}]
    for v in order:
        maps = [{**f, v: w} for f in maps for w in range(16)
                if w not in f.values() and len(nbr[w]) == len(nbr[v])
                and all((u in nbr[v]) == (f[u] in nbr[w]) for u in f)]
    return maps


def optimal_covers(graphs):
    """Proposition 35.18: all fractional covers of Y_2 and Y_4 of total weight 8 and all l-fold covers by 8l
    induced matchings for l = 1, 2, 3 (not part of a proof)."""
    report = {}
    for name, (edges, printed) in graphs.items():
        assert not induced_matchings(edges, 5)
        slots = induced_matchings(edges, 4)
        assert len(slots) == len(set(slots)) == (16 if name == "Y_2" else 8) and printed <= set(slots)
        corners, dim = exact_covers(edges, slots)
        index = {M: i for i, M in enumerate(slots)}
        moves = [[index[frozenset(tuple(sorted((f[p], f[q]))) for p, q in M)] for M in slots]
                 for f in automorphisms(edges)]
        if name == "Y_4":
            assert dim == 0 and corners == {(1,) * 8} and len(moves) == 48
        else:
            # T, C_i, H(c, p), H'(c, p) stand for N, C_i, F_(c,p), F'_(c,p) of the proposition; the indices of the vertices as above
            T = index[frozenset([(2, 3), (4, 8), (5, 9), (6, 7)])]
            C = [index[frozenset([(0, 4 + i), (1, 7 + i)] + [tuple(sorted((10 + j % 6, 10 + (j + 1) % 6)))
                                                             for j in (i + 1, i + 4)])] for i in range(3)]
            H, K = ({(c, p): index[frozenset([(o, 2 + c)] + [(arm + j % 3, 10 + j) for j in range(p, 6, 2)])]
                     for c in (0, 1) for p in (0, 1)} for o, arm in ((0, 7), (1, 4)))
            used = [T, *C, *H.values(), *K.values()]
            assert len(set(used)) == 12
            zero = {frozenset([(2, 3)] + [(arm + j % 3, 10 + j) for j in range(p, 6, 2)])
                    for arm in (4, 7) for p in (0, 1)}
            assert {slots[i] for i in range(16) if i not in used} == zero

            def cover(s, t, ell=1):
                w = [0] * 16
                for i in (T, *C):
                    w[i] = ell
                for family, r in ((H, s), (K, t)):
                    for (c, p), i in family.items():
                        w[i] = r if c == p else ell - r
                return tuple(w)

            assert dim == 4 and corners == {cover(s, t) for s in (0, 1) for t in (0, 1)}
            assert cover(1, 1) == tuple(int(M in printed) for M in slots)
            half = Fraction(1, 2)
            assert [sum(q > 0 for q in cover(*at)) for at in ((0, 1), (half, 1), (0, half), (half, half))] == [
                8, 10, 10, 12]
            assert len(moves) == 24
        counts = []
        for ell in (1, 2, 3):
            lists = exact_lists(edges, slots, ell)
            sums = {tuple(map(sum, zip(*choice))) for choice in combinations_with_replacement(corners, ell)}
            assert len(lists) == len(set(lists)) and set(lists) == sums
            if name == "Y_2":
                assert sums == {cover(A, B, ell) for A in range(ell + 1) for B in range(ell + 1)}
                for move in moves:
                    got = {(A, B): (cover(A, B, ell)[move[H[0, 0]]], cover(A, B, ell)[move[K[0, 0]]])
                           for A in range(ell + 1) for B in range(ell + 1)}
                    assert any(all(got[at] == g(*at) for at in got) for g in (
                        lambda A, B: (A, B), lambda A, B: (B, A), lambda A, B: (ell - A, ell - B),
                        lambda A, B: (ell - B, ell - A)))
            orbits = {min(tuple(w[i] for i in move) for move in moves) for w in lists}
            counts.append((len(lists), len(orbits)))
            assert counts[-1] == (((ell + 1) ** 2, (ell + 2) ** 2 // 4) if name == "Y_2" else (1, 1))
        report[name] = len(slots), len(corners), counts
    assert report == {"Y_2": (16, 4, [(4, 2), (9, 4), (16, 6)]), "Y_4": (8, 1, [(1, 1)] * 3)}
    print("Proposition 35.18, (induced 4-matchings, vertices, (lists, up to automorphisms) for l = 1, 2, 3):", report)


# ---- Section 12.2 to 12.6: graphs of average degree at least k ----

def with_ends(arr):
    """Prices F(1), ..., F(h) as a list with F(0) := 0 (never used with a nonzero factor), F(h+1) = 0."""
    return [0, *arr, 0]


def corner(h, z, F, G, a, b):
    """The left and the right cost of Lemma 35.1(b) at integers a, b (F, G from with_ends)."""
    return b * G[b] - a * F[h + 1 - a], a * F[a] - b * G[z + 1 - b]


# Theorem 35.2. One entry (k, N, lo, hi, M, E, p, hubs), used for lo <= total deficit <= hi. The list p
# gives p(i, j) for 1 <= i <= k, i < j <= 2k + 1 - i in lexicographic order; hubs[h] is
# (c0, c1, c2, F(1..h), G(1..2k-h)).
SMALL = [
    (2, 6, 0, 12, 80, 0, [-70, -30, -42, -30],
     {3: (60, 0, 0, [20, 20, 20], [0])}),
    (3, 13, 0, 39, 590, 0, [-1170, -1170, -930, -1170, -297, -80, -150, -238, -150],
     {4: (120, 0, 0, [40, 40, 40, 0], [0, 0])}),
    (4, 26, 0, 104, 550, 0,
     [-1640, -1640, -1640, -1522, -1636, -1640, -276, 170, -32, -112, -542, -237, -32, -112, -185,
      -112],
     {5: (40, 15, 0, [18, 18, 18, 10, 5], [15, 15, 15]),
      6: (2, 0, 0, [1, 1, 0, 0, 0, 0], [0, 0])}),
    (5, 51, 0, 255, 16614, 0,
     [-66357, -66357, -66357, -66357, -63849, -65694, -61878, -49571, -8317, -24871, 3156, -843,
      -2786, -4761, -6243, -7395, -11043, -1529, -2786, -4761, -6243, -1529, -2786, -4761, -2786],
     {6: (494, 286, 0, [286, 286, 286, 133, 57, 0], [234, 217, 183, 80]),
      7: (108, 0, 0, [54, 54, 0, 0, 0, 0, 0], [0, 0, 0]),
      8: (0, 0, 161, [0] * 8, [0, 0]),
      9: (0, 0, 690, [0] * 9, [0])}),
    (6, 100, 0, 29, 158600, 0,
     [-792900, 158567, 79275, 31700, -100, -772671, -792003, -52878, -63450, -72100, -79308,
      158567, 79275, 30783, -350, -22671, -39663, -52878, -63450, -72100, 79275, 28339, -4233,
      -22671, -39663, -52878, -63450, 25300, -7833, -22671, -39663, -52878, -12350, -22671, -39663,
      -22671],
     {7: (1950, 900, 1200, [1750, 1750, 1750, 563, 450, 225, 0], [1100, 1100, 1100, 600, 300]),
      8: (153, 0, 611, [382, 382, 0, 0, 0, 0, 0, 0], [153, 0, 0, 0])}),
    (6, 100, 30, 30, 9545, 2634,
     [-35219, 7132, -35219, 1515, -35219, -34673, -2303, -34706, -3752, -4278, -4717, 7132, 3622,
      1423, -19, -1269, -2303, -3108, -3752, -4278, -7132, 1179, -443, -1269, -2303, -3108, -3752,
      935, -443, -1269, -2303, -3108, -236, -1269, -2303, -1269],
     {7: (54, 24, 32, [98, 98, 47, 15, 12, 6, 0], [36, 36, 29, 16, 8]),
      8: (16, 0, 61, [38, 38, 0, 0, 0, 0, 0, 0], [15, 0, 0, 0])}),
    (6, 100, 31, 600, 665000, 130000,
     [1090000, -2715000, 277500, -2715000, -2715000, -2655952, -2675112, -217222, -2428667,
      -2715000, -329167, 150000, 277500, 56270, -17500, -1029286, -161250, -217222, -262000,
      -298636, -548333, 52354, -548333, -89286, -161250, -217222, -262000, -277500, -20000, -89286,
      -161250, -217222, -26667, -89286, -161250, -89286],
     {7: (5420, 2500, 0, [6875, 6875, 3750, 1562, 1250, 625, 0], [2167, 2083, 1944, 1667, 833]),
      8: (3918, 979, 0, [2937, 2937, 0, 0, 0, 0, 0, 0], [489, 326, 0, 0])}),
]


def path_prices(k, hubs):
    """Check of (i) for one entry of SMALL, and the numbers q(h, j, d) of (16.5)."""
    q = {}
    for h, (c0, c1, c2, F, G) in hubs.items():
        z = 2 * k - h
        assert k < h <= 2 * k and len(F) == h and len(G) == z and min(c0, c1, c2) >= 0
        for arr in (F, G):
            assert all(u >= v for u, v in zip(arr, arr[1:])) and min(arr, default=0) >= 0
        F, G = with_ends(F), with_ends(G)
        for a in range(h + 1):
            for b in range(z + 1):
                d = a + b
                cap = c0 + c1 * (k - d) + c2 * max(0, k - d)
                left, right = corner(h, z, F, G, a, b)
                assert max(left, right) <= cap
                if a < h and b >= 1:
                    for j in range(2, z + 3 - b):
                        price = G[b] + (cap - left) // min(b, h - a)
                        q[h, j, d] = min(price, q.get((h, j, d), price))
        assert all((h, j, d) in q for j in range(2, z + 2) for d in range(1, 2 * k + 2 - j))
    return q


def small_degrees():
    """Theorem 35.2: the inequalities (i) and (ii) for every entry of SMALL."""
    reach = {}
    result = []
    for k, N, lo, hi, M, E, plist, hubs in SMALL:
        assert min(M, E) >= 0 and lo == reach.get(k, -1) + 1 and lo <= hi
        reach[k] = hi
        q = path_prices(k, hubs)
        p = {(i, i): 0 for i in range(1, k + 1)}
        keys = [(i, j) for i in range(1, k + 1) for j in range(i + 1, 2 * k + 2 - i)]
        assert len(keys) == len(plist) == k * k
        for (i, j), value in zip(keys, plist):
            p[i, j], p[j, i] = value, -value
        fee = {}
        for h, (c0, c1, c2, _, _) in hubs.items():
            fee[h] = -(-(c0 * (N - h - 1) + c1 * (h - k) + c2 * hi) // h)
        least = None
        stars = 0
        for j in range(2 * k + 1):
            deficit = max(0, k - j)
            for star in combinations_with_replacement(range(1, 2 * k + 2 - j), j):
                score = sum(p[j, d] for d in star)
                for h in set(star) & set(hubs):
                    paths = sum(q[h, j, d] for d in star) - q[h, j, h] if j > 1 else 0
                    _, c1, c2, _, _ = hubs[h]
                    score += star.count(h) * (c1 * (k - j) + c2 * deficit - fee[h] + paths)
                rest = N * (score - M * (j - k) - E * deficit) + E * lo
                stars += 1
                if star == (k,) * k:
                    assert rest >= 0
                else:
                    least = rest if least is None else min(least, rest)
        assert stars == 4 ** k and least > 0
        result.append((k, N, lo, hi, least))
    assert all(reach[k] == k * N for k, N, *_ in SMALL)
    assert [t[-1] for t in result] == [48, 130, 104, 2142, 9600, 2120, 11000]
    print("Theorem 35.2, (k, N, deficits, least value in (ii)):", result)


Q = Fraction
# Section 12.4: prices for a vertex of degree h = 8, 9 and the budget rate per unit of deficit
SEVEN = {
    8: ([Q(261, 100), Q(261, 100), Q(691, 525), Q(35, 64), Q(53, 175), Q(7, 36), Q(1, 7), Q(0)],
        [Q(239, 128), Q(239, 128), Q(129, 175), Q(19, 48), Q(9, 35), Q(1, 6)], Q(13, 10)),
    9: ([Q(32, 25), Q(32, 25), Q(32, 25), Q(7, 10), Q(12, 35), Q(1, 5), Q(1, 7), Q(0), Q(0)],
        [Q(19, 14), Q(19, 14), Q(3, 5), Q(5, 14), Q(1, 5)], Q(109, 100)),
}


def save_eight(t, i, j):
    """The number X_y of Section 12.4 for a vertex of deficit t >= 1 with i neighbours of degree 8 and
    j of degree 9."""
    return Q(4275, 100) - Q(258, 100) * (i - 1) - Q(77, 10) * j if t == 1 \
        else Q(5338, 100) - Q(13, 10) * t


def save_nine(t, i, j, f):
    """The number Y_y of Section 12.4; f is the number of neighbours of degree at most 7."""
    return Q(3, 2) * f - Q(476, 100) * i - Q(604, 100) * (j - 1) if t == 1 \
        else Q(2709, 100) - Q(109, 100) * t


def seven_local():
    """Lemma 35.5: the costs at the integer points and the prices at saturated neighbours."""
    for h, (F, G, rate) in SEVEN.items():
        z = 14 - h
        assert len(F) == h and len(G) == z
        assert all(u >= v >= 0 for arr in (F, G) for u, v in zip(arr, arr[1:]))
        F, G = with_ends(F), with_ends(G)
        for a in range(h + 1):
            for b in range(z + 1):
                d = a + b
                left, right = corner(h, z, F, G, a, b)
                gain_left = gain_right = Q(0)
                if h == 8 and d < 7:
                    gain_left = -Q(6, 100) * a if a >= 4 else 0
                    gain_right = -Q(155, 1000) * b if b >= 3 else 0
                if h == 8 and d > 7:
                    gain_right = Q(6, 100) * a if a <= 5 else 0
                    gain_left = (0 if b > 4 else Q(155, 1000) * b if b > 2 else
                                 Q(258, 100) * b if d == 8 else Q(77, 10) * b)
                budget = 1 + rate * max(0, 7 - d)
                assert left + gain_left <= budget and right + gain_right <= budget
        price = {d: 1 + rate * max(0, 7 - d) + (d - 1) * F[h + 2 - d] for d in range(1, h + 1)}
        low = min(price[d] - price[7] for d in range(1, 7))
        if h == 8:
            assert price[7] == Q(1557, 175) and 6 * price[7] >= Q(5338, 100)
            assert low == Q(-143, 35) >= -Q(410, 100)
            assert price[8] - price[7] == Q(7261, 700) >= Q(1036, 100)
            assert 5 * G[2] >= Q(933, 100) and G[1] == G[2]
            assert Q(5338, 100) - Q(13, 10) - Q(933, 100) == Q(4275, 100)
        else:
            assert price[7] == Q(52, 10) and 5 * price[7] + rate == Q(2709, 100)
            assert low == Q(-977, 700) >= -Q(150, 100)
            assert price[8] - price[7] == Q(476, 100) and price[9] - price[7] == Q(604, 100)


def seven_global():
    """Lemma 35.4 and Theorem 35.3: the three cases of the table and inequalities (16.11) and (16.13),
    for every total deficit."""
    assert 3 ** 192 < 2 ** 305                       # 192 log2(192/128) < 113
    assert Q(2 * 192) + Q(3 * 113, 2) < 5 * 111      # so the total deficit is at most 110
    assert Q(7 * 192 + 1, 16) < 85                   # at most 84 vertices of degree 8
    N = 192
    a8, a9 = 9 + 8 * Q(5338, 100) - N, 10 + 9 * Q(2709, 100) - N
    assert (a8, a9) == (Q(24404, 100), Q(6181, 100))
    rows = [(1, 47, 0, 0, Q(410, 100), Q(1), 48), (48, 63, 18, 18, Q(7656, 1000), Q(1), 84),
            (64, 110, 36, 53, Q(1051, 100), Q(3, 2), 84)]
    report = []
    for lo, hi, A, D, C, c, H in rows:
        assert H >= min(84, hi + 1)
        for i in range(8):
            for l in range(8 - i):
                assert Q(410, 100) * i * l - Q(1036, 100) * i * (i - 1) <= -A * i + D + C * l
        W = C + Q(155, 1000) * H
        R = 6 * (Q(4275, 100) + A - 5 * Q(258, 100)) - D
        gaps, tight, least = [], set(), None
        for total in range(lo, hi + 1):
            p = R + Q(N * D, total) + Q(1, 10)
            B8 = a8 - Q(13, 10) * total + 8 * A + D
            B9 = c * (a9 - Q(109, 100) * total) + D
            gaps.append(B8 - p)
            nine = (2 * p - B9) / 9
            for t in range(1, 8):
                Z = max([W] + [((u - 7) * p - D) / u for u in range(10, min(14, 8 + t) + 1)])
                for i in range(8 - t):
                    for j in range(8 - t - i):
                        f = 7 - t - i - j
                        slack = t * R + D - i * (save_eight(t, i, j) + A) \
                            - j * (c * save_nine(t, i, j, f) + nine) - f * Z
                        assert slack >= 0, (total, t, i, j)
                        if slack == 0:
                            tight.add((t, i, j))
                        else:
                            least = slack if least is None else min(slack, least)
        assert min(gaps) > 0 and tight == {(1, 6, 0)}
        report.append((lo, hi, str(min(gaps)), str(least)))
    assert report == [(1, 47, "187/50", "541/100"), (48, 63, "29/350", "7137/500"),
                      (64, 110, "16/25", "13411/1800")]
    print("average degree seven, (deficits, least B8 - p, least other slack):", report)


def order_192():
    """Lemma 35.6 (all matchings have 48 edges at order 192)."""
    left = [s for s in range(49, 97) if s >= 7 * (3 * s - 140)]
    assert left == [49] and 7 * (3 * 49 - 140) == 49
    assert 2 * 24 - 46 == 2 and 2 * 25 - 46 == 4
    print("order 192: only the size", left, "needs the pair of a matching with itself")


# ---- examples and tests, not part of a proof ----

def cover_ok(k, ell, edges):
    """edges: (left, right) -> set of coordinates below 2 k ell. True if this is an ell-fold cover by
    induced matchings: the sets at a vertex are disjoint and X_u meets X_w exactly in the set of u w."""
    X, deg = {}, {}
    for (u, w), A in edges.items():
        assert len(A) == ell and all(0 <= c < 2 * k * ell for c in A)
        for y in (("L", u), ("R", w)):
            if X.setdefault(y, set()) & A:
                return False
            X[y] |= A
            deg[y] = deg.get(y, 0) + 1
    if any(X["L", u] & X["R", w] != A for (u, w), A in edges.items()):
        return False
    return X, deg


def seven_vertices():
    """The example of order 7 for k = 2 after Theorem 35.2."""
    edges = {(0, 1), (0, 2), (0, 3), (1, 0), (1, 3), (2, 0), (2, 2)}
    parts = [{(0, 1)}, {(0, 2), (1, 0)}, {(0, 3), (2, 0)}, {(1, 3), (2, 2)}]
    colour = {e: {c} for c, M in enumerate(parts) for e in M}
    assert set(colour) == edges and cover_ok(2, 1, colour) and 2 * len(edges) == 2 * 7
    clash = lambda e, f: e[0] == f[0] or e[1] == f[1] or (e[0], f[1]) in edges or (f[0], e[1]) in edges
    dual = [(0, 1), (0, 2), (0, 3), (1, 3)]
    assert all(clash(e, f) for e in dual for f in dual if e != f)
    print("order 7 for k = 2: 7 edges, 4 induced matchings, 4 pairwise conflicting edges")


def random_cover(rng, k, ell, h, left, right, tries):
    """An irregular bipartite graph with an ell-fold cover by 2 k ell induced matchings in which the left
    vertex 0 has the neighbours 0, ..., h - 1. The left vertex 1 is joined to 0 and 1, if possible, and
    to further vertices; then edges at 0 and 1 and random edges are added as long as this is possible."""
    edges, XL, XR, NL, NR = {}, {}, {}, {}, {}

    def attach(u, w, pick):
        if (u, w) in edges or XL.get(u, set()) & XR.get(w, set()):
            return
        used = XL.get(u, set()) | XR.get(w, set())
        for v in NL.get(u, ()):
            used = used | XR[v]
        for v in NR.get(w, ()):
            used = used | XL[v]
        free = sorted(set(range(2 * k * ell)) - used)
        if len(free) >= ell:
            A = set(pick(free))
            edges[u, w] = A
            XL.setdefault(u, set()).update(A)
            XR.setdefault(w, set()).update(A)
            NL.setdefault(u, set()).add(w)
            NR.setdefault(w, set()).add(u)

    first = lambda free: free[:ell]
    for y in range(h):
        attach(0, y, first)
    for y in (0, 1, *range(h, min(right, 2 * h - 2))):
        attach(1, y, first)
    for u in range(2, 2 * k):
        attach(u, u % 2, first)
    for _ in range(tries):
        w = rng.randrange(h) if rng.random() < 0.6 else rng.randrange(right)
        attach(rng.randrange(1, left), w, lambda free: rng.sample(free, ell))
    return edges


def family_cover(k, cube):
    """Q_k or the graph of Proposition 17 as a cover with ell = 1 (vertices are renamed)."""
    edges = {}
    if cube:
        for x in range(2 ** k):
            if bin(x).count("1") % 2 == 0:
                for i in range(k):
                    edges[x, x ^ (1 << i)] = {2 * i + (x >> i & 1)}
        return edges
    j = k - 2
    par = lambda q: bin(q).count("1") % 2
    def put(v, w, c):
        if (par(v[0]) + v[1]) % 2:
            v, w = w, v
        edges[v, w] = {c}
    for q in range(2 ** j):
        for (s, t), label in HEX[par(q)].items():
            put((q, s), (q, t), 2 * j + "abcd".index(label))
        for r in range(6):
            if (par(q) + r) % 2 == 0:
                for i in range(j):
                    put((q, r), (q ^ (1 << i), r), 2 * i + (q >> i & 1))
    return edges


def test_cover(k, ell, edges, order, hubs, prices):
    """Tests of Lemma 35.1(a), (b), of (16.6) and, for k = 7, of (16.7) and Lemma 35.5 for one cover and
    the left vertices in hubs; order counts isolated vertices as well. prices gives the arrays F, G to
    use for (h, z)."""
    X, deg = cover_ok(k, ell, edges)
    n, m = order, len(edges)
    nbr = {}
    for u, w in edges:
        nbr.setdefault(("L", u), set()).add(("R", w))
        nbr.setdefault(("R", w), set()).add(("L", u))
    count = [0, 0, 0]
    if k == 7:
        high = sum(d > 7 for d in deg.values())
        squares = sum(d * (d - 7) for d in deg.values())
        assert 2 ** max(0, 42 * m + 18 * squares - 22 * high) <= n ** (21 * n)
    deficit = sum(max(0, k - d) for d in deg.values()) + k * (n - len(deg))
    M = sum(deg[u] <= k for w in deg if deg[w] < k for u in nbr[w])
    for u in hubs:
        o = ("L", u)
        h, z = deg[o], 2 * k - deg[o]
        a = {v: Q(len(X[v] & X[o]), ell) for v in X}
        b = {v: deg[v] - a[v] for v in X}
        bulk = [v for v in X if v != o and v not in nbr[o]]
        paths = [(y, w) for y in nbr[o] for w in nbr[y] if w != o]
        for y in nbr[o]:
            assert a[y] == 1
        for y, w in paths:
            r = len(nbr[w] & nbr[o])
            assert b[w] <= z + 2 - deg[y] and r <= b[w] and r <= h - a[w]
        up, down = lambda x: -(-x // 1), lambda x: x // 1

        def cost(v, F, G):
            if v[0] == "L":
                return b[v] * G[up(b[v])] - a[v] * F[h + 1 - down(a[v])]
            return a[v] * F[up(a[v])] - b[v] * G[z + 1 - down(b[v])]

        for F, G in prices(h, z):
            F, G = with_ends(F), with_ends(G)
            assert sum(cost(v, F, G) for v in bulk) >= sum(G[up(b[w])] for _, w in paths)
            count[0] += 1
        for K, *_, listed in SMALL:
            if K == k and h in listed:
                q = path_prices(k, listed)
                c0, c1, c2, _, _ = listed[h]
                caps = sum(c0 + c1 * (k - deg[v]) + c2 * max(0, k - deg[v]) for v in bulk)
                caps += (n - len(X)) * (c0 + (c1 + c2) * k)
                assert sum(q[h, deg[y], deg[w]] for y, w in paths) <= caps
                count[1] += 1
        if k == 7 and h in (8, 9):
            total = Q(0)
            for y in nbr[o]:
                t = 7 - deg[y]
                i, j = (sum(deg[w] == e for w in nbr[y]) for e in (8, 9))
                f = sum(deg[w] <= 7 for w in nbr[y])
                if h == 8 and t == 0:
                    low = sum(deg[w] < 7 for w in nbr[y])
                    total += Q(5338, 100) + Q(1036, 100) * (i - 1) - Q(410, 100) * low
                elif h == 8:
                    total += Q(5338, 100) - save_eight(t, i, j)
                else:
                    total += Q(2709, 100) - save_nine(t, i, j, f)
            extra = Q(13, 10) * deficit + Q(155, 1000) * M if h == 8 else Q(109, 100) * deficit
            assert total <= n - 1 - h + extra
            count[2] += 1
    return count


def test_palettes():
    """Tests of the inequalities of Sections 12.2 to 12.4 on cubes, on the graphs of Proposition 17
    and on random irregular covers. Not part of a proof."""
    rng = Random(7)

    def prices(h, z):
        if (h, z) in ((8, 6), (9, 5)):
            yield SEVEN[h][:2]
        for _ in range(2):
            yield tuple(sorted((rng.randrange(20) for _ in range(s)), reverse=True) for s in (h, z))

    done = [0, 0, 0]
    seen = set()
    for k in range(2, 8):
        for cube in (True, False):
            edges = family_cover(k, cube)
            order = 2 ** k if cube else 3 * 2 ** (k - 1)
            some = rng.sample(sorted({u for u, _ in edges}), 2)
            done = [x + y for x, y in zip(done, test_cover(k, 1, edges, order, some, prices))]
        for h in range(k + 1, 2 * k):
            for ell in (1, 2, 3):
                left, right = 3 * k, h + k + 2
                edges = random_cover(rng, k, ell, h, left, right, 150 * k)
                got = test_cover(k, ell, edges, left + right, [0], prices)
                done = [x + y for x, y in zip(done, got)]
                seen |= {(k, h)}
    print("tests of Sections 12.2 to 12.4: palette inequality", done[0], "times, path prices", done[1],
          "times, sums at a vertex of degree 8 or 9", done[2], "times")


def degree_six():
    """Theorem 35.19: the integers printed in the proofs of Lemmas 35.22, 35.23, 35.26 and 35.27 and of
    Theorem 35.19. The bounds of Lemmas 23 and 29.3 used in Lemma 35.25 are checked elsewhere."""
    # Lemma 35.22 (a)
    F, U = with_ends([3, 3, 2, 0, 0, 0, 0]), [6, 6, 6, 6, 0, -10, -18, -21]
    for i in range(8):
        # a = i, and any a with i < a < i + 1, where the sum is a times a constant
        assert i * (F[i] - F[8 - i]) <= U[i]
        if i < 7:
            slope = F[i + 1] - F[8 - i]
            assert max(i * slope, (i + 1) * slope) <= U[i]
    seven = {(b, d): (6 - U[d - b]) // min(b, 7 - d + b) for b in (1, 2, 3) for d in range(4, 7 + b)}
    assert [[seven[b, d] for d in range(4, 7 + b)] for b in (1, 2, 3)] == [
        [0, 6, 16, 24], [0, 0, 3, 8, 24], [0, 0, 0, 2, 8, 24]]
    q = {(7, j, d): min(seven[b, d] for b in range(1, 8 - j) if (b, d) in seven)
         for j in (4, 5, 6) for d in range(4, 14 - j)}
    assert [[q[7, j, d] for d in range(4, 14 - j)] for j in (4, 5, 6)] == [
        [0, 0, 0, 2, 8, 24], [0, 0, 3, 8, 24], [0, 6, 16, 24]]

    # Lemma 35.22 (b)
    F, G = with_ends([26, 26, 24, 8, 2, 0, 0, 0]), with_ends([18, 10, 4, 0])
    left = {4: [-8, 18, 20, 12, 0], 5: [-40, 10, 20, 12, 0], 6: [-144, -22, 12, 12, 0],
            7: [-182, -126, -20, 4, 0], 8: [-208, -164, -124, -28, -8], 9: [-190, -162, -132, -40]}
    right = {4: [32, 72, 44, -4, -72], 5: [10, 32, 64, 22, -46], 6: [0, 10, 24, 42, -20],
             7: [0, 0, 2, 2, 0], 8: [0, 0, -8, -20, -40], 9: [0, -8, -30, -62]}
    eight = {}
    for d in range(4, 10):
        bs = range(max(0, d - 8), 5)
        assert [corner(8, 4, F, G, d - b, b) for b in bs] == list(zip(left[d], right[d]))
        cap, top = 56 + 28 * (6 - d), max(right[d])
        assert (cap, top) == {4: (112, 72), 5: (84, 64), 6: (56, 42), 7: (28, 2), 8: (0, 0), 9: (-28, 0)}[d]
        assert max(left[d]) <= cap - top
        for b in (1, 2):
            if d - b < 8:
                slack = cap - top - corner(8, 4, F, G, d - b, b)[0]
                eight[b, d] = G[b] - G[5 - b] + slack // min(b, 8 - d + b)
    assert [eight[1, d] for d in range(4, 9)] == [40, 28, 54, 170, 182]
    assert [eight[2, d] for d in range(4, 10)] == [16, 6, 7, 29, 68, 140]
    q |= {(8, j, d): min(eight[b, d] for b in range(1, 7 - j) if (b, d) in eight)
          for j in (4, 5) for d in range(4, 14 - j)}
    assert [q[8, 4, d] for d in range(4, 10)] == [16, 6, 7, 29, 68, 140]
    assert [q[8, 5, d] for d in range(4, 9)] == [40, 28, 54, 170, 182]

    # Lemma 35.23, Step 1: the sums at a hub; Step 2: S_y for all multisets of neighbour degrees
    assert all(30 * (max(0, 48 * i - 106) + 38 * (7 - i)) >= 5700 for i in range(8))
    assert 56 * 54 + 56 - 8 * 1810 == -11400 and 9 * 1900 == 3 * 5700
    zero, least, count = [], {}, 0
    for j in (4, 5, 6):
        for star in combinations_with_replacement(range(4, 14 - j), j):
            S = 5700 * (6 - j)
            S += 495 * sum(6 - d for d in star if d < 6) if j == 6 else -495 * (6 - j) * star.count(6)
            for h in star:
                paths = sum(q[h, j, d] for d in star) - q[h, j, h] if h in (7, 8) else 0
                if h == 7:
                    S -= 30 * (max(0, 80 - paths) if j == 6 else max(0, 32 - paths) + 38)
                elif h == 8:
                    S += paths + 28 * (6 - j) - 1810
                elif h == 9:
                    S -= 1900
            count += 1
            if S == 0:
                zero.append(star)
            else:
                least[j] = min(S, least.get(j, S))
    assert set(zero) == {(7,) * 5} | {(6,) * (6 - g) + (7,) * g for g in range(7)} and len(zero) == 8
    assert min(least.values()) > 0

    # Lemma 35.23, Step 4: normal arms, hubs adjacent to normal arms, hubs adjacent to low arms
    fits = [(i, extra, N) for i in range(8) for extra in range(5 * i + 1) for N in range(2 * (7 - i), 29)
            if 80 * i + 8 * extra + 16 * N <= 330]
    assert max(i for i, _, _ in fits) == 2
    assert [t for t in fits if t[0] == 2] == [(2, 0, 10), (2, 1, 10)]

    # Lemma 35.25 (b), Lemma 35.26 and the orders 55 to 58
    assert all((2 * c) ** (2 * c) < 2 ** (8 * c) for c in range(1, 8)) and 17 ** 17 < 2 ** 72
    assert (12 * 14 - 132) // 8 == 4
    cells = [(n, p, r, r + n - p) for n in range(12, 15) for p in range(12, n + 1)
             for r in range(p) if (r == 0 or r <= 2 * p - 27) and r + n - p >= 0]
    assert cells == [(12, 12, 0, 0), (13, 12, 0, 1), (13, 13, 0, 0), (14, 12, 0, 2), (14, 13, 0, 1),
                     (14, 14, 0, 0), (14, 14, 1, 1)]
    words = {0}
    for i in range(6):
        words |= {w ^ 63 ^ 1 << i for w in words}
    assert len(words) == 64
    common = {}
    for v in (55, 56, 57):
        assert 3 * v // 11 == 15
        for s in range(16):
            delta = 30 + 2 * s - v
            if delta > 0 and 13 + delta > s:
                common[v, s] = (delta, 27 + 3 * delta - 2 * s)
    assert common == {(55, 13): (1, 4), (55, 14): (3, 8), (55, 15): (5, 12), (56, 14): (2, 5),
                      (56, 15): (4, 9), (57, 15): (3, 6)}
    assert 3 * 54 // 11 == 14 and 3 * 58 // 11 == 15 and 3 * 58 - 12 * 14 == 6

    # Lemma 35.27: the classes of the labels and the two equations
    part = {}
    for S in range(1, 64):
        orbit = {S}
        while True:
            more = orbit | {63 ^ T | 1 << i for T in orbit for i in range(6) if T >> i & 1}
            if more == orbit:
                break
            orbit = more
        sizes = sorted({bin(T).count("1") for T in orbit})
        part[tuple(sizes)] = (len(orbit), sum(bin(T).count("1") for T in orbit))
    assert part == {(1, 6): (7, 12), (2, 5): (21, 60), (3, 4): (35, 120)}
    assert [(a, b, c) for a in range(16) for b in range(4) for c in range(2)
            if a + 5 * b + 10 * c == 15 and 7 * a + 21 * b + 35 * c <= 58] == [(0, 1, 1)]
    print("Theorem 35.19:", count, "neighbourhoods in Lemma 35.23, least positive values", least,
          "; (v/4, p, r, r'):", cells)
    return q


def opposite_bound(a, b):
    """Largest e allowed by the convexity count in Lemma 35.30(a), for a and b private edges."""
    best = 0
    for e in range(1, min(a * b, 5 * a, 5 * b) + 1):
        if pairs(a, e) <= b * (b - 1) and pairs(b, e) <= a * (a - 1):
            best = e
    return best


def opposite_exact(a, b):
    """Largest number of edges of a bipartite graph with shores of a and b vertices, all degrees at most 5, in
    which two vertices of a shore have at most two common neighbours: a search over the lists of a neighbourhoods."""
    if a == 0 or b == 0:
        return 0
    words = sorted((w for w in range(1 << b) if bin(w).count("1") <= 5), key=lambda w: -bin(w).count("1"))
    weight = [bin(w).count("1") for w in words]
    couples = [1 << i | 1 << j for i, j in combinations(range(b), 2)]
    best = 0

    def extend(first, rows, total):
        nonlocal best
        if len(rows) == a:
            best = max(best, total)
            return
        for t in range(first, len(words)):
            if total + weight[t] * (a - len(rows)) <= best:
                return
            w = words[t]
            if any(bin(w & x).count("1") > 2 for x in rows):
                continue
            if any(w & c == c and sum(x & c == c for x in rows) > 1 for c in couples):
                continue
            if any(w >> i & 1 and sum(x >> i & 1 for x in rows) > 4 for i in range(b)):
                continue
            extend(t, rows + [w], total + weight[t])

    extend(0, [], 0)
    return best


def local_distance():
    """Lemma 35.28. Step 4: every system of blank neighbours and exceptional rows is placed. Step 5: the 5-cube."""
    systems = 0
    couples = list(combinations(range(4), 2))
    for q in (3, 4):
        for triples in combinations(("134", "234", "013", "023"), q):
            most = 3 - sum("0" in t for t in triples)
            assert most <= 5 - q
            for one in product(range(4), repeat=q):
                for two in combinations(couples, 9 - q):
                    rows = [{w} for w in one] + [set(c) for c in two]
                    degree = [1 + sum(w in near for near in rows) for w in range(4)]
                    if max(degree) > 5:
                        continue
                    assert sorted(degree) in {3: [[4, 5, 5, 5]], 4: [[3, 5, 5, 5], [4, 4, 5, 5]]}[q]
                    for size in range(most + 1):
                        for odd in combinations(range(q, 9), size):
                            systems += 1
                            placed, blank, j = set(range(9)) - set(odd), set(), False
                            while True:
                                full = [w for w in blank if degree[w] == 5
                                        and sum(w in rows[y] for y in placed) == 4]
                                more = {w for w in range(4) if sum(w in rows[y] for y in placed) + j >= 3}
                                rest = {y for y in odd if rows[y] & blank}
                                if more <= blank and rest <= placed and j >= (len(full) >= 2):
                                    break
                                blank |= more
                                placed |= rest
                                j = j or len(full) >= 2
                            assert j and len(blank) == 4 and len(placed) == 9
    assert systems == 5064
    parity = [bin(x).count("1") % 2 for x in range(32)]
    even, odd = ([x for x in range(32) if parity[x] == p] for p in (0, 1))
    deleted = 0
    for gone in combinations(even, 3):
        low = [o for o in odd if sum(bin(o ^ x).count("1") == 1 for x in gone) >= 2]
        for o in odd:
            deleted += 1
            assert set(low) - {o}
    assert deleted == 16 * 560
    return systems, deleted


def order_sixty(W):
    """The arithmetic of Lemmas 35.28 to 35.31 and 35.33 (Theorem 35.19)."""
    systems, deleted = local_distance()

    # Lemma 35.29: at most two triangles in a 3-regular graph on six vertices
    counts = set()
    for lines in combinations(list(combinations(range(6), 2)), 9):
        if all(sum(v in e for e in lines) == 3 for v in range(6)):
            chosen = set(lines)
            counts.add(sum(all(e in chosen for e in combinations(t, 2)) for t in combinations(range(6), 3)))
    assert counts == {0, 2} and 9 > 2 + 2 * 2 + 1 and 3 * 2 < 9 - 2
    assert 27 + 3 * 2 - 30 == 3 and 174 - 12 * 14 == 6 and 15 // 3 == 5 and 15 * 4 > 13 * 4

    # Lemma 35.30 (a)
    equal, following = [0, 1, 4, 7, 12, 16], [0, 2, 5, 9, 13, 18, 24, 30]
    assert [opposite_bound(n, n) for n in range(6)] == equal == [opposite_exact(n, n) for n in range(6)]
    assert [opposite_bound(n + 1, n) for n in range(8)] == following
    # the bound 30 for 8 and 7 private edges is not attained by a bipartite graph; the exact maximum is 29
    assert [opposite_exact(n + 1, n) for n in range(8)] == following[:7] + [29]
    cells = [(3, 3), (4, 4), (5, 5), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7)]
    top = [equal[a] if a == b else following[b] for a, b in cells]
    assert [t + 1 for t in top] == [8, 13, 17, 6, 10, 14, 19, 25, 31]
    assert [pairs(a, t + 1) for (a, _), t in zip(cells, top)] == [7, 15, 21, 3, 8, 13, 21, 33, 45]
    assert [b * (b - 1) for _, b in cells] == [6, 12, 20, 2, 6, 12, 20, 30, 42]
    # (b), (c)
    assert (12 * 15 - 132) // 8 == 6 < 3 + 3 * 2

    def types(v):
        """All (a, r, z) for two matchings with 15 edges allowed by Lemma 35.25 and (16.32)."""
        delta, L = 60 - v, 3 * v - 165
        for r in range(16):
            for a in range(16 - r):
                p = 15 + r - a
                c = p - delta
                if c < 0 or p < 2 * r:
                    continue
                if p > 0 and not (p == c == 8 and r == 0) and c < (13 if delta > 0 else 12):
                    continue
                if r > 0 and 2 * p - r < 27 + 3 * delta:
                    continue
                for z in range(L - a + 1):
                    if 4 * (11 * a - L + z) <= a * (26 + L - 2 * r + a - z):
                        yield a, r, z

    # Lemma 35.31
    assert W[6, 7] == 22 < 24 and 11 ** 11 < 2 ** 40
    assert [(32 + 2 * s - 59, 27 + 3 * (32 + 2 * s - 59) - 2 * s) for s in (15, 16)] == [(3, 6), (5, 10)]
    assert 16 < 5 * (177 - 14 * 12) and -(-118 // 9) == 14
    found = set(types(59))
    assert {t for t in found if t[0] >= 3} == {(3, 6, 0)} and 2 * 16 + 10 == 6 * 7
    assert all(2 * equal[a] <= 2 * a + r for a, r, _ in found if a <= 2)
    mixed = set()
    for r in range(15):
        for a in range(13):
            p = 14 + r - a
            if p >= 2 * r and (2 * p - r >= 24 if r else 6 * p <= p * (p + 1) and p not in (5, 6)):
                mixed.add(a)
    assert max(mixed) == 7
    assert [7 * (2 * following[n] - n - 1) for n in range(8)] == [-7, 14, 49, 98, 147, 210, 287, 364]
    assert all(7 * (2 * following[n] - n - 1) <= 52 * n for n in range(8))
    # the sum is increasing in y <= 42
    sums = Q(825, 2) + Q(17, 7) * 42
    assert Q(52, 7) - 5 == Q(17, 7) and 135 + Q(135, 2) + 210 == Q(825, 2) and sums == Q(1029, 2) < 9 * 59

    # Lemma 35.33
    deficits = (0, 1, 2, 3, 7, 15)
    assert deficits == tuple(sorted({15 - p for p in range(16) if p in (0, 8) or p >= 12}))
    assert [(j, k) for j in deficits for k in deficits if j + k == 8] == [(1, 7), (7, 1)]
    assert [n for n in range(8) if 3 * n + 7 - n == 15] == [4]
    for d, size in ((4, 16), (3, 4)):
        reached = {0}
        for _ in range(d):
            reached |= {x ^ (1 << d) - 1 ^ 1 << b for x in reached for b in range(d)}
        assert len(reached) == size
    assert 28 % 16 and 60 % 8 and all(3 * equal[n] <= 7 * n for n in range(4))
    assert 2 * 75 + 10 * 35 == 500 < 540 and 300 - 48 // 2 + 8 * (4 * 7 + 3) == 524 < 540 < 548
    print("Lemma 35.28:", systems, "systems of blank neighbours,", deleted, "deletions from the 5-cube")
    print("Lemma 35.30(a):", equal, following, "; Lemma 35.31: sum", sums, "< 531")


def survivors(v, s, t):
    """All (a', r) for induced matchings with s and t edges at order v that satisfy (16.30), Lemma 35.25(b), (c),
    (16.42), (16.35) and (16.36)."""
    delta, L, found = 2 * s + 2 * t - v, 3 * v - 11 * s, set()
    for r in range(min(s, t) + 1):
        for a in range(min(t, L) + 1):
            p = t + r - a
            c = p - delta
            if p < 2 * r or s - p + r < 0 or c < 0:
                continue
            if p > 0 and delta >= 0 and not (p == c == 8 and r == 0) and c < (13 if delta > 0 else 12):
                continue
            if c == 13 and p >= 16:
                continue
            if r > 0 and (2 * p - r < 27 + 3 * delta or 100 * r > c * (4 * r + 6)):
                continue
            if 4 * (11 * a - L) <= a * (4 * s - 2 * p + 6 * (s - t) - 4 + L - a):
                found.add((a, r))
    return found


def least_order(W):
    """The arithmetic of Lemmas 35.32 to 35.45 except Lemma 35.33 (Theorem 35.19)."""
    equal, following = [0, 1, 4, 7, 12, 16], [0, 2, 5, 9, 13, 18, 24, 30]

    # Lemma 35.34
    found = survivors(60, 15, 15)
    assert {t for t in found if t[0] > 3} == {(7, 0), (15, 0)}
    assert [(100 * r, (15 + r - a) * (4 * r + 6)) for a, r in ((4, 5), (4, 6), (4, 7), (4, 8), (5, 7))] == [
        (500, 416), (600, 510), (700, 612), (800, 722), (700, 578)]
    assert all(3 * equal[a] <= 7 * a for a in range(4))

    # Lemma 35.35, without the use of (16.35) and (16.36)
    def plain(t):
        delta = 2 * t - 28
        for r in range(t + 1):
            for a in range(5):
                p = t + r - a
                if p >= 2 * r and p - delta >= (13 if delta else 12) and (r == 0 or 2 * p - r >= 27 + 3 * delta):
                    yield a, r
    assert all(r >= 7 + 2 * a for a, r in plain(16)) and all(r >= 2 * a - 4 for a, r in plain(14))
    assert {t for t in plain(15) if t[1] < 3 + 2 * t[0]} == {(0, 0)}
    assert 28 - Q(48, 7) > 0 and (Q(180) + Q(32, 7) - 132) / 8 < 7 and -(-120 // 9) == 14
    assert 60 - 4 * 13 == 8 and 8 * 5 > 15 * 2

    # Lemma 35.39
    assert 60 // 7 == 8 and [x for x in range(16) if max(x, 15 - x) <= 8] == [7, 8]
    assert 2 * 75 + 10 * 35 == 500 < 540 and 8 * 35 + 2 * 8 * (8 + 4) + 60 == 532 < 540

    # Lemma 35.40
    profile = profiles(W, 16, 13, 64, 4)
    assert profile == [(7, 7, 7, 7, 21, 29)] and 16 * 13 - 13 * 7 - 16 * 7 == 5
    assert W[7, 6] == 22 and W[9, 7] == 29
    print("16 x 13 with rows of degree 4:", profile)

    # Lemma 35.41
    assert min(r for _, r in survivors(61, 16, 16)) == 9 and 9 * (183 - 180) > 16
    assert min(r for _, r in survivors(63, 17, 16)) >= 4 and min(r for _, r in survivors(63, 17, 17)) >= 8
    assert 4 * (189 - 180) > 17 and -(-124 // 9) == 14
    assert [4 * r * r - 42 * r + 78 for r in (4, 8)] == [-26, -2]
    assert [4 * r * r - 46 * r + 72 for r in (4, 9)] == [-48, -18]
    assert max(a for a, _ in survivors(63, 16, 16)) == 2 and max(a for a, _ in survivors(62, 16, 16)) == 1
    assert {t for t in survivors(62, 16, 15) if t[0] > 3} == {(7, 0)}
    assert min(a * (23 - a) for a in range(3, 7)) == 60 > 52 and min(a * (26 - a) for a in range(2, 7)) == 48 > 40
    assert [a * (18 - a) for a in (4, 5)] == [56, 65]

    # Lemma 35.42 (b), (d): all graphs of links on six arms with at most seven pairs that are not linked
    lines, graphs = list(combinations(range(6), 2)), 0
    for mask in range(1 << 15):
        if bin(mask).count("1") < 8:
            continue
        graphs += 1
        near = [set() for _ in range(6)]
        for i, (x, y) in enumerate(lines):
            if mask >> i & 1:
                near[x].add(y)
                near[y].add(x)
        distant = [{x, y} for x, y in lines if y not in near[x] and not near[x] & near[y]]
        low = {x for x in range(6) if len(near[x]) <= 2}
        assert not distant or set.intersection(*distant)
        assert len(low) <= 4 and all(len(low - d) <= 1 for d in distant)
    assert graphs == 2 ** 14

    # Lemmas 35.43 and 35.45: all bounds are linear in w, so constant term and coefficient are compared
    assert (4 * 63 - 3 * 45, -3 * 5) == (117, -15) and (15 * 3, 35 - 30) == (45, 5)
    assert (2 * (13 * 9 - 45), 2 * (13 + 30 - 14)) == (144, 58) and 144 > 117
    assert (4 * (256 * 6 + 225 * 6), 4 * (256 - 450 + 196)) == (11544, 8)
    assert (62 * 132 + 8 * 930 + 240 - 11544, 40 - 8) == (8 * 540, 8 * 4)
    assert (25 * 6 + 60 * 6 + 1, 25 + 35 - 120 + 56) == (511, -4) and 511 < 540
    assert all(following[a] <= 3 * a for a in range(4)) and 10 <= 3 * 7
    assert 32 * 5 != 30 * 5 and 8 - 2 == 6 and 7 - (8 - 6) == 5

    # the remarks on partitions
    assert 16 + 15 + 8 * 15 + 2 * 16 == 183 < 186
    N = {0: 0, 1: 6, 2: 0, 3: 20, 4: 15, 5: 0, 6: 1}
    assert sum(N.values()) == 42 and comb(12, 6) == 924
    assert 6 * N[6] == N[1] and 4 * N[4] - 2 * N[2] + 5 * N[5] - N[1] + 6 * N[6] == 3 * N[3]
    assert 5 * N[1] - N[5] + 6 * N[0] == 2 * N[4]
    print("Lemma 35.41: at order 62, 16 and 15 edges, (a', r):", sorted(survivors(62, 16, 15)))
    print("Lemma 35.42:", graphs, "graphs on six arms; Lemmas 35.39, 35.43, 35.45: 532 < 540, 117 < 144, 511 < 540")


# Proposition 35.46: words, a cycle of length five, and the eight matchings
QUARTIC = {
    20: ("0123 0135 0136 0147 0245 0246 0247 0356 0367 0457 1235 1237 1246 1456 1457 1467 2357 2367 2456 3567", (0, 9, 10, 3, 18),
         "0-9 1-5 2-6 3-7 4-8",
         "0-15 1-12 2-14 3-10 11-13",
         "0-18 4-17 5-11 6-10 12-16",
         "0-19 1-17 2-16 7-11 8-10",
         "3-18 4-15 5-14 6-13 9-12",
         "1-18 4-19 7-14 9-10 13-16",
         "2-18 5-19 7-15 8-12 13-17",
         "3-17 6-19 8-14 9-11 15-16"),
    21: ("0123 0126 0145 0146 0147 0257 0356 0357 0367 0467 1237 1267 1356 1457 1567 2345 2346 2347 2456 2567 3467", (0, 9, 10, 3, 19),
         "0-9 1-7 2-8 3-5 4-6",
         "0-14 1-13 2-11 3-10 4-12",
         "0-19 1-17 5-16 10-18 11-15",
         "0-20 6-10 7-16 8-15 12-17",
         "2-20 3-17 4-18 9-15 13-16",
         "2-19 5-12 6-13 7-18 14-15",
         "1-20 3-19 6-11 8-18 9-12 14-16",
         "4-19 5-20 7-11 8-13 9-10 14-17"),
    22: ("0123 0123 0145 0156 0157 0346 0347 0367 0467 0567 1246 1247 1267 1456 1457 2345 2356 2357 2467 2567 3456 3457", (0, 9, 11, 3, 21),
         "0-9 1-8 2-7 3-6 4-5",
         "0-14 1-13 2-12 3-11 4-10",
         "0-19 1-18 10-17 11-16 12-15",
         "0-21 1-20 5-17 6-16 7-15",
         "2-18 5-14 6-13 8-15 10-21 11-20",
         "2-19 3-21 4-20 9-15 13-17 14-16",
         "3-18 5-19 7-13 8-16 9-10 12-20",
         "4-18 6-19 7-14 8-17 9-11 12-21"),
    23: ("0123 0135 0157 0237 0245 0246 0267 0367 0456 0457 1247 1256 1346 1347 1356 1457 1467 2345 2356 2357 2367 2456 3467", (0, 9, 11, 3, 15),
         "0-9 1-6 2-5 3-8 4-7",
         "0-15 1-16 2-12 10-14 11-13",
         "0-21 3-11 4-20 5-19 6-17 10-18",
         "0-22 1-20 3-14 7-17 12-19 13-18",
         "4-22 5-15 8-10 9-12 13-21 16-17",
         "1-21 2-17 4-14 8-19 9-11 15-18",
         "5-14 6-12 7-21 8-20 11-22 16-18",
         "2-22 3-15 6-13 7-10 9-20 16-19"),
}


def quartic_graphs():
    """Proposition 35.46: 4-regular graphs that are not bipartite, partitioned into eight induced matchings."""
    sizes = {}
    for v, (words, cycle, *rows) in QUARTIC.items():
        X = [set(map(int, w)) for w in words.split()]
        M = [[tuple(map(int, e.split("-"))) for e in row.split()] for row in rows]
        near = [set() for _ in range(v)]
        for matching in M:
            for x, y in matching:
                assert x != y and y not in near[x]
                near[x].add(y)
                near[y].add(x)
        assert len(X) == v and len(M) == 8 and all(len(ys) == 4 for ys in near)
        for c, matching in enumerate(M):
            covered = [y for e in matching for y in e]
            assert sorted(covered) == [y for y in range(v) if c in X[y]]
            assert all(X[x] & X[y] == {c} for x, y in matching)
            # induced: the only edges between covered vertices are those of the matching
            assert sum(len(near[y] & set(covered)) for y in covered) == 2 * len(matching)
        assert len(set(cycle)) == 5 and all(cycle[i - 1] in near[cycle[i]] for i in range(5))
        reached, stack = {0}, [0]
        while stack:
            fresh = near[stack.pop()] - reached
            reached |= fresh
            stack += fresh
        assert len(reached) == v
        assert not any(near[x] & near[y] for x in range(v) for y in near[x])
        sizes[v] = [len(matching) for matching in M]
    print("Proposition 35.46, sizes of the matchings:", sizes)


def test_degree_six(q):
    """Tests of Lemmas 35.21, 35.22(a), 35.24, 35.25(a), (c) and 35.30 and inequality (16.22) on examples. Not part of a proof."""
    rng = Random(11)

    def closed(edges, slots, ell):
        X, nbr = {}, {}
        for (u, w), A in edges.items():
            for y, z in ((u, w), (w, u)):
                assert not X.setdefault(y, set()) & A
                X[y] |= A
                nbr.setdefault(y, {})[z] = A
        assert all(X[u] & X[w] == A and len(A) == ell for (u, w), A in edges.items())
        return X, nbr

    def budget(X, nbr, o, ell, slots, table):
        h = len(nbr[o])
        z = slots - h
        a = {y: Q(len(X[y] & X[o]), ell) for y in X}
        b = {y: len(nbr[y]) - a[y] for y in X}
        far = [w for w in X if w != o and w not in nbr[o]]
        up, down = lambda x: -(-x // 1), lambda x: x // 1
        for _ in range(3):
            F, G = (with_ends(sorted((rng.randrange(20) for _ in range(s)), reverse=True)) for s in (h, z))
            cost = sum(a[w] * (F[up(a[w])] - F[h + 1 - down(a[w])]) + b[w] * (G[up(b[w])] - G[z + 1 - down(b[w])])
                       for w in far)
            assert cost >= sum(G[up(b[w])] - G[z + 1 - down(b[w])] for y in nbr[o] for w in nbr[y]
                               if w != o and w not in nbr[o])
        for w in far:
            r = sum(y in nbr[w] for y in nbr[o])
            assert r <= h - a[w]
            assert all(r <= b[w] <= z + 2 - len(nbr[y]) for y in nbr[o] if y in nbr[w])
        if table:
            assert sum(q[h, len(nbr[y]), len(nbr[w])] for y in nbr[o] for w in nbr[y] if w != o) <= 6 * (len(X) - 8)

    # Q_6 (cut = False) and Q_6^- (cut = True), as covers with l = 1
    def folded(cut):
        edges = {}
        for x in range(64):
            for i in range(6):
                y, p = x ^ 1 << i, bin(x & ~(1 << i)).count("1") % 2
                if x < y and not (cut and i < 2 and p == 0):
                    edges[x, y] = {2 * i + p}
            if cut and x < 63 - x:
                edges[x, 63 - x] = {2 * (bin(x).count("1") % 2)}
        return edges

    hubs = 0
    X, nbr = closed(folded(True), 12, 1)
    assert sorted({len(near) for near in nbr.values()}) == [5, 6, 7]
    for o in X:
        if len(nbr[o]) == 7:
            budget(X, nbr, o, 1, 12, True)
            hubs += 1
    for h in (7, 8):
        for ell in (1, 2, 3):
            edges = random_cover(rng, 6, ell, h, 18, h + 8, 900)
            X, nbr = closed({(("L", u), ("R", w)): A for (u, w), A in edges.items()}, 12, ell)
            budget(X, nbr, ("L", 0), ell, 12, False)
            hubs += 1

    # Lemma 35.24 on Q_6 and on the Kneser graph of order 462, with one empty matching
    X, nbr = closed(folded(False), 12, 1)
    sets = [sum(1 << i for i in c) for c in combinations(range(11), 5)]
    lines = {(x, y): {0} for x in sets[:1] for y in sets if not x & y}
    lines |= {(x, y): {0} for y in {t for _, t in lines} for x in sets if not x & y}
    near = {}
    for x, y in lines:
        near.setdefault(x, set()).add(y)
        near.setdefault(y, set()).add(x)
    for adj, o, s in ((nbr, 0, 16), (near, sets[0], 462 * 3 // 11)):
        assert len(adj[o]) == 6
        kappa = sum(len(set(adj[y]) & set(adj[z])) < 2 for y, z in combinations(adj[o], 2))
        assert 12 * s >= 132 + 8 * kappa

    # Lemma 35.25 (a), (c) on random maximal induced matchings of Q_6
    pairs_seen = 0
    full = list(folded(False))
    def random_matching():
        rng.shuffle(full)
        M, blocked = [], set()
        for x, y in full:
            if x not in blocked and y not in blocked:
                M.append((x, y))
                blocked |= {x, y, *nbr[x], *nbr[y]}
        return set(M)
    for _ in range(300):
        M, N = random_matching(), random_matching()
        VM, VN = ({y for e in S for y in e} for S in (M, N))
        P, r, delta = VM & VN, len(M & N), 2 * len(M) + 2 * len(N) - 64
        C = set(X) - VM - VN
        assert len(C) == len(P) - delta and len(P) <= len(N) + r
        assert sum(y in C for x in P for y in nbr[x]) == 4 * len(P) + 2 * r
        if r:
            pairs_seen += 1
            assert 2 * len(P) - r >= 27 + 3 * delta
    print("tests of Lemmas 35.21, 35.22(a), 35.24 and 35.25(a), (c) and inequality (16.22):", hubs, "hubs,", pairs_seen, "pairs of matchings with a common edge")

    # Lemma 35.30 (a) and (16.32) on random induced matchings of Q_6 of equal size; (16.31) and the sum of theta
    def compare(M, N):
        VM, VN = ({y for e in S for y in e} for S in (M, N))
        near = {e: {f for f in N if not set(f) & VM and any(f[i] in nbr[e[0]] and f[1 - i] in nbr[e[1]] for i in (0, 1))}
                for e in M if not set(e) & VN}
        return VM, VN, near

    private = 0
    for turn in range(300):
        M, N = random_matching(), random_matching()
        if turn % 2:
            # N keeps a part of M, so that there are common edges
            N = set(rng.sample(sorted(M), rng.randint(1, len(M))))
            for x, y in rng.sample(full, len(full)):
                if all(z not in nbr[u] and z != u for e in N for u in e for z in (x, y)):
                    N.add((x, y))
        # (16.35), and (16.36) for the given sizes
        VM, VN, near = compare(M, N)
        r, p, h, L = len(M & N), len(VM & VN), len(VM - VN), 3 * 64 - 11 * len(M)
        a = len(N) - p + r
        assert 100 * r <= len(set(X) - VM - VN) * (4 * r + 6)
        assert 4 * (11 * a - L) <= a * (2 * h + 6 * (len(M) - len(N)) - 4 + L - a)
        s = min(len(M), len(N))
        M, N = set(rng.sample(sorted(M), s)), set(rng.sample(sorted(N), s))
        VM, VN, near = compare(M, N)
        C = set(X) - VM - VN
        a, r, p, L = len(near), len(M & N), len(VM & VN), 3 * 64 - 11 * s
        z = sum(y in C for x in C for y in nbr[x]) // 2
        assert a == s - p + r and p >= 2 * r
        assert 4 * (11 * a - L + z) <= a * (4 * s - 2 * p - 4 + L - a - z)
        assert all(len(fs) <= 5 for fs in near.values())
        assert all(len(near[e] & near[f]) <= 2 for e, f in combinations(near, 2))
        if a <= 5:
            assert sum(map(len, near.values())) <= opposite_bound(a, a)
        private += a
    classes = [{e for e, c in folded(False).items() if c == {i}} for i in range(12)]
    total = 0
    for M in classes:
        assert sum(len(M & N) for N in classes) == sum(len(compare(M, N)[2]) for N in classes) == 16
        total += sum(len(fs) for N in classes for fs in compare(M, N)[2].values())
    assert total == 15 * 64
    print("tests of Lemma 35.30, (16.32), (16.35) and (16.36) on Q_6:", private, "private edges")



def main():
    W = table()
    top = [max(W[a, s - a] for a in range(s + 1)) for s in range(TABLE + 1)]
    total, ones = [0], 0
    for i in range(TABLE):
        ones += bin(i).count("1")
        total.append(ones)
    assert top == total
    print("T(0..51) =", top)
    assert W[6, 7] == 22 and [b for b in range(13) if W[24 - b, b] == 52] == [12]
    print("W at 24:", [W[24 - b, b] for b in range(13)])
    print("W at 32:", [W[32 - b, b] for b in range(17)])

    # Theorem 25(a): the smaller side
    halves = {}
    for d in (2, 3, 4, 5):
        halves[d] = [(u, s - u) for s in range(2, 3 * 2 ** (d - 2)) for u in range(1, s)
                     if W[u, s - u] >= max((d - 1) * u, d * (s - u) - u)]
    assert halves == {2: [(1, 1)], 3: [(2, 2)], 4: [(4, 4), (5, 5)],
                      5: [(8, 8), (10, 10), (11, 11), (12, 11)]}
    print("smaller sides:", halves)

    # Lemma 23
    ten = equal_rows(W, 10, 10, 4)
    assert ten == [(4, 6, 4, 4, 12, 20), (5, 5, 5, 5, 15, 15), (6, 4, 4, 4, 20, 12)]
    print("ten rows of degree 4 on ten columns:", ten)
    prof = centre_profiles(W, 11)
    assert prof == [(5, 1, 6), (5, 2, 7), (6, 1, 9)]
    print("eleven rows on eleven columns, (r, t, f):", prof)
    assert W[9, 9] < 36

    # Lemma 27: rows of degree 5
    expected = {
        (20, 20): [(8, 12, 8, 8, 32, 52), (12, 8, 8, 8, 52, 32)],
        (21, 21): [(8, 13, 8, 8, 32, 57), (13, 8, 8, 8, 57, 32)],
        (23, 22): [(8, 14, 8, 8, 32, 67), (15, 8, 8, 8, 67, 32)],
    }
    for (a, b), want in expected.items():
        got = [t for t in equal_rows(W, a, b, 5) if not crowded(t[0], b - t[1])]
        assert got == want and W[a, b] == 5 * a
        print("rows of degree 5 on", (a, b), got)

    # Lemma 28 (a): seven rows of degree >= 3 on six columns, 22 edges
    assert profiles(W, 7, 6, 22, 3) == [(3, 3, 3, 3, 7, 9), (4, 3, 3, 3, 9, 7)]
    # Lemma 28 (b): seven rows and eight columns, 28 edges
    got = profiles(W, 7, 8, 28, 0)
    assert got == [(4, 4, 4, 4, 11, 9), (4, 4, 4, 3, 12, 9), (4, 4, 4, 4, 12, 8)]
    assert all(56 - 8 * x - 7 * y == -4 for x, y, *_ in got)
    assert max(top[i] + top[7 - i] for i in range(1, 7)) == 7
    print("7 x 8 with 28 edges:", got)
    # Lemma 28 (c): thirteen rows of degree >= 4 on twelve columns, 54 edges
    assert W[13, 12] == 54
    out = [t[:4] for t in profiles(W, 13, 12, 54, 4) if t[2] > 0]
    assert out == [(6, 6, 6, 6), (7, 6, 6, 6)]
    assert max(W[x, y] + W[13 - x, 12 - y] for x in range(14) for y in range(13)
               if 0 < x + y < 25) == 52
    print("13 x 12 with 54 edges:", out)
    # Lemma 28 (d): fourteen rows of degree >= 4 on thirteen columns, 60 edges
    assert W[14, 13] == 60 and top[26] == 57
    assert max(top[i] + top[27 - i] for i in range(1, 27)) == 57
    out = [t for t in profiles(W, 14, 13, 60, 4, {(7, 6): 21}) if t[2] > 0]
    assert out == [(6, 7, 6, 6, 20, 28), (7, 7, 7, 7, 21, 25), (8, 6, 6, 6, 28, 20)]
    print("14 x 13 with 60 edges:", out)

    # Lemma 29: 24 rows of degree 5 on 23 columns, all profiles and the score
    every = profiles(W, 24, 23, 120, 5, {(13, 12): 53, (14, 13): 59}, crowded, cheap=False)
    score = {t: 10 * t[2] - (552 - 23 * t[0] - 24 * t[1]) + 100 * (t[2] - t[3]) for t in every}
    listed = [(t, score[t]) for t in every if score[t] > 0 or t[3] <= t[2]]
    assert len(every) == 44926 and max(score[t] for t in every if t[3] > t[2] and
                                       score[t] <= 0) == -1
    assert listed == [((8, 15, 8, 5, 32, 75), 372), ((8, 15, 8, 6, 32, 74), 272),
                      ((8, 15, 8, 7, 32, 73), 172), ((8, 15, 8, 8, 32, 72), 72),
                      ((16, 8, 8, 8, 72, 32), 88)]
    print("24 x 23, profiles with positive score or h <= m:", listed)
    family = [372, 372, 272, 172, 172]
    assert [p * family[p - 1] for p in range(1, 6)] == [372, 744, 816, 688, 860]
    cases = [3 * 272 + 372, 5 * 160 + 372, 2 * 372 + 2 * 160, 160 + 160 + 372 + 372, 5 * 160,
             2 * 372 + 160, 2 * 272 + 2 * 160, 2 * 172 + 3 * 160, 2 * 172 + 4 * 160]
    assert cases == [1188, 1172, 1064, 1064, 800, 904, 864, 824, 984] and max(cases) < 1200

    # Lemmas 29.2 to 29.5
    new_bounds(W, top)

    # Lemma 30: sides of a coordinate with m >= h, m > 0
    first = [(a, b, max(5 * a, 6 * b - a), W[a, b], max(1, 6 * max(a, b) - W[a, b]))
             for a in range(1, LIMIT) for b in range(1, LIMIT + 1 - a)
             if max(5 * a, 6 * b - a) <= W[a, b]]
    assert first == [(16, 16, 80, 80, 16), (20, 20, 100, 100, 20), (21, 21, 105, 105, 21),
                     (22, 22, 110, 112, 20), (23, 22, 115, 115, 23), (23, 23, 115, 119, 19),
                     (23, 24, 121, 123, 21), (24, 23, 120, 123, 21)]
    print("sides for minimum degree 6:", first)

    # Lemma 31
    large = {L: [z for z in range(L // 2, L + 1) if W[z, L - z] >= 6 * z - 23] for L in (48, 50)}
    assert large == {48: [24], 50: [25]}
    print("larger shores of sides of order 48, 50 with 6z - 23 edges:", large)
    assert [s for s in range(1, 48) if top[s] >= 5 * (s // 2 + 1)] == [45, 47]
    assert [r for r in range(1, 24) if top[2 * r] >= 5 * r] == [16, 20, 21, 22, 23]
    assert top[30] == 71 and 5 * 15 - 4 == top[30]
    assert [top[2 * j] for j in (6, 7, 8)] == [20, 25, 32] and W[9, 9] < 36
    assert [6 * (N - 24) - top[2 * N - 48] for N in (46, 47)] == [20, 19]

    # Lemma 32
    want = {44: (89, 1, 1, 24, 24, 120, 440), 45: (281, 1, 1, 24, 24, 120, 335),
            46: (593, 2, 2, 23, 24, 117, 82), 47: (1041, 2, 2, 22, 24, 118, 1)}
    for L in (44, 45, 46, 47):
        got = pair_table(W, L)
        assert got == want[L], (L, got)
        print("two coordinates, shores of size", L, got)

    # Lemma 33: odd orders
    longer = {(n, m): [z for z in range((n + 1) // 2, n + 1) if W[z, n - z] >= 6 * z - m]
              for n, m in ((49, 22), (51, 22), (49, 23), (48, 23))}
    assert longer == {(49, 22): [25], (51, 22): [26], (49, 23): [25], (48, 23): [24]}
    print("larger shores of the longer sides for the orders 93 and 95:", longer)
    five = [(A, N - A) for N in range(1, LIMIT + 1) for A in range((N + 1) // 2, N + 1)
            if 5 * A <= top[N]]
    assert five == [(16, 16), (20, 20), (21, 21), (22, 22), (23, 22), (23, 23), (24, 23)]
    assert [t for t in range(1, 33) if 5 * (t // 2) <= top[t]] == [1, 31, 32]
    assert top[31] == 75 < 14 * 5 + 6
    print("smaller sides with at least as many covered vertices:", five)

    # Lemmas 34.2 to 34.4
    degree_seven(top)

    # Theorem 35.2, Lemma 35.5, Lemma 35.4 with Theorem 35.3, and Lemma 35.6
    small_degrees()
    seven_local()
    seven_global()
    order_192()
    seven_vertices()
    test_palettes()

    for k in range(2, 8):
        second_family(k)
    print("Proposition 17 checked for k = 2, ..., 7")

    # Propositions 35.8, 35.10, 35.12 and 35.13, Lemma 35.11
    sizes = {k: halves_graph(k) for k in (5, 7, 9)}
    assert sizes == {5: (24, 60), 7: (96, 336), 9: (384, 1728)}
    print("Proposition 35.8, k: (vertices, edges):", sizes)
    degree_three()
    degree_four()
    sizes = {k: even_degree(k) for k in (4, 6)}
    assert sizes == {4: (16, 32), 6: (64, 192)}
    print("Proposition 35.13, k: (vertices, edges):", sizes)

    # Theorem 35.14, Lemma 35.17 and Proposition 35.18
    optimal_covers(order_sixteen())

    # Theorem 35.19 and Lemmas 35.22, 35.23 and 35.26 to 35.45
    tables = degree_six()
    order_sixty(W)
    least_order(W)
    quartic_graphs()
    test_degree_six(tables)

    # Theorem 34: the first 96 vertices of Q_7 (last two entries not both 1)
    S = [v for v in range(128) if v < 96]
    assert all(v >> 5 != 3 for v in S) and len(S) == 96
    assert min(sum((v ^ (1 << i)) < 96 for i in range(7)) for v in S) == 6
    print("first 96 vertices of Q_7: minimum degree 6")


if __name__ == "__main__":
    main()
