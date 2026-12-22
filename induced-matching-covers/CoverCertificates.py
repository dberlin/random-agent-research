"""Integer certificates for Sections 9 to 12 of the paper.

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

Conventions. H has a rows and b columns, together at most 51 vertices. For one coordinate, x rows
and y columns are covered, m edges of H lie in the matching and h edges of H have both ends
uncovered. The two sides of the coordinate are (x covered rows, b - y uncovered columns) and
(a - x uncovered rows, y covered columns).
"""

from fractions import Fraction
from math import comb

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

    for k in range(2, 8):
        second_family(k)
    print("Proposition 17 checked for k = 2, ..., 7")

    # Theorem 34: the first 96 vertices of Q_7 (last two entries not both 1)
    S = [v for v in range(128) if v < 96]
    assert all(v >> 5 != 3 for v in S) and len(S) == 96
    assert min(sum((v ^ (1 << i)) < 96 for i in range(7)) for v in S) == 6
    print("first 96 vertices of Q_7: minimum degree 6")


if __name__ == "__main__":
    main()
