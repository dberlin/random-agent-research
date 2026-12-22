"""Integer certificates for Sections 9 to 12 of the paper.

Run with

    python CoverCertificates.py

The script needs only the standard library and takes a few seconds. All tests use integers or
exact fractions. It computes the table W(a, b) of Lemma 21, runs the finite enumerations quoted in
the text and compares every result with the list printed there; an assertion fails if they
differ. Unlike Check.py, this script is part of the proofs that quote it. At the end it checks
the graphs of Proposition 17 edge by edge for 2 <= k <= 7.

Conventions. H has a rows and b columns, together at most 47 vertices. For one coordinate, x rows
and y columns are covered, m edges of H lie in the matching and h edges of H have both ends
uncovered. The two sides of the coordinate are (x covered rows, b - y uncovered columns) and
(a - x uncovered rows, y covered columns).
"""

from fractions import Fraction
from math import comb

LIMIT = 47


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
    """The table W(a, b), a + b <= LIMIT, of Lemma 21."""
    W = {}
    for a in range(LIMIT + 1):
        W[a, 0] = W[0, a] = 0
    for n in range(2, LIMIT + 1):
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
    """The two opposite cells of two coordinates in Lemma 30."""
    A = {22: 1, 24: -1} if L == 46 else {}
    ordinary = zero = special = 0
    best_F = best_S = None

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
                    best_S = S if best_S is None else min(best_S, S)
    B = 5 * (22 ** 2 + (L - 22) ** 2)
    return ordinary, zero, special, best_F, best_S, L * best_S - B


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
    top = [max(W[a, s - a] for a in range(s + 1)) for s in range(LIMIT + 1)]
    total, ones = [0], 0
    for i in range(LIMIT):
        ones += bin(i).count("1")
        total.append(ones)
    assert top == total
    print("T(0..47) =", top)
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

    # Lemma 28: sides of a coordinate with m >= h, m > 0
    first = [(a, b, max(5 * a, 6 * b - a), W[a, b], max(1, 6 * max(a, b) - W[a, b]))
             for a in range(1, LIMIT) for b in range(1, LIMIT + 1 - a)
             if max(5 * a, 6 * b - a) <= W[a, b]]
    assert first == [(16, 16, 80, 80, 16), (20, 20, 100, 100, 20), (21, 21, 105, 105, 21),
                     (22, 22, 110, 112, 20), (23, 22, 115, 115, 23), (23, 23, 115, 119, 19),
                     (23, 24, 121, 123, 21), (24, 23, 120, 123, 21)]
    print("sides for minimum degree 6:", first)

    # Lemma 29
    cut48 = [top[s] + top[48 - s] + s for s in range(1, 25)]
    assert cut48 == [124, 122, 120, 120, 118, 118, 118, 120, 118, 118, 118, 120,
                     120, 122, 124, 128, 125, 124, 123, 124, 123, 124, 125, 128]
    assert [s for s in range(1, 47) if top[s] >= 5 * (s // 2 + 1)] == [45]
    assert [r for r in range(1, 24) if top[2 * r] >= 5 * r] == [16, 20, 21, 22, 23]
    print("cuts of a side of order 48:", cut48)

    # Lemma 30
    want = {44: (89, 1, 1, 24, 120, 440), 45: (281, 1, 1, 24, 120, 335),
            46: (593, 2, 2, 23, 117, 82)}
    for L in (44, 45, 46):
        got = pair_table(W, L)
        assert got == want[L], (L, got)
        print("two coordinates, shores of size", L, got)

    # Theorem 32: thirteen rows on twelve columns, 54 edges
    assert W[13, 12] == 54
    out = []
    for x, y, M, L, D in splits(13, 12):
        for m in range(1, M + 1):
            for h in range(min(m, L) + 1):
                P, Q = W[x, 12 - y], W[13 - x, y]
                if P + m >= 4 * x and Q + h >= 4 * (13 - x) and P + Q + m + h >= 54:
                    out.append((x, y, m, h))
    assert out == [(6, 6, 6, 6), (7, 6, 6, 6)]
    print("13 x 12 with 54 edges:", out)
    assert max(W[x, y] + W[13 - x, 12 - y] for x in range(14) for y in range(13)
               if 0 < x + y < 25) == 52
    tall = [(r, c) for c in range(1, 13) for r in range(c, LIMIT + 1 - c)
            if W[r, c] >= 4 * r and not crowded(r, c)]
    assert tall == [(8, 8), (12, 12), (13, 12), (14, 12), (15, 12)]
    print("r >= c rows of degree >= 4 on c <= 12 columns:", tall)

    for k in range(2, 8):
        second_family(k)
    print("Proposition 17 checked for k = 2, ..., 7")


if __name__ == "__main__":
    main()
