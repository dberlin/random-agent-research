"""Integer certificates for Sections 9 to 12 of the paper.

Run with

    python CoverCertificates.py

The script needs only the standard library and takes a few seconds. All tests use integers or
exact fractions. It computes the table W(a, b) of Lemma 21, runs the finite enumerations quoted in
the text and compares every result with the list printed there; an assertion fails if they
differ. Unlike Check.py, this script is part of the proofs that quote it. At the end it checks
the graphs of Proposition 17 edge by edge for 2 <= k <= 7 (not part of a proof), and that the
96 vectors of Q_7 whose last two entries are not both 1 induce a subgraph of minimum degree 6
(Theorem 34; also proved in the text without the script).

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


def profiles(W, a, b, e, r, caps=None, crowd=False, cheap=True):
    """Profiles (x, y, m, h, P, Q) of the varying coordinates of a subgraph with a rows, b columns,
    e edges and all row degrees at least r: x, y covered rows and columns, P and Q the edges in the
    side of the covered rows (x rows, b - y columns) and in the other side. With cheap, only h <= m.
    caps bounds P on given sizes of the side of the covered rows; crowd rejects crowded such sides."""
    caps = caps or {}
    out = []
    for x in range(a + 1):
        for y in range(b + 1):
            if not 0 < x + b - y < a + b or (crowd and crowded(x, b - y)):
                continue
            p, q = min(W[x, b - y], caps.get((x, b - y), a * b)), W[a - x, y]
            for P in range(p + 1):
                for m in range(max(0, r * x - P), min(x, y) + 1):
                    for h in range((a - x) * (b - y) + 1):
                        Q = e - P - m - h
                        if (cheap and h > m) or Q < 0:
                            break
                        if Q <= q and Q + h >= r * (a - x):
                            out.append((x, y, m, h, P, Q))
    return out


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
    every = profiles(W, 24, 23, 120, 5, {(13, 12): 53, (14, 13): 59}, crowd=True, cheap=False)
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
    five = [(A, N - A) for N in range(1, LIMIT + 1) for A in range((N + 1) // 2, N + 1)
            if 5 * A <= top[N]]
    assert five == [(16, 16), (20, 20), (21, 21), (22, 22), (23, 22), (23, 23), (24, 23)]
    assert [t for t in range(1, 33) if 5 * (t // 2) <= top[t]] == [1, 31, 32]
    print("smaller sides with at least as many covered vertices:", five)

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
