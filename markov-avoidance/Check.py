"""Exact small-instance controls, not a path enumeration algorithm for large inputs."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product


def paths(rows, start=0):
    law = {(): Q(1)}
    for table in rows:
        law = {path + (v,): mass * p for path, mass in law.items()
               for v, p in enumerate(table[path[-1] if path else start]) if p}
    assert sum(law.values()) == 1
    return law


def hits(path, cell):
    return all(path[i] == s for i, s in cell)


def safe(path, cells):
    return not any(hits(path, c) for c in cells)


def check_sweep(rows, cells, m):
    """Independently enumerate the future sublaw to audit each hybrid step."""
    law = paths(rows)
    prev = sum(mass for x, mass in law.items() if safe(x, cells))
    stored = {0: [()] * m}
    marginal = {0: Q(1)}
    for t, table in enumerate(rows, 1):
        candidates = defaultdict(list)
        for r, pasts in stored.items():
            for s, p in enumerate(table[r]):
                if p:
                    candidates[s].extend((x + (s,), marginal[r] * p / m) for x in pasts)
        marginal, stored = {}, {}
        before = after = Q(0)
        touched = [c for c in cells if any(i < t for i, _ in c)]
        future = [c for c in cells if c not in touched]
        for s, pairs in candidates.items():
            prefixes, masses = zip(*pairs)
            marginal[s] = sum(masses)
            w = [z / marginal[s] for z in masses]
            assert marginal[s] == sum(z for x, z in law.items() if x[t - 1] == s)
            suffix = paths(rows[t:], s)
            vectors = [[safe(p + y, touched) for y in suffix] for p in prefixes]
            g = [safe(prefixes[0] + y, future) for y in suffix]
            gram = [[sum(q for q, a, b in zip(suffix.values(), v, u) if a and b)
                     for u in vectors] for v in vectors]
            # Select by the Gram scores, but verify using actual residuals.
            idx = range(len(w))
            target = [sum(a * b for a, b in zip(w, col)) for col in zip(*vectors)]
            count = Counter()
            for k in range(1, m + 1):
                j = min(idx, key=lambda a: gram[a][a] + 2 * sum(
                    (count[i] - k * w[i]) * gram[i][a] for i in idx))
                count[j] += 1
                error = [sum(count[i] * v for i, v in enumerate(col)) - k * u
                         for col, u in zip(zip(*vectors), target)]
                assert sum(q * e**2 for q, e in zip(suffix.values(), error)) <= k
            stored[s] = [prefixes[i] for i in count.elements()]
            before += marginal[s] * sum(q * u * b for q, u, b in zip(suffix.values(), target, g))
            after += marginal[s] * sum(q for p in stored[s] for y, q in suffix.items()
                                       if safe(p + y, cells)) / m
        assert before == prev and (after - before)**2 * m <= 1
        prev = after
    witnesses = [p for ps in stored.values() for p in ps if safe(p, cells)]
    assert bool(witnesses) == (prev > 0) and all(p in law for p in witnesses)


def bridge(rows, cell):
    """Build the pinned chain from backward probabilities, skipping zero rows."""
    suffix = [Q(1)] * len(rows[-1][0])
    out = []
    for t in reversed(range(len(rows))):
        terms = [[p * suffix[v] * all(v == b for i, b in cell if i == t)
                  for v, p in enumerate(row)] for row in rows[t]]
        suffix = [sum(row) for row in terms]
        out.append([tuple(x / z for x in row) if z else () for row, z in zip(terms, suffix)])
    return suffix[0], list(reversed(out))


def check_chains():
    def row(p):
        return Q(1) - p, p

    rows = [[row(Q(1, 2**33))], [row(Q(1, 3)), row(1)],
            [row(Q(2, 3)), row(0)], [row(Q(1, 2)), row(Q(3, 7))]]
    first = ((0, 1),)
    pair = ((1, 0), (3, 1))
    triple = ((0, 0), (2, 1), (3, 0))
    impossible = ((0, 1), (1, 0))
    law = paths(rows)
    for cells in [[], [()], [impossible], [first, first], [first, pair, triple, pair],
                  [triple, pair, impossible, first], [((2, 0),), ((2, 1),)]]:
        check_sweep(rows, cells, 5)
        risk = sum(q for x, q in law.items() if not safe(x, cells))
        total = upper = Q(0)
        for i, c in enumerate(cells):
            mass, pinned = bridge(rows, c)
            truth = {x: q for x, q in law.items() if hits(x, c)}
            assert mass == sum(truth.values())
            if not mass:
                continue
            conditional = paths(pinned)
            assert conditional == {x: q / mass for x, q in truth.items()}
            z = sum(q for x, q in conditional.items() if safe(x, cells[:i]))
            total += mass * z
            # Largest allowed additive overestimate followed by upward padding.
            upper += mass * min(1, z + Q(1, 4 * len(cells)))
        assert risk == total <= min(1, upper) <= Q(5, 4) * risk
    print('Hybrid identities, supported witnesses and pinned risks: seven cell families')


def basis(m, i):
    """Coefficients of the cardinal polynomial on the grid j/m, low degree first."""
    p = [Q(1)]
    for j in range(m + 1):
        if j != i:
            p = [(m * a - j * b) / (i - j) for a, b in zip([Q(0)] + p, p + [Q(0)])]
    return p


def check_extrapolation():
    for d in range(1, 7):
        weights = [sum(a * 2**j for j, a in enumerate(basis(d, i))) for i in range(d + 1)]
        assert sum(map(abs, weights)) < 12**d
        counts = [1] + [0] * (2 * d)
        for r in range(15):
            retained = sum(w * Q(i, 2 * d)**r for i, w in enumerate(weights))
            assert retained == Q(sum(counts[:d + 1]), (2 * d)**r)
            assert 0 < retained <= 1 and (retained == 1) == (r <= d)
            counts = [j * counts[j] + (2*d - j + 1) * (counts[j - 1] if j else 0)
                      for j in range(2*d + 1)]
    # Query 0 once, twice or three times depending on two other control bits.
    # The repeated answers are compared, not replaced by fresh acceptance bits.
    def run(tape, persistent):
        trace = []
        def query(i):
            v = tape[i if persistent else len(trace)]
            trace.append((i, v))
            return v
        b = query(0)
        for i in (1, 2):
            if query(i):
                b ^= query(0)
        return b, tuple(trace)

    genuine = Counter()
    for word in product(range(2), repeat=3):
        b, trace = run(word, True)
        genuine[b, len(trace)-3] += Q(1, 8)
    fresh = Counter()
    for tape in product(range(2), repeat=5):
        b, trace = run(tape, False)
        if len(set(trace)) == 3:
            fresh[b, len(trace)-3] += Q(1, 32)
    assert all(fresh[b, r] * 2**r == z for (b, r), z in genuine.items())
    assert genuine[1, 2] == Q(1, 8)
    # Include an unseen high-degree contribution and signed node errors.
    d, m = 1, 10
    f = [Q(1, 8), Q(1, 4), Q(1, 8)] + [Q(0)] * 10 + [Q(1, 2)]
    coeff = [Q(0)] * (m + 1)
    for i in range(m + 1):
        y = sum(z * Q(i, 32*m)**r for r, z in enumerate(f)) + Q((-1)**i, 32**(m+1))
        for j, a in enumerate(basis(m, i)):
            coeff[j] += a * y
    error = sum(abs(coeff[j] * 32**j - f[j]) for j in range(d + 1))
    assert error <= 2 * Q(32**d * 12**m, 32**(m+1)) < Q(1, 16)
    print('Repeat weights, coupon extrapolation and low-repeat recovery with a high-degree tail')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    check_chains()
    check_extrapolation()
