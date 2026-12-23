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
  * The partition encoding and the promise example (n + 1 answers under the
    unique-intersection promise).
  * Section 5 (coloured patterns under a promise): the packing number B by brute force; the
    protocol of Section 5.1 with exact integer weights, on all coloured lists over a 3-element
    ground set, on random lists over 4 and 5 elements and on the empty-versus-singletons example
    (correct output on every promised pair, weight loss >= alpha and potential factor 1 - alpha
    in every branch of every phase, phases and bits within Theorem 5(a)); Lemma 12 on small
    rectangles; the density formula and the derivative identity of Section 5.5 on random
    matrices; the numerical side conditions.
  * Section 7: prefix tests with exact rational arithmetic and a short-instance sign transform;
    light-label shielding, including both possible answers when the true label is shielded.
None of this is part of a proof.
"""

import math
import random
import time
from fractions import Fraction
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


# ---------------------------------------------------------------------------------------------
# Section 5: coloured patterns under a promise. A list is a tuple of (mask, colour) with distinct
# masks over the ground set {0, ..., n-1}.

def packing_number(P, cores=None, layer=None):
    """B: the largest b with a core T and b labels of each colour containing T whose petals
    (label minus T) are pairwise disjoint as an indexed family (so the empty petal may repeat).
    By default the cores are intersections of nonempty subfamilies. If layer=(n,k),
    impose the additional petal mass budget for private fillers."""
    if cores is None:
        cores = set()
        for m, _ in P:
            cores |= {m & t for t in cores} | {m}
    col = dict(P)
    best = 0
    for T in cores:
        pet = [(m & ~T, c) for m, c in P if m & T == T and m != T]
        if layer is not None:
            n, k = layer
            budget = min(k - T.bit_count(), n - 2 * k + T.bit_count())

        def rec(i, used, k0, k1):
            if i == len(pet):
                if T in col:  # empty petal of colour col[T] repeats freely
                    return k1 if col[T] == 0 else k0
                return min(k0, k1)
            p, c = pet[i]
            v = rec(i + 1, used, k0, k1)
            if p & used == 0 and (layer is None or (used | p).bit_count() <= budget):
                v = max(v, rec(i + 1, used | p, k0 + (c == 0), k1 + (c == 1)))
            return v

        best = max(best, rec(0, 0, 0, 0))
    return best


def promise_mono(pool):
    return len({c for _, c in pool}) <= 1


@lru_cache(maxsize=None)
def promise_phase(n, q, pool):
    """Public data of a phase of the protocol of Section 5.1 (alpha = 1/(4q), q = B + 1) on a
    pool, a sorted tuple of (mask, colour), with assertions. Exact integer weights: a label of
    colour c in a pool with a_0, a_1 labels of the two colours has weight a_(1-c), so each
    colour has weight a_0 a_1 and the total is 2 a_0 a_1."""
    a = [sum(1 for _, c in pool if c == col) for col in (0, 1)]
    tot = 2 * a[0] * a[1]

    def W(ids):
        return sum(a[1 - c] for _, c in ids)

    def big_loss(kept):  # loss >= alpha, i.e. 4q (tot - W(kept)) >= tot
        return 4 * q * (tot - W(kept)) >= tot

    def potential_drops(kept):
        b = [sum(1 for _, c in kept if c == col) for col in (0, 1)]
        return 4 * q * b[0] * b[1] <= (4 * q - 1) * a[0] * a[1]

    T = 0
    for e in range(n):
        if 4 * q * W([A for A in pool if A[0] >> e & 1]) > (4 * q - 1) * tot:
            T |= 1 << e
    reps = sorted({min(e for e in range(n) if (T & ~m) >> e & 1) for m, _ in pool if m & T != T})
    assert len(reps) <= len(pool)
    fail = {}
    for e in reps:
        kept = tuple(A for A in pool if not A[0] >> e & 1)
        assert 4 * q * W(kept) < tot and big_loss(kept) and potential_drops(kept)
        fail[e] = kept
    Q1 = tuple(A for A in pool if A[0] & T == T)
    data = {"reps": reps, "fail": fail, "Q1": Q1}
    if big_loss(Q1):
        assert potential_drops(Q1)
        data["end1"] = True
        return data
    data["end1"] = False
    nb = {S: [A for A in Q1 if S[0] & A[0] & ~T] for S in Q1}
    heavy = [S for S in Q1 if 4 * q * W(nb[S]) >= tot]
    traces = {}
    for S in heavy:
        tl = sorted({A[0] & S[0] for A in Q1})
        br = {}
        for tau in tl:
            kept = tuple(A for A in Q1 if A[0] & S[0] == tau)
            assert big_loss(kept) and potential_drops(kept)
            if tau & ~T == 0:
                assert not set(kept) & set(nb[S])
            br[tau] = kept
        traces[S] = (tl, br)
    hs = set(heavy)
    Q2 = tuple(A for A in Q1 if A not in hs)
    # Lemma 10: if no heavy label is kept, the phase has lost at least alpha in total
    assert big_loss(Q2) and potential_drops(Q2)
    data.update(heavy=heavy, traces=traces, Q2=Q2)
    return data


@lru_cache(maxsize=None)
def promise_worst(n, q, L, pool):
    """Worst-case numbers of bits and of phases from this pool, over all branches."""
    if promise_mono(pool):
        return (0, 0)
    D = promise_phase(n, q, pool)
    branches = [(1 + L, k) for k in D["fail"].values()]  # Alice names a missed element
    branches += [(2 + L, k) for k in D["fail"].values()]  # Bob does
    if D["end1"]:
        branches.append((2, D["Q1"]))
    else:
        for S in D["heavy"]:
            branches += [(3 + 2 * L, k) for k in D["traces"][S][1].values()]
        branches.append((3, D["Q2"]))
    bits = ph = 0
    for c, k in branches:
        b2, p2 = promise_worst(n, q, L, k)
        bits, ph = max(bits, c + b2), max(ph, 1 + p2)
    return (bits, ph)


def promise_run(n, q, L, pool, X, Y, stats):
    """Run the protocol on inputs X, Y; returns (output, bits)."""
    bits = 0
    while not promise_mono(pool):
        D = promise_phase(n, q, pool)
        R = sum(1 << e for e in D["reps"])
        if X & R != R:
            e = next(e for e in D["reps"] if not X >> e & 1)
            bits, pool, key = bits + 1 + L, D["fail"][e], "fail1"
        elif Y & R != R:
            e = next(e for e in D["reps"] if not Y >> e & 1)
            bits, pool, key = bits + 2 + L, D["fail"][e], "fail1"
        elif D["end1"]:
            bits, pool, key = bits + 2, D["Q1"], "loss1"
        else:
            hs = [S for S in D["heavy"] if S[0] & X == S[0]]
            if hs:
                tl, br = D["traces"][hs[0]]
                tau = Y & hs[0][0]
                if tau not in br:  # off the promise: Bob sends the first trace of the list
                    tau = tl[0]
                bits, pool, key = bits + 3 + 2 * L, br[tau], "heavy"
            else:
                bits, pool, key = bits + 3, D["Q2"], "light"
        stats[key] = stats.get(key, 0) + 1
    return (pool[0][1] if pool else 0), bits


def bounds(d, B):
    phases = 8 * (B + 1) * math.log(d / 2) + 1
    return phases, phases * (2 * clog(d) + 3)


def check_promise_family(n, P, stats):
    d, B = len(P), packing_number(P)
    if promise_mono(P):
        assert B == 0
        return B
    assert B >= 1
    q, L, pool = B + 1, clog(d), tuple(sorted(P))
    ph_bound, bit_bound = bounds(d, B)
    wb, wp = promise_worst(n, q, L, pool)
    assert wp <= ph_bound + 1e-9 and wb <= bit_bound + 1e-9
    full = (1 << n) - 1
    for Z, c in P:  # every promised pair: X = Z + A, Y = Z + C, A and C disjoint outside Z
        rest = full & ~Z
        A = rest
        while True:
            C = rest & ~A
            while True:
                out, bits = promise_run(n, q, L, pool, Z | A, Z | C, stats)
                assert out == c and bits <= wb
                if C == 0:
                    break
                C = (C - 1) & rest & ~A
            if A == 0:
                break
            A = (A - 1) & rest
    return B


def check_promise_protocol(rng):
    stats = {}
    count = 0
    worstB = 0
    # exhaustive over all two-coloured families of subsets of a 3-element ground set
    n = 3
    for colouring in product((None, 0, 1), repeat=1 << n):
        P = tuple((m, c) for m, c in enumerate(colouring) if c is not None)
        if not P:
            continue
        B = check_promise_family(n, P, stats)
        worstB = max(worstB, B)
        count += 1
    exhaustive = count
    # random families on 4 and 5 elements
    for n, trials in ((4, 150), (5, 40)):
        for _ in range(trials):
            d = rng.randint(2, min(12, 1 << n))
            masks = rng.sample(range(1 << n), d)
            P = tuple((m, rng.randrange(2)) for m in masks)
            check_promise_family(n, P, stats)
            count += 1
    # empty versus singletons: B = n (B would be 1 if the empty petal could not repeat)
    for n in (3, 4, 5, 6):
        P = ((0, 0),) + tuple((1 << i, 1) for i in range(n))
        assert packing_number(P) == n
        B = check_promise_family(n, P, stats)
        count += 1
        # with the empty petal counted once the packing number would be 1, and for n >= 5 the
        # phase lemma fails for alpha = 1/8 (no label is heavy and nothing is lost)
        if n < 5:
            continue
        try:
            promise_phase(n, 2, tuple(sorted(P)))
            raise RuntimeError("expected the phase lemma to fail with q = 2")
        except AssertionError:
            pass
    # cores: intersections of subfamilies give the same B as all subsets of the ground set
    for _ in range(60):
        n = 4
        masks = rng.sample(range(1 << n), rng.randint(2, 7))
        P = tuple((m, rng.randrange(2)) for m in masks)
        assert packing_number(P) == packing_number(P, cores=range(1 << n))
    return (f"promise protocol: {count} coloured families ({exhaustive} exhaustive on 3 elements), "
            f"every promised pair answered correctly, loss >= alpha in every branch, "
            f"phases and bits within the bound of Theorem 5(a); branch counts {stats}")


def disjoint_pairs_in_rectangle_ok(q, A, Bs):
    pairs = [(a, b) for a in A for b in Bs]
    if any(bin(a & b).count("1") == 1 for a, b in pairs):
        return True
    return sum(1 for a, b in pairs if a & b == 0) <= 2 ** q


def check_rectangles(rng):
    # Lemma 12: a rectangle with no singleton intersection holds at most 2^q disjoint pairs
    cnt = 0
    for q in (1, 2):
        N = 1 << q
        for Am in range(1 << N):
            A = [a for a in range(N) if Am >> a & 1]
            for Bm in range(1 << N):
                Bs = [b for b in range(N) if Bm >> b & 1]
                assert disjoint_pairs_in_rectangle_ok(q, A, Bs)
                cnt += 1
    for q in (3, 4):
        N = 1 << q
        for _ in range(3000):
            A = [a for a in range(N) if rng.random() < 0.4]
            Bs = [b for b in range(N) if rng.random() < 0.4]
            # make it singleton-free by greedy deletion from B
            Bs = [b for b in Bs if all(bin(a & b).count("1") != 1 for a in A)]
            assert disjoint_pairs_in_rectangle_ok(q, A, Bs)
            cnt += 1
    return f"rectangles: {cnt} singleton-free rectangles hold at most 2^q disjoint pairs"


def check_derivative(rng):
    """The density 1 + rho h(a) h(b) and the derivative identity of Section 5.5 on random
    [0,1] matrices over {0,1}^s (exact arithmetic), and the numerical side conditions."""
    F = Fraction
    def mu(z):  # joint law of one index
        return {(0, 0): (1 + z) / 3, (0, 1): (1 - z) / 3, (1, 0): (1 - z) / 3, (1, 1): z / 3}
    pi = {0: F(2, 3), 1: F(1, 3)}
    for z in (F(0), F(1, 5), F(2, 3), F(1)):
        rho = (3 * z - 1) / 2
        for (u, v), p in mu(z).items():
            h = lambda t: 3 * t - 1  # sqrt(2) h, so h(u) h(v) = (3u-1)(3v-1)/2
            assert p == pi[u] * pi[v] * (1 + rho * h(u) * h(v) / 2)
    for s in (2, 3, 4):
        N = 1 << s
        for _ in range(6):
            M = [[F(rng.randint(0, 6), 6) for _ in range(N)] for _ in range(N)]
            cols = [rng.randrange(2) for _ in range(s)]
            def E(laws):
                tot = F(0)
                for a in range(N):
                    for b in range(N):
                        p = F(1)
                        for i in range(s):
                            p *= laws[i][(a >> i & 1, b >> i & 1)]
                        tot += p * M[a][b]
                return tot
            base = mu(F(0))
            delta = {k: mu(F(1))[k] - base[k] for k in base}
            point = lambda k: {kk: F(int(kk == k)) for kk in base}
            u0 = E([base] * s)
            for V in ([i for i in range(s) if cols[i] == 1], list(range(s))):
                # derivative at z = 0 by linearity in each index
                der = sum(E([delta if j == i else base for j in range(s)]) for i in V)
                rhs = F(0)
                for i in V:
                    ui = E([point((1, 1)) if j == i else base for j in range(s)])
                    e00 = E([point((0, 0)) if j == i else base for j in range(s)])
                    rhs += ui / 3 + F(2, 3) * e00 - u0
                assert der == rhs
    # the numerical side conditions with m = 2 ceil(log(2 + r)) + 5
    for r in range(0, 5000):
        m = 2 * clog(2 + r) + 5
        assert math.sqrt(r) * 2 ** (-m - 1) <= 1
        assert 1.5 * math.sqrt(r) * (m + 1) * 2 ** (-m) <= 1
    for b in range(0, 10000):  # (2/3) sqrt(b) <= b/18 + 2, i.e. (b + 36)^2 >= 144 b
        assert (b + 36) ** 2 >= 144 * b
    return ("derivative: density 1 + rho h h, the identity F'(0) = sum u_i/3 + 2 E[M 1_00] - u_0 "
            "on random matrices, and the tail conditions for m = 2 ceil(log(2+r)) + 5")


def check_promise_arith():
    for x in range(0, 101):
        for y in range(0, 101):
            X, Y = Fraction(x, 100), Fraction(y, 100)
            assert (1 - X) * (1 - Y) <= 1 - (X + Y) / 2
    for B in range(1, 200):
        q = B + 1
        alpha = Fraction(1, 4 * q)
        assert Fraction(1, 2) - alpha >= (2 * q - 1) * alpha
        for d in (2, 3, 5, 17, 1000, 10 ** 6):
            k = math.floor(8 * q * math.log(d / 2)) + 1  # one more than allowed
            assert (1 - float(alpha)) ** k * d * d / 4 < 1
    return "arithmetic: (1-x)(1-y) <= 1-(x+y)/2, the greedy margin, the phase count"


# Section 7: recovery on layers. The transforms below test the decoding logic, not bit costs.

def check_layers():
    # Tied sizes, an optional empty label, unequal sizes and positive gaps (including s = g).
    cases = [(4, 2, (3, 5, 1, 2, 4, 8, 0)), (5, 2, (9, 10, 1, 4, 0)),
             (6, 2, (3, 5, 9, 17, 0)), (6, 2, (3, 5, 1, 4)), (6, 3, (7, 14, 3, 8, 16))]
    checks = 0
    for n, k, labels in cases:
        layer = [x for x in range(1 << n) if x.bit_count() == k]
        for x, y in product(layer, repeat=2):
            if x & y not in labels:
                continue
            for end in range(1, len(labels) + 1):
                if not labels[end - 1]:
                    break
                answer, _ = layer_test(n, k, labels, end, x, y)
                assert answer == (x & y in labels[:end])
                checks += 1
            assert shielded_answers(n, k, labels, x, y) == {x & y}

    # The whole label 3 is contained in Bob's set but not Alice's; its representative 1
    # scores one. Swapping the inputs forces Bob's containment test instead.
    for x, y in ((5, 3), (3, 5)):
        assert layer_test(4, 2, (3, 1), 1, x, y, {3: 1}) == (False, False)
    # The missing-both set can be larger than g + L on a positive instance.
    assert layer_test(8, 4, (15, 16, 32, 64, 128), 5, 15, 15) == (True, True)
    assert shielded_answers(0, 0, (0,), 0, 0) == {0}

    # One large label covers eight singletons: V(255) = 9 > 4h = 8.
    family = (255,) + tuple(1 << i for i in range(8)) + (0,)
    for truth in family:
        y = truth | ((1 << (8 - truth.bit_count())) - 1) << 8
        assert shielded_answers(16, 8, family, 255, y) == {truth}
    return f"layers: {checks} prefix decisions; whole labels, negative shortcut and shielding"


def layer_estimates(a, b, budget):
    """Orthogonal sign columns; send floor measurements modulo a public integer. Unlike
    the paper's colouring this test code can spend an extra log(budget) per row."""
    rows = 1 << clog(len(a))
    signs = [tuple((-1) ** (i & j).bit_count() for i in range(len(a))) for j in range(rows)]
    radius = math.ceil(16 * budget)
    modulus = 2 * radius + 1
    residuals = []
    for row in signs:
        ua = math.floor(16 * sum(s * v for s, v in zip(row, a)))
        message = ua % modulus
        projected = sum(s * v for s, v in zip(row, b))
        ub = math.floor(16 * projected)
        decoded = ub + (message - ub + radius) % modulus - radius
        assert decoded == ua
        residuals.append(Fraction(decoded, 16) - projected)
    return [sum(row[i] * r for row, r in zip(signs, residuals)) / rows for i in range(len(a))]


def layer_test(n, k, labels, end, x, y, representatives=None):
    """Return (prefix membership, used very negative shortcut) on the given list."""
    prefix = labels[:end]
    supports = [(representatives or {}).get(s, s) for s in prefix]
    assert all(r and sub(r, s) for r, s in zip(supports, prefix))

    def weights(u):
        return [Fraction((u & r).bit_count(), r.bit_count()) for r in supports]

    positive = max(sum(weights(s)) for s in labels)
    limit = n - 2 * k + prefix[-1].bit_count()
    loads = sorted((sum(weights(1 << i)) for i in range(n)), reverse=True)
    negative = sum(loads[:limit])
    a = weights(x)
    b = [1 - v for v in weights(y)]
    z = [u - v for u, v in zip(a, b)]
    assert sum(max(v, 0) for v in z) <= positive
    lower = Fraction(math.floor(4 * sum(a)), 4) - sum(b)
    assert lower <= sum(z) < lower + Fraction(1, 4)
    if lower < -negative - Fraction(1, 4):
        return True, True
    budget = 2 * positive + negative + 1
    assert sum(map(abs, z)) <= budget
    estimates = layer_estimates(a, b, budget)
    assert all(abs(est - v) < Fraction(1, 8) for est, v in zip(estimates, z))
    named = [s for s, est in zip(prefix, estimates) if est >= Fraction(3, 4) and sub(s, y)]
    assert len(named) <= 2 * positive
    return any(sub(s, x) for s in named), False


def shielded_answers(n, k, labels, x, y):
    """All possible results if every off-list test is answered adversarially."""
    m = len(labels)
    if m == 1:
        return set(labels)
    h = max(sum((s >> i) & 1 for s in labels) for i in range(n))
    loads = {s: sum(Fraction((s & t).bit_count(), t.bit_count()) for t in labels if t)
             for s in labels}
    light = tuple(s for s in labels if loads[s] <= 4 * h)
    half = len(light) // 2
    assert 4 * len(light) > 3 * m and half and light[half - 1]
    if x & y in light:
        answers = (layer_test(n, k, light, half, x, y)[0],)
    else:
        answers = (False, True)
    results = set()
    for answer in answers:
        removed = light[half:] if answer else light[:half]
        kept = tuple(s for s in labels if s not in removed)
        assert x & y in kept and 4 * len(kept) <= 3 * m
        results.update(shielded_answers(n, k, kept, x, y))
    return results


def signed_choice(choices):
    """Bisect by the two rounded mean weights, *not* by Hamming distance."""
    height = max(1, clog(len(choices)))
    scale = 4 * height
    mean = Fraction(sum(b.bit_count() - a.bit_count() for a, b in choices), len(choices))

    def estimate(part):
        return (scale * sum(b.bit_count() for _, b in part) // len(part)
                - scale * sum(a.bit_count() for a, _ in part) // len(part))

    while len(choices) > 1:
        mid = len(choices) // 2
        choices = min(choices[:mid], choices[mid:], key=estimate)
    a, b = choices[0]
    assert b.bit_count() - a.bit_count() <= mean + Fraction(1, 2)
    return a, b


def finish_core(n, k, labels, q, core, x, y):
    """Simulate the public transcript. Neither private scan uses the other input."""
    g = n - 2 * k
    pool = {s: c for s, c in labels if sub(core, s)
            and 2 * q * (s ^ core).bit_count() <= g + core.bit_count()}
    while len(set(pool.values())) > 1:
        m = len(pool)
        a = core
        for i in range(n):
            bit = 1 << i
            if 3 * sum(bool(s & bit) for s in pool) > 2 * m:
                a |= bit
                if 3 * sum(sub(a, s) for s in pool) <= 2 * m:
                    break
        contains = {s: c for s, c in pool.items() if sub(a, s)}
        if not (sub(a, x) and sub(a, y)):
            pool = {s: c for s, c in pool.items() if s not in contains}
        elif 3 * len(contains) <= 2 * m:
            pool = contains
        else:
            used = 0
            for j in range(2 * q):
                colour = 1 - contains[a] if a in contains else j % 2
                choice = next((s for s, c in contains.items()
                               if c == colour and sub(s, x) and not s & used), None)
                if choice is None:
                    break
                used |= choice ^ a
            else:
                raise AssertionError("packing budget exceeded")
            meet = next((s & used for s in contains if sub(s, y) and s & used), 0)
            if not meet:
                return 1 - colour
            point = meet & -meet
            pool = {s: c for s, c in contains.items() if s & point}
        assert x & y in pool and 3 * len(pool) <= 2 * m
    return next(iter(pool.values()))


def check_signed_layers():
    # A contained type has (a,b)=(1,0), not a negative 01 probability.
    labels = ((0, 0), (1, 1), (2, 1))
    assert packing_number(labels, layer=(2, 1)) == 0
    assert packing_number(labels, layer=(4, 1)) == 1
    assert packing_number(labels, layer=(6, 2)) == 2
    cases = [(2, 1, labels), (6, 2, labels),
             (7, 3, ((0, 0), (3, 1), (4, 0), (7, 1), (24, 0), (96, 1))),
             (8, 2, tuple((i, i % 3 == 0) for i in (0, 1, 2, 4, 8, 16, 32, 64))),
             (9, 3, ((3, 0), (7, 1), (11, 0), (19, 1), (1, 1), (32, 1), (64, 0)))]
    count = 0
    for n, k, labels in cases:
        q = 1 + packing_number(labels, layer=(n, k))
        groups = {}
        for i in range(n):
            key = tuple(s for s, _ in labels if s & (1 << i))
            if key:
                groups[key] = groups.get(key, 0) | (1 << i)
        types = list(groups.values())
        p = len(types)
        layer = [x for x in range(1 << n) if x.bit_count() == k]
        colours = dict(labels)
        for x, y in product(layer, repeat=2):
            z = x & y
            if z not in colours:
                continue
            candidates = [0]
            for block in types:
                if sub(block, z):
                    candidates += [a | block for a in candidates]
                size = block.bit_count()
                lo = p * (x & block).bit_count() // size
                hi = p * (block & ~y).bit_count() // size
                assert max(0, hi - lo) * size <= p * (block & ~(x | y)).bit_count() + size

            def bits(value, j):
                return sum(1 << i for i, t in enumerate(types)
                           if p * (t & value).bit_count() >= j * t.bit_count())

            choices = [(bits(x, j), bits(~y, j)) for j in range(1, p + 1)]
            a, b = signed_choice(choices)
            recovered = sum(t for i, t in enumerate(types) if a & ~b & (1 << i))
            assert recovered == z
            for core in candidates:
                if 2 * q * (z ^ core).bit_count() <= n - 2 * k + core.bit_count():
                    assert finish_core(n, k, labels, q, core, x, y) == colours[z]
                    count += 1

    # Every selected type is positive, yet only a whole contained block can be returned.
    for x, y in ((3, 5), (5, 3)):
        a, b = signed_choice([(7, 0)] * 3)
        assert [s for i, s in enumerate((1, 3, 5))
                if a & ~b & (1 << i) and sub(s, x) and sub(s, y)] == [1]
    return f"signed layers: {count} promised core completions, threshold signs and shared types"


def check_window():
    """Exercise the far-pair and load tests with and without a zero scale."""
    cases = 0
    for n, k in ((6, 3), (7, 3)):
        layer = [s for s in range(1 << n) if s.bit_count() == k]
        gap = n - 2*k
        for labels in ((0, 1, 3, 7, 12), (1, 2, 4, 8, 16, 32), (0, 3, 5, 6, 24)):
            scale = min(gap + s.bit_count() for s in labels if gap or s)
            types = {}
            for j in range(n):
                role = tuple(s >> j & 1 for s in labels)
                if any(role):
                    types[role] = types.get(role, 0) | (1 << j)
            for q in (1, 2, 3):
                for i, s in enumerate(labels):
                    for j, t in enumerate(labels):
                        if 2*q*max((s & ~t).bit_count(), (t & ~s).bit_count()) <= gap + (s & t).bit_count():
                            continue
                        different = sum(v.bit_count() for a, v in types.items() if a[i] != a[j])
                        assert (2*q + 1)*different >= scale
                        cases += 1
                for x, y in product(layer, repeat=2):
                    if x & y not in labels:
                        continue
                    missing = ((1 << n) - 1) ^ (x | y)
                    assert missing.bit_count() == gap + (x & y).bit_count()
                    assert sum((v & missing).bit_count() for v in types.values()) <= missing.bit_count()
                    for v in types.values():
                        strong = sub(v, x & y)
                        zero = not (v & x & y)
                        for j in range(1, 5):
                            a = 12 * (v & x).bit_count() >= (4+j)*v.bit_count()
                            b = 12 * (v & ~y).bit_count() >= (4+j)*v.bit_count()
                            assert (not strong or (a and not b)) and (not zero or not a or b)
    return f"window: {cases} far-pair separation tests; role grids and missing loads"


def check_all_sizes():
    """Exercise every admissible rounding decision, including both equality cases."""
    for words in product(range(8), repeat=4):
        pairs = tuple(zip(words[::2], words[1::2]))
        positives = max((x & ~y).bit_count() for x, y in pairs)
        shift = math.ceil(sum((y & ~x).bit_count() for x, y in pairs) / 2) + 1
        leaves = [(x, y) for x, y in pairs if x.bit_count()+shift > y.bit_count()]
        assert leaves
        for x, y in leaves:
            assert (x ^ y).bit_count() <= 2*positives + shift-1

    # Nonmonotone shortcut: a singleton within truth, four pairs outside it.
    long = (1 << 8)-1
    difficult = (long, 1, 3 << 8, 3 << 10, 3 << 12, 3 << 14)
    cases = [(16, 8, difficult, long, long)]
    for g in range(5):
        for labels in ((0,), (0, 1, 3, 7, 15), (1, 2, 4, 8, 16, 32, 63, 127)):
            for z in labels:
                m = z.bit_count()
                x = (1 << 7)-1
                y = z | (((1 << (7-m))-1) << 7)
                cases.append((14+g, 7, labels, x, y))

    branches = set()
    for n, k, labels, x, y in cases:
        g, z = n-2*k, x & y
        assert (x | y).bit_length() <= n and x.bit_count() == y.bit_count() == k and z in labels
        u = g+z.bit_count()
        limits = sorted({g, *(s.bit_count() for s in labels)} - {0})
        limits = [a for a in limits if a >= g]
        values, shortcuts = [], []
        for limit in limits:
            weights = [max((Fraction(1, s.bit_count()) for s in labels
                            if s.bit_count() >= limit and (s >> i) & 1), default=0)
                       for i in range(n)]

            def mass(word):
                return sum(w for i, w in enumerate(weights) if (word >> i) & 1)

            value, missing = mass(z), mass(~(x | y))
            score = sum(weights) - math.ceil(mass(x)) - mass(y)
            assert score <= missing-value < score+1
            assert limit < z.bit_count() if score > 2 else missing <= value+3
            values.append(value)
            shortcuts.append(score > 2)
        if labels == difficult:
            assert shortcuts == [False, True, False]
        if not limits:
            assert not u
            continue

        def bracket(start, cap):
            lo, hi = start-1, len(limits)
            while hi-lo > 1:
                mid = (lo+hi)//2
                if shortcuts[mid]:
                    lo = mid
                else:
                    hi = mid
            assert hi < len(limits) and max(values[hi:]) <= cap
            if hi:
                assert limits[hi-1] < z.bit_count()
            # Enumerate every possible last trigger under independent ±cap/8 errors.
            threshold = Fraction(3*cap, 8) if cap >= 4 else Fraction(3, 4)
            for last in range(len(limits)-1, hi-2, -1):
                if last >= hi:
                    upper = values[last]+Fraction(cap, 8)
                    if upper < threshold or (cap >= 4 and upper == threshold):
                        continue
                if cap >= 4:
                    bracket(last+1, cap//2)
                else:
                    out = Fraction(limits[last], 2) if last >= hi else g
                    branches.add((last >= hi, bool(out)))
                    assert out <= u <= 4*out
                if last >= hi:
                    lower = values[last]-Fraction(cap, 8)
                    if lower > threshold or (cap < 4 and lower == threshold):
                        break

        bracket(0, 1 << (len(labels)-1).bit_length())
    assert branches == {(True, True), (False, True), (False, False)}
    return f"all sizes: aligned unary leaves, nonmonotone shortcuts and {len(cases)} brackets"


def check_joint_row():
    """Shared rows survive adaptive state choice; scaled differences cross zero."""
    # Each complete table is exceptional in just one row, not one row per state.
    rows = range(7)
    tables = [[[(r == bad) * (j+1) for j in range(3)] for r in rows] for bad in rows]
    for a, b in product(tables, repeat=2):
        def good(table, r):
            return all(abs(table[r][j] - Fraction(j+1, len(rows))) <= 1 for j in range(3))

        common = [r for r in rows if good(a, r) and good(b, r)]
        assert len(common) == (6 if a == b else 5)
        for r in common:
            assert all(a[r][state] == b[r][state] == 0 for state in range(3))

    resets = 0
    for x, y, diff in product((Fraction(i, 4) for i in range(140)), (3, 31), range(-4, 33)):
        total = x+y+Fraction(diff, 4)
        # Bob knows total and y; Alice transmits ceil(x) modulo 16.
        residue = math.ceil(x) % 16
        decoded = total-y-residue
        decoded -= 16*math.floor((decoded+2)/16)
        assert decoded == total-y-math.ceil(x)
        assert decoded <= Fraction(diff, 4) < decoded+1
        resets += 1

    for length in range(1, 9):
        for word in product((0, 1), repeat=length):
            counts = [sum(word[:j]) for j in range(length+1)]
            for a in (8, 16, 17):
                j = max(i for i, c in enumerate(counts) if 16*c <= 6*a)
                assert 16*counts[j] < 7*a
                assert j == length or 16*counts[j+1] > 5*a
    return f"joint row: 49 whole-table pairs, {resets} signed resets and strict endpoints"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    rng = random.Random(20261222)
    start = time.time()
    for fn in (lambda: check_protocol(rng), lambda: check_trivial(rng), check_arithmetic,
               lambda: check_encodings(rng), lambda: check_promise_protocol(rng),
               lambda: check_rectangles(rng), lambda: check_derivative(rng), check_promise_arith,
               check_layers, check_signed_layers, check_window, check_all_sizes, check_joint_row):
        t0 = time.time()
        msg = fn()
        print(f"{msg}  [{time.time() - t0:.1f}s]")
    print(f"all checks passed in {time.time() - start:.1f}s")
