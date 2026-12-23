"""Finite checks for the paper (standard library only; floating point for logs and constants).

Checks, on small exhaustive or seeded random instances:
  * Lemma 5 (interpolation with signed corrections) on six bits with three two-bit blocks whose
    satisfying sets have sizes 3, 3, 1: the corrected weights sum to one and each is supported on
    its own violations, while the uncorrected projected terms do not; the frequency counts; and
    inequality (4.1) for random labels.
  * Lemma 4 (fiber rank bound) and the character submatrix bound.
  * Lemmas 8 and 9 (owner gap, local charge) on random affine covers of four and five bits.
  * Lemma 10 (first hits) over all 4096 affine maps from two to four bits.
  * Lemmas 11 and 12 (projection charge, clock inequality, tails) on coordinate covers.
  * The Sort control: sparsity 4 and 64 on 4 and 16 bits, log2 k = 2(2^d - 1).
  * The numerical constants M_delta of Theorem 1.
  * Theorem 4: the six-bit control (four codimension-3 pieces) where pooled residual counts (8,8,8,8) hide the bad offsets
    that the compatible counts (8,0,8,0) show; Lemma 13 on random histograms; Lemma 15 (error
    signs and retracted tests) on four-bit domains; the hash budget and the constants F_delta.
  * Theorem 4′: the exit width, list parameter and both branches of the single-log absorption.
  * Theorems 5 and 6: Lemma 17 on random tables; Lemma 19 on 3 + 3 bits (two success strips
    determine a table with spectrum in S_X x S_Y; perturbations in the failed rectangle are not
    recovered); the recursion with worst-case updates; the constants of Theorems 5 and 6;
    the width-one equality example on two, four and six bits; Theorem 5″ for all two-bit
    spectra in {-2,-1,0,1,2}^4 and all width-one masks; failure of flattening at width two;
    punctured-cube covers for all intermediate subspace dimensions on two through five bits.
  * Theorem 8: Lemma 22 (energy fiber bound) exactly on random five- and six-bit tables, with its
    equality case (a different signed character on each coset of H'); Lemma 23 (heavy list, its
    size, its mass and the entropy bound); the constants of Theorem 8.
  * Theorem 9: Lemma 24 exactly (top-t and random frequency sets, with the rank of the table of
    f minus its T-part), the tail decay and the entropy bound (floating point, margin 1e-9) on
    random tables with arbitrary X, Y; the constants of Theorem 9; Proposition 2 (padding:
    floor, rank, sparsity, density, entropy) exactly on three and four bits.
None of this is part of a proof.
"""

import itertools
import math
import random
import time
from fractions import Fraction as Q


# ---------------------------------------------------------------- Walsh primitives

def chi(u, x):
    return -1 if bin(u & x).count("1") % 2 else 1


def walsh(table):
    """Unnormalized Walsh transform (exact; entries may be int or Fraction)."""
    a = list(table)
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, 2 * h):
            for j in range(i, i + h):
                x, y = a[j], a[j + h]
                a[j], a[j + h] = x + y, x - y
        h *= 2
    return a


def sp(table):
    return sum(1 for c in walsh(table) if c != 0)


def rank(rows):
    """Exact rank over Q of a list of rows."""
    m = [[Q(v) for v in r] for r in rows]
    if not m:
        return 0
    rk, ncol = 0, len(m[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c] / m[rk][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk


def solve(a, b):
    """Solve a square nonsingular system exactly."""
    n = len(a)
    m = [[Q(v) for v in row] + [Q(bb)] for row, bb in zip(a, b)]
    for c in range(n):
        piv = next(i for i in range(c, n) if m[i][c] != 0)
        m[c], m[piv] = m[piv], m[c]
        for i in range(n):
            if i != c and m[i][c] != 0:
                f = m[i][c] / m[c][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[c])]
    return [m[i][n] / m[i][i] for i in range(n)]


# ---------------------------------------------------------------- Lemma 5: interpolation

def check_interpolation(rng):
    m = 6
    N = 1 << m
    blocks = [(0, 1), (2, 3), (4, 5)]          # bit positions of each block
    sat = [[0, 1, 2], [0, 1, 3], [2]]          # satisfying values E_j (sizes 3, 3, 1)

    def block_val(x, j):
        b0, b1 = blocks[j]
        return ((x >> b0) & 1) | (((x >> b1) & 1) << 1)

    def set_block(x, j, v):
        b0, b1 = blocks[j]
        x &= ~((1 << b0) | (1 << b1))
        return x | ((v & 1) << b0) | (((v >> 1) & 1) << b1)

    # basis B_j: greedily choose block characters whose restrictions to E_j are independent,
    # starting with the constant
    bases = []
    for E in sat:
        chosen = []
        for u in range(4):
            cand = chosen + [u]
            if rank([[chi(v, e) for e in E] for v in cand]) == len(cand):
                chosen = cand
            if len(chosen) == len(E):
                break
        assert chosen[0] == 0 and len(chosen) == len(E)
        bases.append(chosen)

    def interp_block(table, j):
        E, B = sat[j], bases[j]
        out = [Q(0)] * N
        for rest in range(N):
            if block_val(rest, j) != 0:
                continue
            vals = [table[set_block(rest, j, e)] for e in E]
            coef = solve([[chi(u, e) for u in B] for e in E], vals)
            for v in range(4):
                out[set_block(rest, j, v)] = sum(c * chi(u, v) for c, u in zip(coef, B))
        return out

    def P(table):
        for j in range(3):
            table = interp_block(table, j)
        return table

    def mult(table, xi):
        return [t * chi(xi, x) for x, t in enumerate(table)]

    def block_char(xi, j):
        # the part of the character xi on block j, as a full-cube frequency
        b0, b1 = blocks[j]
        return xi & ((1 << b0) | (1 << b1))

    matched_viol = [[int(block_val(x, j) not in sat[j]) for x in range(N)] for j in range(3)]
    rho = [Q(sum(v), N) for v in matched_viol]
    S = sum(rho)

    # a subcover: the matched tests and random width-2 tests until every point is covered
    def random_test():
        while True:
            p1, p2 = rng.randrange(1, N), rng.randrange(1, N)
            if p1 != p2:
                break
        good = rng.sample(range(4), rng.choice([1, 2, 3]))
        return [int((chi(p1, x) < 0) + 2 * (chi(p2, x) < 0) in good) for x in range(N)]

    trials = []
    for trial in range(3):
        cover = [v[:] for v in matched_viol]
        while not all(any(V[x] for V in cover) for x in range(N)):
            cover.append(random_test())
        q = len(cover)
        seen = [0] * N
        a = []
        for V in cover:
            ai = [int(V[x] and not seen[x]) for x in range(N)]
            seen = [s or v for s, v in zip(seen, V)]
            a.append(ai)
        weights = [[Q(0)] * N for _ in cover]
        naive = [Q(0)] * N
        leaks = 0
        for i, V in enumerate(cover):
            Pa = P(a[i])
            assert sp(Pa) <= 3 * 3 * 1
            leaks += any(Pa[x] != 0 and not V[x] for x in range(N))
            first = [V[x] * Pa[x] for x in range(N)]
            naive = [s + f for s, f in zip(naive, first)]
            weights[i] = [w + f for w, f in zip(weights[i], first)]
            Vhat = walsh(V)
            for xi in range(N):
                if Vhat[xi] == 0:
                    continue
                coeff = Q(Vhat[xi], N)
                # telescoping: Q_k applies M P on blocks <= k and P M on blocks > k
                total = [Q(0)] * N
                for k in range(3):
                    def Qk(table, kk):
                        for j in range(3):
                            c = block_char(xi, j)
                            if j < kk:
                                table = mult(interp_block(table, j), c)
                            else:
                                table = interp_block(mult(table, c), j)
                        return table
                    diff = [p - r for p, r in zip(Qk(a[i], k), Qk(a[i], k + 1))]
                    assert all(diff[x] == 0 or matched_viol[k][x] for x in range(N))
                    bound = N
                    for l in range(3):
                        if l != k:
                            bound = bound * len(sat[l]) // 4
                    assert sp(diff) <= bound
                    weights[k] = [w + coeff * dd for w, dd in zip(weights[k], diff)]
                    total = [t + dd for t, dd in zip(total, diff)]
                comm = [p - r for p, r in zip(P(mult(a[i], xi)), mult(P(a[i]), xi))]
                assert total == comm
        total = [sum(w[x] for w in weights) for x in range(N)]
        assert all(t == 1 for t in total)
        for w, V in zip(weights, cover):
            assert all(w[x] == 0 or V[x] for x in range(N))
        mismatches = sum(1 for x in range(N) if naive[x] != 1)
        assert mismatches > 0 and leaks > 0
        # inequality (5.2) for random integer labels (R over all tests, t = 3 matched blocks)
        w_width = 2
        for _ in range(5):
            h = [rng.randint(-2, 2) for _ in range(N)]
            if not any(h):
                continue
            R = max(sp([hh * v for hh, v in zip(h, V)]) for V in cover)
            lhs = sp(h)
            # (5.2): sp(h) <= R q (1 + 2^(w+1) t) 2^(m - S) with S = 5/4, compared in fourth powers
            assert Q(lhs) ** 4 <= (R * q * (1 + 2 ** (w_width + 1) * 3) * N) ** 4 / 2 ** 5
        trials.append((q, mismatches, leaks))
    assert S == Q(5, 4)
    return f"interpolation ok: (subcover size, uncorrected mismatches out of 64, leaking terms) {trials}"


# ---------------------------------------------------------------- Lemma 4: fiber rank

def check_fiber(rng):
    count = strict = 0
    for d in (2, 3, 4):
        N = 1 << d
        for _ in range(40):
            g = [rng.choice([0, 0, 1, -1, 2]) for _ in range(N)]
            T = [v for v in range(N) if rng.random() < 0.5]
            if not T:
                continue
            r = rank([[g[t ^ v] for v in T] for t in range(N)])
            assert len(T) * sp(g) <= N * r
            strict += len(T) * sp(g) < N * r
            S = [u for u in range(N) if rng.random() < 0.5]
            if S:
                rs = rank([[chi(u, v) for v in T] for u in S])
                assert len(S) * len(T) <= N * rs
            count += 1
    return f"fiber rank ok: {count} cases ({strict} strict)"


# ---------------------------------------------------------------- Lemmas 8, 9: affine covers

def span(gens):
    s = {0}
    for g in gens:
        s |= {x ^ g for x in s}
    return s


def check_affine(rng):
    done = 0
    gaps = []
    for n in (4, 5):
        N = 1 << n
        attempts = 0
        target = done + 40
        while attempts < 600 and done < target:
            attempts += 1
            s = rng.randint(1, 4)
            pieces = []
            for _ in range(s):
                H = span(rng.sample(range(1, N), rng.randint(1, n - 1)))
                x0 = rng.randrange(N)
                pieces.append({x0 ^ h for h in H})
            X = set().union(*pieces)
            Y = {y for y in range(N) if rng.random() < 0.7}
            counts = [sum(1 for x in X if (x ^ z) in Y) for z in range(N)]
            if min(counts) == 0:
                continue
            delta = Q(min(counts), N)
            # owners
            seen, own = set(), []
            for C in pieces:
                own.append(C - seen)
                seen |= C
            a = [Q(len(A), N) for A in own]
            kept = [i for i in range(s) if a[i] >= delta / (4 * s)]
            for i in kept:
                assert Q(len(pieces[i]), N) >= delta / (4 * s)
            # tests and the gap
            for z in range(N):
                passing = [i for i in kept
                           if Q(sum(1 for c in pieces[i] if (z ^ c) in Y), N) >= delta * a[i] / 4]
                gsum = sum(a[i] for i in passing)
                assert gsum >= delta / 2
            gaps.append(delta)
            # local charge for a random label
            f = [rng.choice([1, -1]) for _ in range(N)]
            Xl, Yl = sorted(X), sorted(Y)
            r = rank([[f[x ^ y] for y in Yl] for x in Xl])
            for i in kept:
                C = pieces[i]
                Vi = [0] * N
                for z in range(N):
                    if Q(sum(1 for c in C if (z ^ c) in Y), N) >= delta * a[i] / 4:
                        Vi[z] = 1
                        coset = {z ^ c ^ min(C) for c in C}
                        tau = delta * a[i] / 4
                        loc = [f[x] if x in coset else 0 for x in range(N)]
                        assert sp(loc) * tau <= r
                local = sp([f[x] * Vi[x] for x in range(N)])
                assert local * delta * a[i] ** 2 <= 4 * r
                assert local * delta ** 3 <= 64 * s * s * r
            done += 1
    return f"owner gap and local charge ok: {done} affine covers, floors in [{min(gaps)}, {max(gaps)}]"


# ---------------------------------------------------------------- Lemma 10: first hits

def check_first_hits():
    n, l = 4, 2
    N, M = 1 << n, 1 << l
    # four ordered hyperplanes (codimension one) and a default
    pieces = [{x for x in range(N) if chi(u, x) < 0} for u in (3, 5, 9, 1)]
    seen, owners = set(), []
    for C in pieces + [set(range(N))]:
        owners.append(C - seen)
        seen |= C
    hits = [0] * len(owners)
    peak = 0
    bound = sum(math.comb(l, j) for j in range(1 + 1))  # B(l, c) with c = 1
    maps = 0
    for b in range(N):
        for c1 in range(N):
            for c2 in range(N):
                image = [b ^ (c1 if y & 1 else 0) ^ (c2 if y & 2 else 0) for y in range(M)]
                hit = [i for i, A in enumerate(owners) if any(p in A for p in image)]
                distinct_pieces = [i for i in hit if i < len(pieces)]
                assert len(distinct_pieces) <= bound
                peak = max(peak, len(distinct_pieces))
                for i in hit:
                    hits[i] += 1
                maps += 1
    for i, A in enumerate(owners):
        ai = Q(len(A), N)
        if ai > 0:
            assert Q(hits[i], maps) >= M * ai / (1 + (M - 1) * ai)
    return f"first hits ok: {maps} affine maps, at most {peak} distinct hit pieces (bound {bound})"


# ---------------------------------------------------------------- Lemma 12, (E3): coordinate cubes

def check_coordinate(rng):
    done = 0
    clock_cases = 0
    for _ in range(300):
        if done >= 25:
            break
        n = 5
        N = 1 << n
        s = rng.randint(2, 4)
        cubes = []
        for _ in range(s):
            J = rng.sample(range(n), rng.randint(1, 2))
            vals = {j: rng.randint(0, 1) for j in J}
            cubes.append(vals)

        def member(x, vals):
            return all(((x >> j) & 1) == v for j, v in vals.items())

        X = {x for x in range(N) if any(member(x, c) for c in cubes)}
        Y = {y for y in range(N) if rng.random() < 0.75}
        counts = [sum(1 for x in X if (x ^ z) in Y) for z in range(N)]
        if min(counts) == 0:
            continue
        delta = Q(min(counts), N)
        B = max(sum(member(x, c) for c in cubes) for x in range(N))
        own, seen = [], set()
        for c in cubes:
            A = {x for x in range(N) if member(x, c)} - seen
            own.append(A)
            seen |= A
        a = [Q(len(A), N) for A in own]
        load = [sum(a[i] for i, c in enumerate(cubes) if j in c) for j in range(n)]
        f = [rng.choice([1, -1]) for _ in range(N)]
        Xl, Yl = sorted(X), sorted(Y)
        r = rank([[f[x ^ y] for y in Yl] for x in Xl])
        spec = [u for u, c in enumerate(walsh(f)) if c != 0]
        # projection charge: every I with load at most delta/2
        for mask in range(N):
            I = [j for j in range(n) if mask >> j & 1]
            if sum(load[j] for j in I) > delta / 2:
                continue
            proj = {u & mask for u in spec}
            assert 2 * r >= delta * len(proj)
        # clock inequality, tails and (E3) with D = 1
        live = [i for i in range(s) if a[i] > 0]
        D = 1
        light = [j for j in range(n) if load[j] * s <= D]
        mcount = {i: sum(1 for j in cubes[i] if j in light) for i in live}
        lhs = sum(a[i] ** 2 * 2 ** mcount[i] / (a[i] + Q(mcount[i] * D, s)) for i in live)
        assert lhs <= B
        heavy = [j for j in range(n) if j not in light]
        exact = Q(0)
        for assign in itertools.product([0, 1], repeat=len(heavy)):
            hv = dict(zip(heavy, assign))
            alive = [i for i in live if all(hv.get(j, v) == v for j, v in cubes[i].items())]

            def conflict(i, k):
                return any(j in cubes[k] and cubes[k][j] != v and j in light
                           for j, v in cubes[i].items())

            # weighted Caro-Wei sum and the independence number
            cw = sum(a[i] / (a[i] + sum(a[k] for k in alive if k != i and conflict(i, k)))
                     for i in alive)
            alpha = 0
            for size in range(len(alive), 0, -1):
                if any(all(not conflict(i, k) for i, k in itertools.combinations(sub, 2))
                       for sub in itertools.combinations(alive, size)):
                    alpha = size
                    break
            assert cw <= alpha <= B
            exact += cw / 2 ** len(heavy)
        assert lhs <= exact <= B
        clock_cases += 1
        for t in range(1, n + 1):
            tail = sum(a[i] for i in live if mcount[i] >= t)
            assert tail ** 2 * 2 ** t <= B * (1 + t * D)
        lstar = math.ceil(2 * math.log2(3 * B * D)) + 6
        assert sum(a[i] * mcount[i] for i in live) <= lstar
        done += 1
    return f"coordinate cubes ok: {done} covers, {clock_cases} clock inequalities checked exactly"


# ---------------------------------------------------------------- Sort control

def sort_bit(x4):
    b = [(x4 >> i) & 1 for i in range(4)]
    return int(b[0] >= b[1] >= b[2] >= b[3] or b[0] <= b[1] <= b[2] <= b[3])


def check_sort():
    base = [(-1) ** sort_bit(x) for x in range(16)]
    co = walsh(base)
    supp = {u: co[u] for u in range(16) if co[u]}
    assert supp == {3: -8, 6: -8, 12: -8, 9: 8}      # {1,2},{2,3},{3,4} -> -1/2; {1,4} -> +1/2
    # second iterate on 16 bits: Sort applied to four disjoint 4-bit blocks
    t2 = []
    for x in range(1 << 16):
        inner = [sort_bit((x >> (4 * i)) & 15) for i in range(4)]
        t2.append((-1) ** sort_bit(sum(b << i for i, b in enumerate(inner))))
    co2 = walsh(t2)
    nz = [c for c in co2 if c]
    assert len(nz) == 64 and len({abs(c) for c in nz}) == 1
    ks = [4, 64]
    for dd, k in zip((1, 2), ks):
        assert math.log2(k) == 2 * (2 ** dd - 1)
    k = 1
    for dd in range(1, 8):
        k = 4 * k * k
        assert k == 4 ** (2 ** dd - 1) and math.log2(k) < 2 * math.sqrt(4 ** dd)
    return "Sort control ok: sparsity 4 on 4 bits and 64 on 16 bits (equal magnitudes), log2 k = 2(2^d - 1)"


# ---------------------------------------------------------------- constants

def constants():
    out = []
    for delta in (1.0, 0.5, 0.25, 0.1):
        d = math.log2(1 / delta)
        A = (18 + 5 * d) * 24 * math.log(4 / delta) / delta
        U = A * (3 + d) ** 2
        Mc = 2 * U * (5 + math.log2(U))
        assert A >= 1 and U >= 1
        out.append(f"M_{delta} = {Mc:.3g}")
    return "constants: " + ", ".join(out)


# ---------------------------------------------------------------- Theorem 4: compatible counts

def check_compatible_counts():
    """Six-bit control: pooled residual counts hide the bad offsets that compatible counts show."""
    n = 6
    N = 1 << n
    # four codimension-3 pieces {x0 = 0, (x2, x3) = c}, normal space K = span(e0, e2, e3)
    pieces = [{x for x in range(N) if x & 1 == 0 and (x >> 2) & 3 == c} for c in range(4)]
    assert all(len(P) == N // 8 for P in pieces)
    rows = sorted(set().union(*pieces))
    assert rows == [x for x in range(N) if x % 2 == 0]
    cols = [y for y in range(N) if chi(5, y) == 1]              # bits 0 and 2 have even parity
    label = [int(z & 18 == 18) for z in range(N)]               # bits 1 and 4 both set
    r = rank([[label[x ^ y] for y in cols] for x in rows])
    floor = min(sum(1 for y in cols if (z ^ y) in set(rows)) for z in range(N))
    assert (sp(label), r, floor) == (4, 4, 16)
    # W = span(e0, e1), U = K ∩ W = span(e0); residual answers are bits 2, 3 of the column.
    # For a sum z with z0 = 0 and a piece (x0 = 0), the compatible event is y0 = (z + x)_0 = 0.
    pooled = [sum(1 for y in cols if (y >> 2) & 3 == a) for a in range(4)]
    local = [sum(1 for y in cols if (y >> 2) & 3 == a and y % 2 == 0) for a in range(4)]
    assert pooled == [8, 8, 8, 8] and local == [8, 0, 8, 0]

    def two_pow_kl(counts):          # 2^(a * D(counts/a || uniform)) as an exact fraction
        a, q = sum(counts), len(counts)
        num = 1
        for c in counts:
            if c:
                num *= (q * c) ** c
        return Q(num, a ** a)
    assert two_pow_kl(pooled) == 1 and two_pow_kl(local) == 2 ** 16
    return "compatible counts ok: floor 16, rank 4, pooled (8,8,8,8) has divergence 0, compatible (8,0,8,0) has 1 bit per column"


def check_bad_atoms(rng):
    """Lemma 13 in integer form: 2^(a D) >= 2^(a B / (5 q)), raised to the power 5q."""
    tested = 0
    for q in (2, 4, 8, 16):
        for _ in range(400):
            counts = [rng.choice([0, 0, 1, 2, 3, 5, 8, 13]) for _ in range(q)]
            a = sum(counts)
            if a == 0:
                continue
            bad = sum(1 for c in counts if 2 * q * c <= a)
            num, den = 1, a ** a
            for c in counts:
                if c:
                    num *= (q * c) ** c
            assert num ** (5 * q) >= den ** (5 * q) * 2 ** (a * bad)
            tested += 1
    return f"bad-atom divergence bound ok: {tested} histograms"


def check_retraction(rng):
    """Lemma 15 on four-bit domains: error signs, retracted tests, and the erased label."""
    n = 4
    N = 1 << n
    cases = erased = 0
    for _ in range(300):
        h = [rng.choice([0, 0, 1, -1, 2]) for _ in range(N)]
        if not any(h):
            continue
        # selected test: zero exactly on an affine system of w equations l_j(x) = d_j
        w = rng.randint(1, 2)
        eqs = [(rng.randrange(1, N), rng.randint(0, 1)) for _ in range(w)]

        def sat(x):
            return all((bin(l & x).count("1") + dd) % 2 == 0 for l, dd in eqs)
        if not any(sat(x) for x in range(N)):
            continue
        T = [0 if sat(x) else 1 for x in range(N)]
        # another retained test of two parity bits
        f1, f2 = rng.randrange(1, N), rng.randrange(1, N)
        good = set(rng.sample(range(4), rng.randint(1, 3)))
        T2 = [int(((chi(f1, x) < 0) + 2 * (chi(f2, x) < 0)) in good) for x in range(N)]
        M = max(sp([a * b for a, b in zip(h, T)]), sp([a * b for a, b in zip(h, T2)]), 1)
        errs = [[(-1) ** ((bin(l & x).count("1") + dd) % 2) for x in range(N)] for l, dd in eqs]
        for e in errs:                                   # (C5)
            assert [a * (1 - b) for a, b in zip(h, e)] == [a * t * (1 - b) for a, t, b in zip(h, T, e)]
            assert sp([a * (1 - b) for a, b in zip(h, e)]) <= 2 * M
        # independent equations and the retraction Q onto their solution set
        basis = []
        for l, dd in eqs:
            if rank([[(v >> i) & 1 for i in range(n)] for v, _ in basis + [(l, dd)]]) > len(basis):
                basis.append((l, dd))
        sols = [x for x in range(N) if sat(x)]
        # affine coordinates: y_j = l_j(x) + d_j for basis rows, completed by unit vectors
        lin = [v for v, _ in basis]
        for i in range(n):
            if rank([[(v >> b) & 1 for b in range(n)] for v in lin + [1 << i]]) > len(lin):
                lin.append(1 << i)
        consts = [dd for _, dd in basis] + [0] * (n - len(basis))
        coords = {x: tuple((bin(v & x).count("1") + c) % 2 for v, c in zip(lin, consts)) for x in range(N)}
        inverse = {y: x for x, y in coords.items()}
        Qmap = [inverse[tuple(0 if j < len(basis) else coords[x][j] for j in range(n))] for x in range(N)]
        assert all(Qmap[x] in sols for x in range(N))
        T2Q = [T2[Qmap[x]] for x in range(N)]
        lhs = sp([a * b for a, b in zip(h, T2Q)])
        assert lhs <= (1 + 2 ** (2 + 1) * len(basis)) * M         # (C6) with width 2
        hQ = [h[Qmap[x]] for x in range(N)]
        erased += sp(hQ) < sp(h)
        cases += 1
    return f"retraction ok: {cases} cases; retracting the label instead loses sparsity in {erased} of them"


def strong_constants():
    out = []
    for delta in (1.0, 0.5, 0.25):
        ld = math.log2(1 / delta)
        gamma = delta / 2
        d0 = 4 + ld
        c0 = 3 * d0 + 7 + 2 * ld
        Dd = 10240 * (1 + ld) / delta ** 2
        Bd = 2 ** 18 * (1 + math.log2(Dd)) + 1
        H = 24 * math.log(2 / gamma) / gamma * (c0 + 2 * Bd + 14 + math.log2(1 / gamma))
        F = max(8, d0, (338 * H) ** 4, 2 * H * Bd ** 2, H * Bd ** 2 * (1 + 338 * Bd))
        C = 2 ** 18 * Bd / gamma * (c0 + 10 + math.log2(1 / gamma) + 2 * Bd)
        Fprime = max(8, d0, (338 * C) ** 2, 339 * C)
        out.append(f"F_{delta} = {F:.2e}, F'_{delta} = {Fprime:.2e}")

        # Use the full Lemma 16 allowance and the rounded Theorem 5 list size.
        # Work in log units, including at L just below and above the absorption threshold.
        threshold = (338 * C) ** 2
        for L in (8, 256, threshold / 2, 2 * threshold):
            for s in (1, L, L ** 2):
                R = math.log2(2 * s)  # r = 1
                if math.ceil(math.log2(8 * s / delta)) > L:
                    assert L <= d0 * R
                    continue
                g = math.log2(2 + s / L)
                p = math.log2(2 * L)
                b = math.ceil(2 ** 18 * math.log2(2 + Dd * s / L))
                assert b <= Bd * g and g <= 2 * R
                log_M = c0 * R + 6 * p ** 2
                P = 10 + log_M + math.log2(1 / gamma) + b
                list_limit = 2 * 1024 * b * math.ceil(64 * P / gamma)
                assert list_limit <= C * g * (R + p ** 2)
                if g > L ** 0.25:
                    assert p ** 2 <= 338 * R
                    assert C * g * (R + p ** 2) <= Fprime * g * R
                elif L >= threshold:
                    assert C * g * p ** 2 <= L / 2
                    assert 2 * C * g * R <= Fprime * g * R
                else:
                    assert L <= Fprime * g * R
    # hash budget at the extreme J = 1 and the dyadic weights
    J = 1
    b = math.ceil(2 ** 18 * J)
    assert 12 * (10 + 4 * J + 4 * math.log2(b)) / b < 1 / 32
    assert sum(Q(c + 2 * (j + 1), 2 ** j) for j in range(60) for c in [3]) <= 2 * 3 + 8
    return "Theorems 4 and 4′ constants: " + ", ".join(out)


# ---------------------------------------------------------------- Theorems 5, 6: the list argument

def check_lists(rng):
    """Lemma 17 on random tables; Lemma 19 with Lemma 17 on X x Y = F_2^3 x F_2^3 (two success
    strips determine a table with spectrum in S_X x S_Y, and a perturbation inside the failed
    rectangle is not recovered); the recursion and the constants of Theorems 5 and 6."""
    # Theorem 5′: summing over y should keep precisely the frequencies with v_i = b.
    for n in (1, 2, 3):
        size = 1 << n
        label = [chi(x, y) for y in range(size) for x in range(size)]
        coeff = walsh(label)
        assert coeff == [size * chi(u, v) for v in range(size) for u in range(size)]
        for i, b in itertools.product(range(n), range(2)):
            product = [a if (z >> i) & 1 == b else 0 for z, a in enumerate(label)]
            expected = [a if (z >> (n + i)) & 1 == b else 0 for z, a in enumerate(coeff)]
            assert walsh(product) == expected
            assert 2 * sp(product) == sp(label)
    # Lemma 17: sp(g) * |{g != 0}| >= 2^m
    unc = 0
    for m in (3, 4, 5):
        N = 1 << m
        for _ in range(150):
            S = rng.sample(range(N), rng.randint(1, 4))
            c = [0] * N
            for u in S:
                c[u] = rng.choice([1, -1, 2, -3])
            g = [sum(c[u] * chi(u, x) for u in range(N)) for x in range(N)]
            if any(g):
                assert sp(g) * sum(1 for v in g if v != 0) >= N
                unc += 1
    # Lemma 19 with Lemma 17: 3 + 3 bits
    nX = nY = 8
    comp = 0
    for _ in range(150):
        SX = rng.sample(range(nX), rng.randint(1, 3))
        SY = rng.sample(range(nY), rng.randint(1, 3))
        # failed sets with |S_X| p_X < 1 and |S_Y| p_Y < 1
        FX = set(rng.sample(range(nX), rng.randint(0, (nX - 1) // len(SX))))
        FY = set(rng.sample(range(nY), rng.randint(0, (nY - 1) // len(SY))))
        GX = [x for x in range(nX) if x not in FX]
        GY = [y for y in range(nY) if y not in FY]
        coef = {(a, b): rng.choice([1, -1, 2]) for a in SX for b in SY}
        g0 = [[sum(v * chi(a, x) * chi(b, y) for (a, b), v in coef.items()) for y in range(nY)]
              for x in range(nX)]
        g = [row[:] for row in g0]
        for x in FX:                      # perturb inside the failed rectangle only
            for y in FY:
                g[x][y] += rng.choice([0, 1, -2])
        # injectivity of the restrictions (Lemma 17)
        assert rank([[chi(a, x) for a in SX] for x in GX]) == len(SX)
        assert rank([[chi(b, y) for b in SY] for y in GY]) == len(SY)
        # the completion map: least squares on G_X (a linear left inverse of the restriction)
        A = [[chi(a, x) for a in SX] for x in GX]
        AtA = [[sum(A[i][p] * A[i][q] for i in range(len(GX))) for q in range(len(SX))]
               for p in range(len(SX))]
        f0 = [[0] * nY for _ in range(nX)]
        for y in range(nY):
            v = [g[x][y] for x in GX]
            cy = solve(AtA, [sum(A[i][p] * v[i] for i in range(len(GX))) for p in range(len(SX))])
            for x in range(nX):
                f0[x][y] = sum(cy[p] * chi(a, x) for p, a in enumerate(SX))
        assert f0 == [[Q(v) for v in row] for row in g0]          # strips determine the table
        for x in range(nX):
            for y in range(nY):
                if x in GX or y in GY:
                    assert f0[x][y] == g[x][y]                     # agreement on the strips
        D = [g[x][y] - g0[x][y] for x in range(nX) for y in range(nY)]
        if any(D):                                                 # Lemma 17 on the discrepancy
            assert sp(D) * sum(1 for v in D if v) >= nX * nY
        # agreement on G_X x G_Y alone determines the table
        assert rank([[chi(a, x) * chi(b, y) for a in SX for b in SY] for x in GX for y in GY]) \
            == len(SX) * len(SY)
        comp += 1
    # the recursion of Theorem 5 with the worst-case updates l' = 3l/4, d' = 128 d^2 / l
    runs = 0
    for ratio_ad in (1.0, 2.0, 32.0, 1e3, 1e6):
        for slack in (1.0, 1.5, 10.0):
            a = 20.0
            d = a * ratio_ad
            l = 1024 * d * slack
            if l <= 2 * a:
                continue
            steps = 0
            while d > a:
                d, l, a = 128 * d * d / l, 3 * l / 4, 4 * a
                assert l >= 1024 * d * (1 - 1e-12) and l > 2 * a
                steps += 1
            assert a + d <= 2 * a < l                                  # the terminal contradiction
            runs += 1
    # constants
    for P10 in range(0, 400):
        P = 10 + P10 / 4
        assert 65 * P <= 2 ** P and 65 * P * 2 ** (P - 10) <= 2 ** (2 * P)
    assert 1024 * 65 == 66560 < 2 ** 17
    assert all(16 - 224 * a <= -128 * a for a in (1, 2, 5, 10))
    worst = -math.inf
    for it in range(2000):
        s = rng.randint(1, 10 ** 6)
        delta = rng.choice([1.0, 0.5, 0.1, 0.01]) * rng.random() + 1e-9
        delta = min(delta, 1.0)
        r = rng.randint(1, 10 ** 9)
        if it < 20:                       # the tight corner s = 1, delta = 1: P = 8 w0 + log r
            s, delta = 1, 1.0
        w = math.ceil(math.log2(8 * s / delta))
        M = 2 ** w * r / (delta ** 2 / (128 * s))
        P = 10 + math.log2(M / (delta / 2)) + w
        assert P <= 8 * w + math.log2(r) + 1e-9
        worst = max(worst, P - 8 * w - math.log2(r))
    return (f"list argument ok: Lemma 17 on {unc} tables, completion on {comp} strip pairs, "
            f"{runs} recursion runs, Theorem 6 parameter (max P - 8w - log r = {worst:.2f})")


def check_width_one():
    """Exact normalized spectra, including cancellations, zeros and both constant masks."""
    points = range(4)
    masks = [[int(chi(a, x) == sign) for x in points]
             for a in points for sign in (1, -1)]
    # Nonuniform law, with a zero-weight test and nonconstant pointwise coverage.
    weights = [2, 1, 0, 3, 1, 4, 3, 2]
    floor = min(sum(w * mask[x] for w, mask in zip(weights, masks)) for x in points)
    assert floor > 0
    for spectrum in itertools.product(range(-2, 3), repeat=4):
        label = walsh(spectrum)
        signs = [(c > 0) - (c < 0) for c in spectrum]
        flat = walsh(signs)
        support = sum(c != 0 for c in spectrum)
        assert sum(x * x for x in flat) == 4 * support
        total = 0
        for w, mask in zip(weights, masks):
            original = walsh([x * v for x, v in zip(label, mask)])
            shifted = walsh([x * v for x, v in zip(flat, mask)])
            assert all(abs(b) <= 4 and (a or not b) for a, b in zip(original, shifted))
            count = sum(c != 0 for c in original)
            assert sum(x * x * v for x, v in zip(flat, mask)) <= 4 * count
            total += w * count
        assert floor * support <= total

    # The two-bit point mask at zero kills the original, not its flattening.
    label = walsh([3, -1, -1, -1])
    flat = walsh([1, -1, -1, -1])
    assert sp([label[0], 0, 0, 0]) == 0 and sp([flat[0], 0, 0, 0]) == 4
    return "width one ok: 625 spectra × 8 masks, weighted cover and width-two obstruction"


def check_peeling():
    """Cover by dependent parities, including uneven and complete coverage."""
    points = range(32)
    masks = [[int(chi(u, x) == a or chi(v, x) == b) for x in points]
             for u, v, a, b in [(1, 2, 1, -1), (3, 1, 1, 1), (2, 3, -1, -1)]]
    masks.append([int(chi(1, x) == -1) for x in points])
    for family in (masks, [[1]*32], masks+[[1]*32]):
        gamma = min(Q(sum(col), len(family)) for col in zip(*family))
        assert gamma > 0
        for h in ([1+x % 7 for x in points], [int(x > 0) for x in points],
                  [chi(7, x) + chi(13, x) for x in points]):
            energy = lambda f: sum(y*y for y in f)
            terms = max(sp([a*b for a, b in zip(h, mask)]) for mask in family)
            squares = sorted((y*y for y in walsh(h)), reverse=True)
            total = sum(squares)
            residual = list(h)
            for t in range(5):
                budget = terms*(4**t-1)//3
                assert energy(residual) <= (1-gamma)**t * energy(h)
                assert sp([x-y for x, y in zip(h, residual)]) <= budget
                assert sum(squares[budget:]) <= (1-gamma)**t * total
                selected = max(family, key=lambda m: sum(b*a*a for b, a in zip(m, residual)))
                residual = [a*(1-b) for a, b in zip(residual, selected)]
            q = 1-gamma
            ent = lambda ps: -sum(p*math.log2(p) for p in ps if p)
            assert ent([Q(s, total) for s in squares]) <= math.log2(terms)+(ent([q, gamma])+2*q)/gamma + 1e-10
    return "peeling: dependent masks, exact tails and complete coverage"


def check_gluing():
    """Reconstruct pair lifts from three restrictions at a common translated origin."""
    seen = set()
    for spec in itertools.product((-1, 0, 1), repeat=8):
        def push(a, bit):
            return {x: a[x] + a[x | bit] for x in range(8)
                    if not x & bit and a[x] + a[x | bit]}

        first, second, third = (push(spec, b) for b in (1, 2, 4))
        lift = [0] * 8
        for coset in (0, 4):
            left = [x for x in first if x & 4 == coset]
            right = [x for x in second if x & 4 == coset]
            if len(left) == len(right) == 1:
                x, y = left[0], right[0]
                assert first[x] == second[y]
                lift[x | y] = first[x]
        good = int(len(first) == len(second) == len(third) == 1)
        after = push([a-b for a, b in zip(spec, lift)], 4)
        assert len(after) <= len(third) + sum(v != 0 for v in lift) - 2*good
        if good:
            assert not after
        if not (first or second or third) and any(spec):
            assert all(spec)
        seen.add((good, bool(any(lift))))
    assert seen == {(0, False), (0, True), (1, True)}
    return "gluing: all 6561 spectra on three independent blocks, including cancellation"


def check_punctured_covers():
    """Enumerate subspaces, not ordered bases, for each law in the punctured-cube family."""
    cases = 0
    for w in range(2, 6):
        n = 1 << w
        label = [int(x != 0) for x in range(n)]
        assert walsh(label) == [n - 1] + [-1] * (n - 1)
        spaces = {frozenset({0})}
        for j in range(1, w):
            spaces = {space.union(x ^ y for y in space)
                      for space in spaces for x in range(1, n) if x not in space}
            hits = [0] * n
            for space in spaces:
                assert len(space) == 1 << j
                mask = [int(x == 0 or x not in space) for x in range(n)]
                hits = [k + v for k, v in zip(hits, mask)]
                spectrum = walsh([v * h for v, h in zip(mask, label)])
                orthogonal = {a for a in range(n) if all(chi(a, x) == 1 for x in space)}
                assert {a for a, c in enumerate(spectrum) if c} == orthogonal
                assert len(orthogonal) == 1 << (w - j)
            gap = Q(n - (1 << j), n - 1)
            assert hits[0] == len(spaces)
            assert all(Q(k, len(spaces)) == gap for k in hits[1:])
            assert gap > Q(1, 2) and gap * n > (1 << (w - j))
            cases += 1
    return f"punctured cubes ok: {cases} uniform subspace laws on two through five bits"


# ---------------------------------------------------------------- Theorem 8: energy and heavy lists

def check_spectral_entropy(rng):
    """Lemma 22 (energy fiber bound, exact) incl. its equality case, Lemma 23 (heavy list), and
    the constants of Theorem 8."""
    def par(x):
        return bin(x).count("1") & 1

    cases = tight = planted = 0
    min_slack_B = math.inf
    for trial in range(72):
        n = 6 if trial % 3 else 5
        N = 1 << n
        u = 1 + trial % 3
        while True:                                   # independent normal space K' of dim u
            basis = [rng.randrange(1, N) for _ in range(u)]
            if len(span(basis)) == 1 << u:
                break
        K = span(basis)
        Hp = [h for h in range(N) if all(par(b & h) == 0 for b in basis)]
        fib = [sum(par(b & y) << j for j, b in enumerate(basis)) for y in range(N)]
        rep = [min(xi ^ kk for kk in K) for xi in range(N)]
        reps = sorted(set(rep))
        x0 = rng.randrange(N)
        mode = trial % 4
        if mode == 0:                                 # random sign label
            f = [rng.choice([-1, 1]) for _ in range(N)]
        elif mode == 1:                               # equality case: a signed character with a
            cl = rng.sample(reps, 1 << u)             # distinct class on each coset x0 + F_b
            sg = [rng.choice([-1, 1]) for _ in range(1 << u)]
            f = [sg[fib[z ^ x0]] * chi(cl[fib[z ^ x0]], z) for z in range(N)]
        elif mode == 2:                               # a character with a few flips
            c0 = rng.randrange(N)
            f = [chi(c0, z) * (-1 if rng.random() < 0.1 else 1) for z in range(N)]
        else:                                         # bent-like quadratic sign
            m = n // 2
            f = [1 - 2 * par((z & ((1 << m) - 1)) & (z >> m)) for z in range(N)]
        ymode = trial % 3
        if mode == 1 or ymode == 1:                   # Y' a union of whole fibers
            pick = [rng.random() < 0.5 for _ in range(1 << u)]
            pick[rng.randrange(1 << u)] = True
            Yp = [y for y in range(N) if pick[fib[y]]]
        elif ymode == 0:
            Yp = [y for y in range(N) if rng.random() < rng.choice([0.2, 0.5, 0.8])]
        else:                                         # slivers plus one whole fiber
            b0 = rng.randrange(1 << u)
            Yp = [y for y in range(N) if fib[y] == b0 or rng.random() < 0.05]
        if not Yp:
            continue
        r = rank([[f[x0 ^ h ^ y] for y in Yp] for h in Hp])
        fh = [Q(c, N) for c in walsh(f)]
        q = {c: sum(fh[xi] ** 2 for xi in range(N) if rep[xi] == c) for c in reps}
        members = {c: [xi for xi in range(N) if rep[xi] == c] for c in reps}

        def psi(c, z):
            return sum(fh[xi] * chi(xi, z) for xi in members[c])

        pb = []
        for b in range(1 << u):
            ys = [y for y in range(N) if fib[y] == b]
            row = {c: psi(c, x0 ^ ys[0]) ** 2 for c in reps}
            for y in ys[1:3]:                         # constant on the fiber
                assert all(psi(c, x0 ^ y) ** 2 == row[c] for c in reps)
            assert sum(row.values()) == 1             # sign label: unit energy per fiber
            pb.append(row)
        for c in reps:                                # q is the fiber average of p_b
            assert q[c] == sum(pb[b][c] for b in range(1 << u)) / (1 << u)
        yb = [Q(sum(1 for y in Yp if fib[y] == b), N) for b in range(1 << u)]
        energy = sum(yb[b] * pb[b][c] / q[c] for b in range(1 << u) for c in reps if q[c] > 0)
        assert energy <= r                            # Lemma 22
        tight += energy == r
        if mode == 1:
            assert energy == r                        # equality case
            planted += 1
        # Lemma 23
        beta = Q(len(Yp), N)
        light = sum(1 for b in range(1 << u) if yb[b] < beta / (2 << u))
        eps = Q(light, 1 << u)
        p = [c * c for c in fh]
        k = sum(1 for c in p if c != 0)
        Hp_ = -sum(float(c) * math.log2(float(c)) for c in p if c != 0)
        for eta in (Q(1, 2), Q(1, 5), Q(1, 20)):
            th = eta * beta / (2 * r)
            Lam = [c for c in reps if q[c] >= th]
            assert len(Lam) <= 1 / th
            assert sum(q[c] for c in Lam) >= 1 - eps - eta
            bound = 1 + u + math.log2(2 * r / float(eta * beta)) + float(eps + eta) * math.log2(k)
            assert Hp_ <= bound + 1e-9
            min_slack_B = min(min_slack_B, bound - Hp_)
        cases += 1
    # constants of Theorem 8
    xmax = 1 / (math.e * math.log(2))                 # max of beta log2(1/beta)
    assert xmax <= 0.5308 and all(b * math.log2(1 / b) <= 0.5308 for b in (i / 1000 for i in range(1, 1001)))
    Kc = 40 / 3 * 0.5308
    assert Kc <= 7.08 and 64 * Kc <= 453 and 2 * 1.92 + Kc / 1.92 ** 2 <= 5.76
    assert 3 * Kc ** (1 / 3) <= 5.76 + 1e-12
    return (f"entropy lemmas ok: Lemma 22 on {cases} tables ({tight} tight, {planted} planted "
            f"equality cases), Lemma 23 (min entropy slack {min_slack_B:.2f}), Theorem 8 constants")


# ---------------------------------------------------------------- Theorem 9, Proposition 2

def check_tail_entropy(rng):
    """Lemma 24 (exact), the tail decay and Theorem 9 on random restricted tables with arbitrary
    X, Y; Proposition 2 (padding) exactly on three and four bits; the constants of Theorem 9."""
    def table_rank(g, X, Y):
        return rank([[g[x ^ y] for y in Y] for x in X])

    def rand_rows(n):
        N = 1 << n
        if rng.random() < 0.5:                       # a union of random affine pieces
            X = set()
            for _ in range(rng.randint(1, 3)):
                H = span([rng.randrange(N) for _ in range(n - rng.randint(0, 2))])
                x0 = rng.randrange(N)
                X |= {x0 ^ h for h in H}
            return sorted(X)
        return [x for x in range(N) if rng.random() < 0.6]   # an arbitrary set

    def rand_label(n):
        N = 1 << n
        kind = rng.randrange(4)
        if kind == 0:                                # real
            return [rng.randint(-3, 3) for _ in range(N)]
        if kind == 1:                                # sign
            return [rng.choice((-1, 1)) for _ in range(N)]
        if kind == 2:                                # low entropy: chi_u (1 - 2 1_D)
            u, D = rng.randrange(N), {rng.randrange(N) for _ in range(rng.randint(1, 3))}
            return [chi(u, z) * (-1 if z in D else 1) for z in range(N)]
        f = [0] * N                                  # sparse real
        for _ in range(rng.randint(1, 4)):
            u, c = rng.randrange(N), rng.randint(1, 3)
            for z in range(N):
                f[z] += c * chi(u, z)
        return f

    cases = tails = tight = 0
    min_slack = float("inf")
    while cases < 60:
        n = rng.choice((4, 5))
        N = 1 << n
        X = rand_rows(n)
        Y = [y for y in range(N) if rng.random() < rng.choice((0.5, 0.8, 1.0))]
        Ys = set(Y)
        rep = [sum(1 for x in X if x ^ z in Ys) for z in range(N)]
        if not X or min(rep) == 0:
            continue
        f = rand_label(n)
        if not any(f):
            continue
        rmin, r = min(rep), table_rank(f, X, Y)      # delta = rmin / N
        W = walsh(f)                                 # W = N f^
        order = sorted(range(N), key=lambda u: -W[u] * W[u])
        sq = [W[u] * W[u] for u in order]
        tot = sum(sq)
        # Lemma 24 for the top-t sets (exact): (r + t) N max >= rmin * tail
        for t in range(N):
            tail = sum(sq[t:])
            if tail == 0:
                break
            assert (r + t) * N * sq[t] >= rmin * tail
            tight += (r + t) * N * sq[t] == rmin * tail
            tails += 1
        # and for random sets T, with the rank of g = f - (T-part) checked directly
        for _ in range(2):
            T = set(rng.sample(range(N), rng.randint(1, N // 2)))
            rest = [W[u] * W[u] for u in range(N) if u not in T]
            if sum(rest) == 0:
                continue
            assert (r + len(T)) * N * max(rest) >= rmin * sum(rest)
            g = [sum(Q(W[u], N) * chi(u, z) for u in range(N) if u not in T) for z in range(N)]
            assert table_rank(g, X, Y) <= r + len(T)
            tails += 1
        # tail decay and Theorem 9 (floating point, margin 1e-9)
        delta = rmin / N
        for t in range(N):
            assert sum(sq[t:]) / tot <= (r / (r + t)) ** delta + 1e-12
        p = [v / tot for v in sq if v]
        H = -sum(x * math.log2(x) for x in p)
        mu = 1 / (1 - 2 ** (-delta))
        bound = math.log2(r) + mu - 1 + math.log2(math.e * (mu + 1))
        assert H <= bound + 1e-9 and bound <= math.log2(r) + 3 / delta + 2
        min_slack = min(min_slack, bound - H)
        cases += 1
    # constants: mu - 1 + log2(e(mu+1)) <= 3/delta + 2 on a grid, and the value at delta = 1
    for i in range(1, 1001):
        dl = i / 1000
        mu = 1 / (1 - 2 ** (-dl))
        assert mu - 1 <= 1 / (dl * math.log(2)) + 1e-12
        assert mu - 1 + math.log2(math.e * (mu + 1)) <= 3 / dl + 2
    assert 1 + math.log2(3 * math.e) < 4.03
    # Proposition 2 (padding), exact
    pads = 0
    while pads < 12:
        n, b = rng.choice((3, 4)), rng.choice((1, 2, 3))
        N, B = 1 << n, 1 << b
        X = rand_rows(n)
        Y = [y for y in range(N) if rng.random() < 0.8]
        Ys = set(Y)
        rep = [sum(1 for x in X if x ^ z in Ys) for z in range(N)]
        if not X or min(rep) == 0:
            continue
        f = [rng.choice((-1, 1)) for _ in range(N)] if rng.random() < 0.5 else rand_label(n)
        if any(v not in (-1, 1) for v in f):
            continue
        r, k = table_rank(f, X, Y), sp(f)
        D = {z * B for z in range(N) if f[z] == -1}           # (z, w) encoded as z * 2^b + w
        fp = [-1 if zz in D else 1 for zz in range(N * B)]
        Xp = [x * B + a for x in X for a in range(B)]
        Yp = [y * B + c for y in Y for c in range(B)]
        Yps = set(Yp)
        assert min(sum(1 for x in Xp if x ^ z in Yps) for z in range(N * B)) == min(rep) * B
        assert table_rank(fp, Xp, Yp) <= (r + 1) * B
        ind = [1 if zz in D else 0 for zz in range(N * B)]
        assert sp(ind) == sp([(1 - v) // 2 for v in f]) * B
        kp = sp(fp)
        assert (k - 1) * B - 1 <= kp <= (k + 1) * B + 1
        mu = Q(len(D), N * B)
        assert mu <= Q(1, B)
        if b == 3 and kp > 1:
            Wp = walsh(fp)
            totp = sum(c * c for c in Wp)
            Hp = -sum((c * c / totp) * math.log2(c * c / totp) for c in Wp if c)
            m4 = 4 * float(mu)
            h4 = -m4 * math.log2(m4) - (1 - m4) * math.log2(1 - m4) if m4 > 0 else 0.0
            assert Hp <= h4 + m4 * math.log2(kp) + 1e-9
        pads += 1
    return (f"tail and entropy ok: Lemma 24 on {tails} sets ({tight} tight) in {cases} tables, "
            f"Theorem 9 (min slack {min_slack:.2f}), constants, Proposition 2 on {pads} paddings")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    rng = random.Random(20261222)
    start = time.time()
    for fn in (lambda: check_interpolation(rng), lambda: check_fiber(rng),
               lambda: check_affine(rng), check_first_hits, lambda: check_coordinate(rng),
               check_sort, constants, check_compatible_counts, lambda: check_bad_atoms(rng),
               lambda: check_retraction(rng), strong_constants, lambda: check_lists(rng), check_width_one,
               check_punctured_covers, check_gluing, check_peeling, lambda: check_spectral_entropy(rng),
               lambda: check_tail_entropy(rng)):
        t0 = time.time()
        msg = fn()
        print(f"{msg}  [{time.time() - t0:.1f}s]")
    print(f"all checks passed in {time.time() - start:.1f}s")
