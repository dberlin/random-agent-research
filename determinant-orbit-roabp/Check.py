"""Finite checks for "The determinant in the affine orbit of read-once oblivious
algebraic branching programs" (main.tex).  Standard library only, deterministic.

Run:  python -I -B Check.py        (about a minute)

Checked here (none of it is used in a proof):

 1. Section 3: the coefficient rank of det(S + T) across S | T is binom(2r, r) for
    r = 1, ..., 4, over Q and over GF(2), by direct expansion.
 2. Section 3: the example d = 2, U = V = row one: rank 0 at Z = 0, rank 2 at Z = E_22.
 3. Section 3: the compression lemma.  The extremal space (first r-1 rows or columns)
    never compresses onto M_r, and random spaces one dimension larger do (mod a
    large prime, random X, Y); the F_2 family E_11, E_12, E_11 + E_12 has no
    common witness over F_2.
 4. Section 4: the row-order program computes det_d (d <= 6, random points mod p and
    exhaustively over GF(2) for d <= 3) and its widths are binom(d+1, i).
 5. Section 5: every cell of the band lies in every north-west diagram of area d*t
    (exhaustive for d <= 10 and all admissible t).
 6. Section 5: the exact count B_t by a dynamic program, validated against brute
    force for t <= 10; the table of B_t, of the elementary bound binom(2r, r) and of
    the upper bound; the crossovers.
 7. Section 6: for every pair of north-west diagrams of area floor(d^2/2), d <= 5,
    the coefficient rank of det(Z + A + B) at Z = I computed by direct expansion
    agrees with the block formula used by FerrersMin.py, and with the rank at a
    random Z mod p.  For d <= 6 the exact minimum at Z = I over Q and over GF(2),
    and the list of minimising pairs.
"""

import random
import sys
import time
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, isqrt, log2

P = (1 << 61) - 1
RNG = random.Random(20261221)


# ------------------------------------------------------------------ linear algebra

def rank_mod(rows, p):
    """Rank over GF(p) of a list of sparse rows (dicts label -> int)."""
    pivots = {}
    for source in rows:
        row = {k: v % p for k, v in source.items() if v % p}
        while row:
            k = min(row)
            if k not in pivots:
                inv = pow(row[k], -1, p)
                pivots[k] = {j: v * inv % p for j, v in row.items()}
                break
            s = row[k]
            for j, v in pivots[k].items():
                w = (row.get(j, 0) - s * v) % p
                if w:
                    row[j] = w
                else:
                    row.pop(j, None)
    return len(pivots)


def rank_q(rows):
    """Exact rank over Q of a list of sparse rows (dicts label -> int or Fraction)."""
    pivots = {}
    for source in rows:
        row = {k: Fraction(v) for k, v in source.items() if v}
        while row:
            k = min(row)
            if k not in pivots:
                inv = 1 / row[k]
                pivots[k] = {j: v * inv for j, v in row.items()}
                break
            s = row[k]
            for j, v in pivots[k].items():
                w = row.get(j, 0) - s * v
                if w:
                    row[j] = w
                else:
                    row.pop(j, None)
    return len(pivots)


def sign(perm):
    s = 1
    seen = [False] * len(perm)
    for i in range(len(perm)):
        if not seen[i]:
            j, length = i, 0
            while not seen[j]:
                seen[j] = True
                j = perm[j]
                length += 1
            if length % 2 == 0:
                s = -s
    return s


def det_mod(m, p):
    m = [row[:] for row in m]
    n = len(m)
    det = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c] % p), None)
        if piv is None:
            return 0
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            det = -det
        det = det * m[c][c] % p
        inv = pow(m[c][c], -1, p)
        for r in range(c + 1, n):
            f = m[r][c] * inv % p
            if f:
                for k in range(c, n):
                    m[r][k] = (m[r][k] - f * m[c][k]) % p
    return det % p


# ------------------------------------------------------- formal coefficient matrices

PERMS = {}


def perms(d):
    if d not in PERMS:
        PERMS[d] = [(q, sign(q)) for q in permutations(range(d))]
    return PERMS[d]


def coeff_rows(d, cells_u, cells_v, z):
    """Coefficient matrix of det(Z + A + B) with A, B in coordinate bases of the
    cell sets cells_u, cells_v (independent variables, also on common cells).
    Returns rows indexed by a-monomials: dict b-monomial -> integer coefficient."""
    cu, cv = set(cells_u), set(cells_v)
    table = {}
    for q, s in perms(d):
        choices = []
        for i in range(d):
            c = (i, q[i])
            opts = []
            if z[i][q[i]]:
                opts.append(('z', z[i][q[i]]))
            if c in cu:
                opts.append(('a', 1))
            if c in cv:
                opts.append(('b', 1))
            if not opts:
                break
            choices.append(opts)
        else:
            for pick in product(*choices):
                coef = s
                am, bm = [], []
                for i, (kind, val) in enumerate(pick):
                    if kind == 'z':
                        coef *= val
                    elif kind == 'a':
                        am.append((i, q[i]))
                    else:
                        bm.append((i, q[i]))
                key = (tuple(am), tuple(bm))
                table[key] = table.get(key, 0) + coef
    rows = {}
    for (am, bm), v in table.items():
        if v:
            rows.setdefault(am, {})[bm] = v
    return list(rows.values())


# ------------------------------------------------------------------- section 3

def check_sum_det():
    print("1. rank of det(S+T) across S|T (direct expansion):")
    for r in range(1, 5):
        cells = [(i, j) for i in range(r) for j in range(r)]
        zero = [[0] * r for _ in range(r)]
        rows = coeff_rows(r, cells, cells, zero)
        rq = rank_q(rows)
        r2 = rank_mod(rows, 2)
        assert rq == r2 == comb(2 * r, r)
        print(f"   r = {r}: rank over Q = {rq}, over GF(2) = {r2}, binom(2r,r) = {comb(2 * r, r)}")


def check_translation_example():
    row1 = [(0, 0), (0, 1)]
    at0 = rank_q(coeff_rows(2, row1, row1, [[0, 0], [0, 0]]))
    at22 = rank_q(coeff_rows(2, row1, row1, [[0, 0], [0, 1]]))
    assert (at0, at22) == (0, 2)
    print(f"2. d = 2, U = V = row one: rank {at0} at Z = 0, rank {at22} at Z = E_22")


def compression_rank(basis, x, y, p):
    """dim of Y U X for U spanned by basis (list of d x d integer matrices)."""
    d, r = len(x), len(x[0])
    rows = []
    for m in basis:
        ym = [[sum(y[a][k] * m[k][l] for k in range(d)) % p for l in range(d)] for a in range(r)]
        ymx = {(a, b): sum(ym[a][l] * x[l][b] for l in range(d)) % p
               for a in range(r) for b in range(r)}
        rows.append(ymx)
    return rank_mod(rows, p)


def unit(d, i, j):
    m = [[0] * d for _ in range(d)]
    m[i][j] = 1
    return m


def check_compression():
    print("3. compression lemma:")
    for d in range(2, 6):
        for r in range(1, d + 1):
            thr = (r - 1) * (2 * d - r + 1)
            extremal = [unit(d, i, j) for i in range(d) for j in range(d) if i < r - 1 or j < r - 1]
            assert len(extremal) == thr
            worst = 0
            for _ in range(3):
                x = [[RNG.randrange(P) for _ in range(r)] for _ in range(d)]
                y = [[RNG.randrange(P) for _ in range(d)] for _ in range(r)]
                worst = max(worst, compression_rank(extremal, x, y, P))
            assert worst < r * r
            if thr + 1 <= d * d:
                for _ in range(3):
                    basis = [[[RNG.randrange(P) for _ in range(d)] for _ in range(d)]
                             for _ in range(thr + 1)]
                    x = [[RNG.randrange(P) for _ in range(r)] for _ in range(d)]
                    y = [[RNG.randrange(P) for _ in range(d)] for _ in range(r)]
                    assert compression_rank(basis, x, y, P) == r * r
    print("   d = 2..5, all r: extremal space of dimension (r-1)(2d-r+1) never compresses;"
          " random spaces of one more dimension compress (mod 2^61-1)")
    fam = [unit(2, 0, 0), unit(2, 0, 1), [[1, 1], [0, 0]]]
    ok = 0
    for x0, x1, y0, y1 in product(range(2), repeat=4):
        if all(compression_rank([m], [[x0], [x1]], [[y0, y1]], 2) == 1 for m in fam):
            ok += 1
    assert ok == 0
    print("   over F_2, d = 2, r = 1: no X, Y in F_2 compress all of E_11, E_12, E_11+E_12")


# ------------------------------------------------------------------- section 4

def row_program(d, x, p):
    """Evaluate the row-order program of Section 4 at the matrix x mod p, layer by
    layer; return (value, list of state dimensions)."""
    subsets = {k: [frozenset(c) for c in combinations(range(d), k)] for k in range(d + 1)}
    state = {frozenset(): 1}
    dims = [1]
    for i in range(d):
        a = state
        b = {T: 0 for T in subsets[i + 1]}
        for j in range(d):
            for S, val in a.items():
                if j not in S and val:
                    sgn = -1 if sum(1 for s in S if s > j) % 2 else 1
                    T = S | {j}
                    b[T] = (b[T] + sgn * x[i][j] * val) % p
            dims.append(len(a) + len(b))
        state = b
        dims.append(len(b))
    return state[frozenset(range(d))] % p, dims


def check_row_program():
    print("4. row-order program:")
    for d in range(2, 7):
        widths = None
        for _ in range(20):
            x = [[RNG.randrange(P) for _ in range(d)] for _ in range(d)]
            val, dims = row_program(d, x, P)
            assert val == det_mod(x, P)
            widths = dims
        assert max(widths) == comb(d + 1, (d + 1) // 2)
        print(f"   d = {d}: agrees with det at 20 random points; max width {max(widths)}"
              f" = binom({d + 1},{(d + 1) // 2})")
    for d in (2, 3):
        for bits in product(range(2), repeat=d * d):
            x = [list(bits[i * d:(i + 1) * d]) for i in range(d)]
            assert row_program(d, x, 2)[0] == det_mod(x, 2)
    print("   d = 2, 3: agrees with det on all of GF(2)^(d x d)")


# ------------------------------------------------------------------- section 5

def diagrams(d, area, cap=None):
    """North-west Ferrers diagrams in a d x d box with the given area (row lengths)."""
    cap = d if cap is None else cap
    if d == 0:
        if area == 0:
            yield ()
        return
    for w in range(min(cap, area), -1, -1):
        if w * d < area:
            break
        for tail in diagrams(d - 1, area - w, w):
            yield (w, *tail)


def band(t):
    """Cells (i, j) of [t]^2, one-based, with 8|i-j| <= min(i, t+1-i)."""
    return [(i, j) for i in range(1, t + 1) for j in range(1, t + 1)
            if 8 * abs(i - j) <= min(i, t + 1 - i)]


def allowed(t):
    """Cells (i, j) of [t]^2 (reversed columns) forced in every diagram by Section 5."""
    return [(i, j) for i in range(1, t + 1) for j in range(1, t + 1)
            if i <= j or 8 * (i - j) <= min(i, t + 1 - i)]


def check_band_inclusion():
    count = 0
    for d in range(2, 11):
        for t in range(1, d // 2 + 1):
            if d > 4 * (t + 1):
                continue
            cells = allowed(t)
            for rows in diagrams(d, d * t):
                for i, j in cells:
                    ell = t + 1 - j          # actual column, one-based
                    assert rows[i - 1] >= ell, (d, t, rows, i, j)
                count += 1
    print(f"5. forced cells (i <= j or the band) lie in all {count} north-west diagrams of"
          " area d*t, d <= 10, 1 <= t <= d/2, d <= 4(t+1)")


def band_ok(i, j, t):
    return 8 * abs(i - j) <= min(i, t + 1 - i)


def bt_brute(t):
    total = 0
    for a in range(1 << t):
        ones_a = [i + 1 for i in range(t) if a >> i & 1]
        zeros_a = [i + 1 for i in range(t) if not a >> i & 1]
        for b in range(1 << t):
            ones_b = [i + 1 for i in range(t) if b >> i & 1]
            if len(ones_a) != len(ones_b):
                continue
            zeros_b = [i + 1 for i in range(t) if not b >> i & 1]
            if all(band_ok(i, j, t) for i, j in zip(ones_a, ones_b)) and \
               all(band_ok(i, j, t) for i, j in zip(zeros_a, zeros_b)):
                total += 1
    return total


def bt_dp(t):
    """B_t: ordered mask pairs (I, J) with sorted matchings of ones and of zeros in the
    band.  State: pending unmatched positions of the leading mask, for ones and zeros,
    tagged by which mask leads."""
    def can_wait_first(i, p):      # pending first-mask item at i, now at position p
        return 8 * (p - i) <= min(i, t + 1 - i)

    def can_wait_second(j, p):     # pending second-mask item at j: some i >= p works
        return any(8 * (i - j) <= min(i, t + 1 - i) for i in range(p, t + 1))

    def push(queue, who, pos):
        """Add an item of mask `who` (0 first, 1 second) at pos; return new queue or None."""
        front, items = queue
        if not items or front == who:
            return (who, items + (pos,))
        partner = items[0]
        i, j = (pos, partner) if who == 0 else (partner, pos)
        if not band_ok(i, j, t):
            return None
        rest = items[1:]
        return (front if rest else None, rest)

    states = {((None, ()), (None, ())): 1}
    for p in range(1, t + 1):
        nxt = {}
        for (q1, q0), cnt in states.items():
            for x, y in product(range(2), repeat=2):
                a, b = q1, q0
                a, b = (push(a, 0, p), b) if x else (a, push(b, 0, p))
                if a is None or b is None:
                    continue
                a, b = (push(a, 1, p), b) if y else (a, push(b, 1, p))
                if a is None or b is None:
                    continue
                good = True
                for front, items in (a, b):
                    for k in items:
                        if front == 0 and not can_wait_first(k, p + 1) and p < t:
                            good = False
                        if front == 1 and not can_wait_second(k, p + 1):
                            good = False
                if good:
                    key = (a, b)
                    nxt[key] = nxt.get(key, 0) + cnt
        states = nxt
    return states.get(((None, ()), (None, ())), 0)


def elementary_r(d):
    h = d * d // 2
    r = max(j for j in range(1, d + 1) if (j - 1) * (2 * d - j + 1) < h)
    assert r == d - isqrt((d * d + 1) // 2)
    return r


def check_counts():
    for t in range(1, 11):
        assert bt_dp(t) == bt_brute(t), t
    print("6. B_t dynamic program agrees with brute force for t <= 10")
    B = {t: bt_dp(t) for t in range(1, 49)}
    assert all(B[t] == 2 ** t for t in range(1, 16)) and B[16] > 2 ** 16
    assert all(B[t] >= 2 ** t and B[t] <= comb(2 * t, t) for t in B)
    print("   B_t = 2^t exactly for t <= 15; 2^t <= B_t <= binom(2t,t) for t <= 48")
    print()
    print("     t           B_t   log2 B_t   log2 binom(2t,t)")
    for t in list(range(1, 21)) + list(range(24, 49, 4)):
        print(f"   {t:3d} {B[t]:>13d} {log2(B[t]):10.2f} {log2(comb(2 * t, t)):12.2f}")
    print()
    print("     d    r  binom(2r,r)   B_floor(d/2)   upper binom(d+1,floor((d+1)/2))")
    wins = {}
    for d in range(2, 97):
        r = elementary_r(d)
        e, b, u = comb(2 * r, r), B[d // 2], comb(d + 1, (d + 1) // 2)
        assert max(e, b) <= u
        wins[d] = b > e
        if d <= 24 or d % 8 == 0 or d in (31, 33, 35, 37, 39, 41):
            print(f"   {d:3d} {r:4d} {e:12d} {b:14d} {u:22d}")
    first = min(d for d in wins if all(wins[s] for s in range(d, 97)))
    some = sorted(d for d in wins if wins[d] and d < first)
    print(f"   exact B_floor(d/2) > binom(2r,r) for every d with {first} <= d <= 96;"
          f" below {first} only for d in {some}")
    # The closed form c 4^t / sqrt(t), c = 4^(-8192)/12, against binom(2r, r).
    def closed_beats(d):
        t, r = d // 2, elementary_r(d)
        if t <= 8192:
            return False
        lhs = 4 ** (t - 8192)              # closed form > e  <=>  lhs^2 > 144 t e^2
        return lhs * lhs > 144 * t * comb(2 * r, r) ** 2
    # For d < 16386 the closed form is below 1.  Scan a window around the crossover.
    window = range(38500, 41501)
    flags = [closed_beats(d) for d in window]
    first_true = window[flags.index(True)]
    last_false = window[len(flags) - 1 - flags[::-1].index(False)]
    assert not flags[0] and flags[-1]
    print(f"   closed form 4^(-8192) 4^t/(12 sqrt t) exceeds binom(2r,r) first at d = {first_true},"
          f" for every d >= {last_false + 1} in [38500, 41500]")


# ------------------------------------------------------------------- section 6

def nw_cells(rows):
    return [(i, j) for i, w in enumerate(rows) for j in range(w)]


def matching_exists(rows, R, C):
    """Ferrers board rows: perfect matching from row set R to column set C?"""
    R = sorted(R, key=lambda i: rows[i])     # shortest rows first
    C = sorted(C)
    return all(c < rows[i] for i, c in zip(R, C))


def block_rank(left, right, d, field):
    """Rank at Z = I by the block formula (Section 6), over Q ('q') or GF(2) ('2')."""
    total = 0
    blocks_l, blocks_r = {}, {}
    for rows, store in ((left, blocks_l), (right, blocks_r)):
        for k in range(d + 1):
            for R in combinations(range(d), k):
                for C in combinations(range(d), k):
                    if matching_exists(rows, R, C):
                        Rs, Cs = set(R), set(C)
                        key = (frozenset(Rs - Cs), frozenset(Cs - Rs))
                        store.setdefault(key, []).append(frozenset(Rs & Cs))
    for (pp, qq), Is in blocks_l.items():
        Js = blocks_r.get((qq, pp))
        if not Js:
            continue
        rows = [{J: 1 for J in Js if not (I & J)} for I in Is]
        total += rank_q(rows) if field == 'q' else rank_mod(rows, 2)
    return total


def check_nw_pairs():
    print("7. north-west pairs of area floor(d^2/2):")
    for d in range(2, 6):
        h = d * d // 2
        shapes = list(diagrams(d, h))
        eye = [[int(i == j) for j in range(d)] for i in range(d)]
        n = 0
        for s1, s2 in combinations_with_replacement(shapes, 2):
            rows = coeff_rows(d, nw_cells(s1), nw_cells(s2), eye)
            direct_q = rank_q(rows)
            direct_2 = rank_mod(rows, 2)
            assert direct_q == block_rank(s1, s2, d, 'q')
            assert direct_2 == block_rank(s1, s2, d, '2')
            z = [[RNG.randrange(P) for _ in range(d)] for _ in range(d)]
            generic = rank_mod(coeff_rows(d, nw_cells(s1), nw_cells(s2), z), P)
            assert generic == direct_q, (s1, s2, generic, direct_q)
            n += 1
        print(f"   d = {d}: {n} unordered pairs; direct expansion at Z = I equals the block"
              " formula over Q and GF(2), and equals the rank at a random Z mod 2^61-1")
    for d in range(2, 7):
        h = d * d // 2
        shapes = list(diagrams(d, h))
        for field in ('q', '2'):
            ranks = {}
            for s1, s2 in combinations_with_replacement(shapes, 2):
                ranks[s1, s2] = block_rank(s1, s2, d, field)
            m = min(ranks.values())
            arg = sorted(k for k, v in ranks.items() if v == m)
            name = 'Q' if field == 'q' else 'GF(2)'
            print(f"   d = {d}, {name}: {len(shapes)} diagrams, minimum {m} at Z = I, attained by"
                  f" {len(arg)} unordered pair(s): " + "; ".join(f"{a} {b}" for a, b in arg))


def main():
    start = time.time()
    check_sum_det()
    check_translation_example()
    check_compression()
    check_row_program()
    check_band_inclusion()
    check_counts()
    check_nw_pairs()
    print()
    print(f"All checks passed in {time.time() - start:.0f} s.")


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
