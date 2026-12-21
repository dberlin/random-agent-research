"""Small exact values for the Pfaffian part of main.tex (Sections 8 and 9).

Run:  python -I Pfaffian.py         (standard library only; deterministic; a few seconds)
      python -I Pfaffian.py --n10   (adds the exhaustive n = 10 values; several minutes)

Notation as in main.tex.  n is even, vertices 0..n-1, the variables are the edges (a, b),
a < b.  For sets G, H of edges (coordinate planes) and a shift Z, the coefficient matrix of
Pf_n(Z + A(u) + B(v)) across u | v is, after row and column scalings, the matrix with rows the
vertex sets I having a perfect matching in G, columns the vertex sets J having a perfect matching
in H, and entry  eps(I, J) * Pf(Z restricted to the complement W of I and J)  when I and J are
disjoint (zero otherwise), where eps(I, J) is the sign of the shuffle of the sorted lists I, J,
W.  We evaluate its rank modulo two primes at a pseudo-random shift Z (fixed seed).  Each value
is a lower bound for R in that characteristic and equals R(G, H) unless Z lies on a proper
Zariski-closed set.

Reported, for n = 4, 6, 8:
  * the row order (cuts after j variables, j = 0..N): maximum over row boundaries and over all
    cuts;
  * the minimum of R over all pairs of shifted graphs with |G| = h, |H| = N - h, and with
    |G| = |H| = h;
  * the least value over nested systems (U_j increasing, V_j decreasing, all j) of the maximum
    over j of R (bottleneck dynamic program over chains of shifted graphs);
and for n = 10 the row-order ranks (and, with the option --n10, which takes much longer,
the exhaustive quantities above).
"""
import random
import sys
import time
from math import comb

PRIMES = (2305843009213693951, 2147483647)  # 2^61 - 1 and 2^31 - 1


def edges(n):
    return [(a, b) for a in range(n) for b in range(a + 1, n)]


def shifted_graphs(n):
    """All shifted graphs (closed under decreasing either endpoint) on 0..n-1."""
    out = []

    def rec(a, prev, cur):
        out.append(frozenset(cur))
        if a >= n - 1:
            return
        hi = n if prev is None else prev
        for f in range(a + 2, hi + 1):
            rec(a + 1, f, cur + [(a, b) for b in range(a + 1, f)])

    rec(0, None, [])
    return out


def bits(m):
    return [i for i in range(m.bit_length()) if m >> i & 1]


def inv(X, Y):
    return sum(1 for x in X for y in Y if x > y)


def pf_table(n, z, p):
    """Pf of Z restricted to W for every even vertex set W (bitmask), Pfaffian signs."""
    T = {0: 1}
    for size in range(2, n + 1, 2):
        for W in range(1 << n):
            if bin(W).count('1') != size:
                continue
            vs = bits(W)
            a = vs[0]
            s = 0
            for k in range(1, len(vs)):
                b = vs[k]
                term = z[(a, b)] * T[W & ~(1 << a) & ~(1 << b)]
                s += term if k % 2 == 1 else -term
            T[W] = s % p
    return T


def matchable_sets(n, G):
    """Vertex sets (bitmasks) with a perfect matching inside the edge set G."""
    memo = {0: True}

    def ok(W):
        if W in memo:
            return memo[W]
        vs = bits(W)
        a = vs[0]
        r = any((a, b) in G and ok(W & ~(1 << a) & ~(1 << b)) for b in vs[1:])
        memo[W] = r
        return r

    return [W for W in range(1 << n) if bin(W).count('1') % 2 == 0 and ok(W)]


def rank_mod(rows, p):
    rows = [r[:] for r in rows if any(r)]
    rank = 0
    ncols = len(rows[0]) if rows else 0
    for c in range(ncols):
        piv = next((i for i in range(rank, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        iv = pow(rows[rank][c], p - 2, p)
        pr = [x * iv % p for x in rows[rank]]
        rows[rank] = pr
        for i in range(rank + 1, len(rows)):
            f = rows[i][c]
            if f:
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], pr)]
        rank += 1
    return rank


class Field:
    def __init__(self, n, p, seed):
        self.n, self.p = n, p
        rnd = random.Random(seed)
        z = {e: rnd.randrange(p) for e in edges(n)}
        self.pf = pf_table(n, z, p)
        self.full = (1 << n) - 1
        self.cache = {}

    def matchable(self, G):
        key = G
        if key not in self.cache:
            self.cache[key] = matchable_sets(self.n, G)
        return self.cache[key]

    def R(self, G, H):
        p, full = self.p, self.full
        rows_I = self.matchable(G)
        cols_J = self.matchable(H)
        mat = []
        for I in rows_I:
            bi = bits(I)
            row = []
            for J in cols_J:
                if I & J:
                    row.append(0)
                    continue
                W = full & ~I & ~J
                bj, bw = bits(J), bits(W)
                s = inv(bi, bj) + inv(bi, bw) + inv(bj, bw)
                v = self.pf[W]
                row.append(v if s % 2 == 0 else (-v) % p)
            mat.append(row)
        return rank_mod(mat, p) if mat and cols_J else 0


def boundaries(n):
    """Numbers of variables after complete rows of the row order."""
    out, j = [0], 0
    for a in range(n - 1):
        j += n - 1 - a
        out.append(j)
    return out


def D(n, k):
    return sum(comb(n - k, t) for t in range(0, k + 1) if (t - k) % 2 == 0)


def row_order(F, n, all_cuts=True):
    E = edges(n)
    N = len(E)
    js = range(N + 1) if all_cuts else boundaries(n)
    return {j: F.R(frozenset(E[:j]), frozenset(E[j:])) for j in js}


def exhaustive(F, n):
    S = shifted_graphs(n)
    N = n * (n - 1) // 2
    byk = {}
    for G in S:
        byk.setdefault(len(G), []).append(G)
    R = {}
    for j in range(N + 1):
        for G in byk.get(j, []):
            for H in byk.get(N - j, []):
                R[(G, H)] = F.R(G, H)
    h = N // 2
    m_half = min(v for (G, H), v in R.items() if len(G) == h)
    if N - h == h:
        m_hh = m_half
    else:
        m_hh = min(F.R(G, H) for G in byk[h] for H in byk[h])
    # nested systems: U_0 ⊂ U_1 ⊂ ... increasing, V_0 ⊃ V_1 ⊃ ... decreasing, all j
    cur = {k: v for k, v in R.items() if len(k[0]) == 0}
    for j in range(1, N + 1):
        nxt = {}
        for (G, H), v in R.items():
            if len(G) != j:
                continue
            best = None
            for (G0, H0), b in cur.items():
                if G0 <= G and H0 >= H and (best is None or b < best):
                    best = b
            if best is not None:
                nxt[(G, H)] = max(best, v)
        cur = nxt
    flag = min(cur.values())
    return len(S), len(R), m_half, m_hh, flag


def main():
    t0 = time.time()
    print("n  field  shifted_graphs  pairs  rowmax_boundary  rowmax_all  min(h,N-h)  min(h,h)"
          "  flag_minmax  max_k_D_k")
    for n in (4, 6, 8):
        res = []
        for p in PRIMES:
            F = Field(n, p, 1000 + n)
            ro = row_order(F, n)
            bmax = max(ro[j] for j in boundaries(n))
            amax = max(ro.values())
            for k, j in enumerate(boundaries(n)):
                assert ro[j] == D(n, k), (n, p, k, ro[j], D(n, k))
            ng, npairs, mh, mhh, fl = exhaustive(F, n)
            res.append((bmax, amax, mh, mhh, fl))
            print(f"{n}  {p}  {ng}  {npairs}  {bmax}  {amax}  {mh}  {mhh}  {fl}  "
                  f"{max(D(n, k) for k in range(n))}", flush=True)
        assert res[0] == res[1]
    n = 10
    F = Field(n, PRIMES[0], 1010)
    ro = row_order(F, n)
    vals = [ro[j] for j in boundaries(n)]
    for k, v in enumerate(vals):
        assert v == D(n, k), (k, v, D(n, k))
    print(f"10  {PRIMES[0]}  row-order ranks at row boundaries: {vals}; "
          f"max at boundaries {max(vals)}; max over all cuts {max(ro.values())}", flush=True)
    if "--n10" in sys.argv:
        ng, npairs, mh, mhh, fl = exhaustive(F, n)
        print(f"10  {PRIMES[0]}  {ng}  {npairs}  min(h,N-h) {mh}  min(h,h) {mhh}  "
              f"flag_minmax {fl}", flush=True)
    print(f"All checks passed in {time.time() - t0:.0f} s.")


if __name__ == "__main__":
    main()
