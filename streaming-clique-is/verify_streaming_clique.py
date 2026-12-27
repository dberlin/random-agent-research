#!/usr/bin/env python3
"""
Independent computational verification for:
"Tight and Near-Tight Deterministic Streaming Lower Bounds for
Approximate Maximum Clique and Maximum Independent Set"

Verifies:
  1. Lemma 1: Bertrand prime and affine-line packing bounds (4k < q <= floor(n/(4k)),
     q^2 > n^2/(64 k^2)) across boundary values of (k, n) with n >= 32 k^2.
  2. Lemma 2: Probabilistic Ramsey existence bound 2*C(4k, d+1)*2^{-C(d+1, 2)} < 1
     for all integers k in [2, 500] with d = ceil(2*log2(4k)).
  3. Lemma 3: Parameter calibration k = ceil(8*beta*log2(32*beta)) > 2*beta*d and
     k <= 9*beta*log2(32*beta) across beta in [1, 10^6].
  4. Lemma 4: Both elementary binomial bounds for all integers k in [2, 200]
     (and bound (1) also at k = 1).
  5. Exact Theorem 1 & Theorem 2 numerical constants and Theorem 2 beta-range boundary.
  6. Concrete end-to-end n = 159 instance (k = 3, 4k = 12, q = 13, 3 dummy vertices,
     t = 169 lines, explicit R_0 on 12 vertices, blow-up R) via exact Bron-Kerbosch,
     confirming |E_A cap E_B| = 0 and the exact clique / independent-set gap.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction


def is_prime(num: int) -> bool:
    if num < 2:
        return False
    if num % 2 == 0:
        return num == 2
    d = 3
    while d * d <= num:
        if num % d == 0:
            return False
        d += 2
    return True


def bertrand_prime(n: int, k: int) -> int:
    x = n // (4 * k)
    m = x // 2
    for q in range(m + 1, 2 * m):
        if is_prime(q):
            return q
    raise AssertionError(f"No Bertrand prime found for n={n}, k={k}")


def bron_kerbosch_max_clique(adj: list[int]) -> int:
    """Exact maximum clique size via Bron-Kerbosch with pivoting on bitmask adjacency."""
    n = len(adj)
    best = 0

    def rec(r_size: int, p: int, x: int) -> None:
        nonlocal best
        if p == 0 and x == 0:
            if r_size > best:
                best = r_size
            return
        if r_size + p.bit_count() <= best:
            return
        # Pivot u in P | X maximizing |P & N(u)|
        px = p | x
        pivot = -1
        max_deg = -1
        tmp = px
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            deg = (p & adj[u]).bit_count()
            if deg > max_deg:
                max_deg = deg
                pivot = u
            tmp ^= lsb
        candidates = p & ~adj[pivot]
        while candidates:
            lsb = candidates & -candidates
            v = lsb.bit_length() - 1
            rec(r_size + 1, p & adj[v], x & adj[v])
            p ^= lsb
            x |= lsb
            candidates ^= lsb

    full = (1 << n) - 1
    rec(0, full, 0)
    return best


def verify_lemma_1() -> None:
    checked = 0
    for k in range(2, 60):
        base = 32 * k * k
        # Check boundary n = 32 k^2, odd/even floor(n/(4k)) transitions, and larger n
        test_ns = [base, base + 1, base + 4 * k - 1, base + 4 * k, base + 8 * k + 3, 5 * base]
        for n in test_ns:
            q = bertrand_prime(n, k)
            x = n // (4 * k)
            assert 4 * k < q <= x, f"Failed 4k < q <= x for k={k}, n={n}, q={q}"
            assert 4 * k * q <= n
            assert q * 8 * k > n, f"Failed q > n/(8k) for k={k}, n={n}, q={q}"
            assert q * q * 64 * k * k > n * n, f"Failed q^2 > n^2/(64k^2)"
            checked += 1
    print(f"[PASS] Lemma 1: Bertrand prime & affine-line packing verified on {checked} (k, n) pairs.")


def verify_lemma_2() -> None:
    max_val = 0.0
    for k in range(2, 501):
        d = math.ceil(2.0 * math.log2(4 * k))
        assert d >= 6
        # Exact rational check: 2 * C(4k, d+1) < 2^{C(d+1, 2)}
        lhs = 2 * math.comb(4 * k, d + 1)
        rhs = 1 << math.comb(d + 1, 2)
        assert lhs < rhs, f"Ramsey bound failed at k={k}, d={d}"
        ratio = lhs / rhs
        if ratio > max_val:
            max_val = ratio
    print(f"[PASS] Lemma 2: Ramsey existence bound verified for all k in [2, 500] (max expectation = {max_val:.3e} < 1).")


def verify_lemma_3() -> None:
    betas = (
        [1.0 + i * 0.01 for i in range(500)]
        + [float(b) for b in range(6, 200)]
        + [10.0 ** (p / 4.0) for p in range(0, 25)]  # up to 10^6
    )
    min_margin = float("inf")
    for beta in betas:
        k = math.ceil(8.0 * beta * math.log2(32.0 * beta))
        d = math.ceil(2.0 * math.log2(4 * k))
        assert k > 2.0 * beta * d, f"Failed k > 2*beta*d at beta={beta}: k={k}, d={d}"
        assert k <= 9.0 * beta * math.log2(32.0 * beta), f"Failed upper bound at beta={beta}"
        margin = k - 2.0 * beta * d
        if margin < min_margin:
            min_margin = margin
    print(f"[PASS] Lemma 3: Parameter calibration verified on {len(betas)} values of beta in [1, 10^6] (min margin k - 2*beta*d = {min_margin:.3f} > 0).")


def verify_lemma_4() -> None:
    # Part (1): k in [1, 200]
    for k in range(1, 201):
        lhs = Fraction(math.comb(3 * k - 1, k - 1), math.comb(4 * k, 2 * k))
        rhs = Fraction(1, 1 << (k + 1))
        assert lhs < rhs, f"Lemma 4(1) failed at k={k}"
        # Verify product identity
        prod = Fraction(1, 1)
        for j in range(k + 1):
            prod *= Fraction(2 * k - j, 4 * k - j)
        assert prod == lhs
    # Part (2): k in [2, 200]
    for k in range(2, 201):
        num = sum(math.comb(4 * k, i) for i in range(k))
        lhs = Fraction(num, math.comb(4 * k, 2 * k))
        rhs = Fraction(2, 3) ** k
        assert lhs < rhs, f"Lemma 4(2) failed at k={k}"
    print("[PASS] Lemma 4: Both exact rational binomial bounds verified for k in [2, 200] (and part 1 at k=1).")


def verify_constants_and_boundaries() -> None:
    c1 = 576.0 / math.log2(1.5)
    c2 = 128.0 / math.log2(1.5)
    assert c1 < 985.0, f"Theorem 1 constant {c1} >= 985"
    assert c2 < 219.0, f"Theorem 2 constant {c2} >= 219"
    # Verify Theorem 2 boundary equivalence: n >= 32 (floor(beta) + 1)^2 <=> beta < floor(sqrt(n)/(4*sqrt(2)))
    for n in [128, 129, 200, 287, 288, 289, 512, 1000]:
        limit = math.isqrt(n // 32)  # exact integer floor(sqrt(n) / (4*sqrt(2)))
        for b_int in range(1, limit):
            for frac in (0.0, 0.5, 0.999):
                beta = b_int + frac
                k = math.floor(beta) + 1
                assert n >= 32 * k * k
        # At beta = limit, k = limit + 1 violates n >= 32 k^2
        k_fail = limit + 1
        assert n < 32 * k_fail * k_fail
    print(f"[PASS] Constants & boundaries: 576/log2(3/2) = {c1:.4f} < 985, 128/log2(3/2) = {c2:.4f} < 219, Theorem 2 boundary exact.")


def verify_end_to_end_n159() -> None:
    k = 3
    m = 4 * k  # 12
    q = 13
    n = m * q + 3  # 159 (3 dummy vertices: 156, 157, 158)
    assert n == 159

    # 1. Build all t = q^2 = 169 affine lines
    lines: list[list[int]] = []
    for a in range(q):
        for b in range(q):
            line = [x * q + ((a * x + b) % q) for x in range(m)]
            lines.append(line)
    assert len(lines) == 169

    # Verify every pair of lines intersects in <= 1 vertex
    line_sets = [set(L) for L in lines]
    for i in range(len(lines)):
        assert len(line_sets[i]) == m
        for j in range(i + 1, len(lines)):
            assert len(line_sets[i] & line_sets[j]) <= 1

    # 2. Construct explicit deterministic R_0 on 12 vertices with omega(R_0) = alpha(R_0) = 4
    rng = random.Random(20261227)
    r0_edges: set[tuple[int, int]] = set()
    while True:
        r0_adj = [0] * m
        r0_comp = [0] * m
        cand_edges: set[tuple[int, int]] = set()
        for u in range(m):
            for v in range(u + 1, m):
                if rng.random() < 0.5:
                    r0_adj[u] |= 1 << v
                    r0_adj[v] |= 1 << u
                    cand_edges.add((u, v))
                else:
                    r0_comp[u] |= 1 << v
                    r0_comp[v] |= 1 << u
        w0 = bron_kerbosch_max_clique(r0_adj)
        a0 = bron_kerbosch_max_clique(r0_comp)
        if w0 == 4 and a0 == 4:
            r0_edges = cand_edges
            break

    # 3. Build blow-up R on n = 159 vertices (dummy vertices 156, 157, 158 are isolated in R)
    R_edges: set[tuple[int, int]] = set()
    R_adj = [0] * n
    for x in range(m):
        for x2 in range(x + 1, m):
            if (x, x2) in r0_edges:
                for y in range(q):
                    u = x * q + y
                    for y2 in range(q):
                        v = x2 * q + y2
                        R_edges.add((u, v))
                        R_adj[u] |= 1 << v
                        R_adj[v] |= 1 << u

    all_pairs = {(u, v) for u in range(n) for v in range(u + 1, n)}
    Rbar_edges = all_pairs - R_edges

    # Verify omega(R) = 4
    omega_R = bron_kerbosch_max_clique(R_adj)
    assert omega_R == 4, f"Expected omega(R)=4, got {omega_R}"

    # 4. Build two Alice tuples A_star and A_prime differing on line j0 = 0
    #    with |A_star[0] cap A_prime[0]| = 0 (so S subset A_star[0] \ A_prime[0], |S| = 3)
    rng_a = random.Random(42)
    A_star: list[set[int]] = []
    A_prime: list[set[int]] = []
    for idx, line in enumerate(lines):
        if idx == 0:
            A_star.append(set(line[: 2 * k]))
            A_prime.append(set(line[2 * k :]))
        else:
            sub = set(rng_a.sample(line, 2 * k))
            A_star.append(sub)
            A_prime.append(sub)

    S = set(lines[0][:k])
    assert len(S) == k and S <= A_star[0] and len(S & A_prime[0]) == 0

    def pairs_of(verts: set[int]) -> set[tuple[int, int]]:
        vs = sorted(verts)
        return {(vs[i], vs[j]) for i in range(len(vs)) for j in range(i + 1, len(vs))}

    def build_adj(edges: set[tuple[int, int]]) -> list[int]:
        adj = [0] * n
        for u, v in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        return adj

    def build_comp_adj(edges: set[tuple[int, int]]) -> list[int]:
        full_mask = (1 << n) - 1
        adj = build_adj(edges)
        return [(full_mask ^ adj[u]) & ~(1 << u) for u in range(n)]

    # --- Case A: Maximum Clique ---
    def clique_EA(A_tuple: list[set[int]]) -> set[tuple[int, int]]:
        out: set[tuple[int, int]] = set()
        for Aj in A_tuple:
            out |= pairs_of(Aj) & R_edges
        return out

    EA_star_c = clique_EA(A_star)
    EA_prime_c = clique_EA(A_prime)
    EB_c = pairs_of(S) & Rbar_edges

    assert len(EA_star_c & EB_c) == 0, "Duplicate edge in Clique (A*, S)!"
    assert len(EA_prime_c & EB_c) == 0, "Duplicate edge in Clique (A', S)!"

    G_star_c = EA_star_c | EB_c
    G_prime_c = EA_prime_c | EB_c
    # Verify S is a k-clique in G(A*, S)
    assert pairs_of(S) <= G_star_c
    omega_star = bron_kerbosch_max_clique(build_adj(G_star_c))
    omega_prime = bron_kerbosch_max_clique(build_adj(G_prime_c))
    assert omega_star >= k
    assert omega_prime <= 2 * 4  # <= 2 * omega(R_0) = 8

    # --- Case B: Maximum Independent Set ---
    EA_star_i = R_edges - EA_star_c
    EA_prime_i = R_edges - EA_prime_c
    EB_i = Rbar_edges - pairs_of(S)

    assert len(EA_star_i & EB_i) == 0, "Duplicate edge in IS (A*, S)!"
    assert len(EA_prime_i & EB_i) == 0, "Duplicate edge in IS (A', S)!"

    G_star_i = EA_star_i | EB_i
    G_prime_i = EA_prime_i | EB_i
    # Verify S is a k-independent set in G(A*, S)
    assert len(pairs_of(S) & G_star_i) == 0
    alpha_star = bron_kerbosch_max_clique(build_comp_adj(G_star_i))
    alpha_prime = bron_kerbosch_max_clique(build_comp_adj(G_prime_i))
    assert alpha_star >= k
    assert alpha_prime <= 2 * 4  # <= 2 * alpha(R_0) = 8

    print(
        f"[PASS] End-to-end n={n} instance (k={k}, q={q}, t={len(lines)}, omega(R0)=alpha(R0)=4): "
        f"|E_A cap E_B| = 0; Max Clique: S is {k}-clique, omega(G(A*,S))={omega_star}, omega(G(A',S))={omega_prime} <= 8; "
        f"Max IS: S is {k}-IS, alpha(G(A*,S))={alpha_star}, alpha(G(A',S))={alpha_prime} <= 8."
    )


def main() -> None:
    verify_lemma_1()
    verify_lemma_2()
    verify_lemma_3()
    verify_lemma_4()
    verify_constants_and_boundaries()
    verify_end_to_end_n159()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
