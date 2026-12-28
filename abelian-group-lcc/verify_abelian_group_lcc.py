"""Unified verification suite for:
'Sub-Exponential Constant-Query Locally Correctable Codes Over Arbitrary Abelian Groups and Fields'

Verifies:
1. Split injectivity (lower unitriangularity over Z, det M = 1) and full rank over F_2 when d >= char(F_2).
2. Algebraic identities (Lemma 1.1 & Lemma 1.2) and domain containment (Claim 1.3) over cyclic groups
   (Z, Z/2Z, Z/5Z, Z/6Z, Z/12Z) and non-cyclic mixed torsion/free G = Z/2Z x Z/6Z x Z, including
   worst-case corners (x = 0, x = L-1, y_j = 0, y_j = k-1-d) for d = 1..5.
3. Coordinatewise injectivity (Claim 1.5) and exhaustive smoothness (< e/N) at worst-case corners.
4. Adversarial 1-error decoding and exact minimum Hamming weight check (Theorem 1 Part 4).
5. Theorem 2 (sharpened 3-query Z-linear LCC): exact bijectivity, domain containment, decoding over
   Z/6Z and Z/2Z x Z/6Z x Z for n = 1, 2, 3, 4, and finite-n radius inequalities for k = n+1 and k = 5n.
"""

import itertools
import math
import random
from collections import Counter


def binom_z(n: int, r: int) -> int:
    """Exact generalized binomial coefficient C(n, r) in Z for any n in Z and r >= 0."""
    if r < 0:
        return 0
    if r == 0:
        return 1
    num = 1
    for j in range(r):
        num *= n - j
    den = math.factorial(r)
    assert num % den == 0
    return num // den


def lagrange_coeff(d: int, t: int, k: int) -> int:
    """Exact integer Lagrange coefficient ell_{d,t}(k) = (-1)^(d-t) C(k, t) C(k-t-1, d-t)."""
    val = ((-1) ** (d - t)) * binom_z(k, t) * binom_z(k - t - 1, d - t)
    # Cross-check against exact rational Lagrange basis prod_{s != t} (k - s)/(t - s)
    num, den = 1, 1
    for s in range(d + 1):
        if s != t:
            num *= k - s
            den *= t - s
    assert num % den == 0 and num // den == val, f"Lagrange mismatch: {val} vs {num}/{den}"
    return val


def multi_indices(m: int, d: int):
    """All alpha in Z_{>=0}^m with |alpha| <= d, ordered by (|alpha|, alpha)."""
    res = [tup for tup in itertools.product(range(d + 1), repeat=m) if sum(tup) <= d]
    res.sort(key=lambda a: (sum(a), a))
    return res


def eval_poly_mod(coeffs, alphas, x, modulus=None):
    """Evaluate f_c(x) = sum c_alpha * prod C(x_i, alpha_i) in Z or Z/modulus Z."""
    total = 0
    for c, alpha in zip(coeffs, alphas):
        term = c
        for xi, ai in zip(x, alpha):
            term *= binom_z(xi, ai)
        total += term
    if modulus is not None:
        total %= modulus
    return total


# Non-cyclic mixed torsion/free abelian group G = Z/2Z x Z/6Z x Z
def g_zero():
    return (0, 0, 0)


def g_add(a, b):
    return ((a[0] + b[0]) % 2, (a[1] + b[1]) % 6, a[2] + b[2])


def g_scale(scalar: int, a):
    return ((scalar * a[0]) % 2, (scalar * a[1]) % 6, scalar * a[2])


def g_rand(rng):
    return (rng.randrange(2), rng.randrange(6), rng.randint(-50, 50))


def eval_g(coeffs, alphas, x):
    acc = g_zero()
    for c, alpha in zip(coeffs, alphas):
        b = 1
        for xi, ai in zip(x, alpha):
            b *= binom_z(xi, ai)
        acc = g_add(acc, g_scale(b, c))
    return acc


def test_split_injectivity_and_f2_rank():
    print("=== 1. Split Injectivity (Lower Unitriangularity over Z) & F_2 Full Rank (d >= char F_2) ===")
    for d in [1, 2, 3, 4]:
        for m in [1, 2]:
            alphas = multi_indices(m, d)
            K = len(alphas)
            assert K == math.comb(m + d, d)
            for i, beta in enumerate(alphas):
                for j, alpha in enumerate(alphas):
                    val = math.prod(binom_z(bi, ai) for bi, ai in zip(beta, alpha))
                    if i == j:
                        assert val == 1
                    elif j > i:
                        assert val == 0
            # Verify mod-2 reduction is also lower unitriangular (full rank K over F_2 even when d >= 2)
            for i, beta in enumerate(alphas):
                for j, alpha in enumerate(alphas):
                    val = math.prod(binom_z(bi, ai) for bi, ai in zip(beta, alpha)) % 2
                    if i == j:
                        assert val == 1
                    elif j > i:
                        assert val == 0
            print(f"  PASS unit-triangularity over Z and F_2: d={d}, m={m}, K={K} (det=1)")


def test_identities_cyclic_and_noncyclic():
    print("\n=== 2. Algebraic Identities (Lemmas 1.1 & 1.2) & Corners Over Cyclic and Non-Cyclic Groups ===")
    rng = random.Random(42)
    # 2a. Cyclic groups Z, Z/2Z, Z/5Z, Z/6Z, Z/12Z
    for d in [1, 2, 3, 4]:
        for m in [1, 2, 3]:
            alphas = multi_indices(m, d)
            K = len(alphas)
            k = d * (d + 2) * m + d
            L = d * (d + 2) * (m + 1)
            assert L == k + d * (d + 1)
            for modulus in [None, 2, 5, 6, 12]:
                for _ in range(5):
                    coeffs = [rng.randint(-100, 100) if modulus is None else rng.randrange(modulus) for _ in range(K)]
                    x = [rng.randrange(L) for _ in range(m)]
                    ys = [[rng.randrange(k - d) for _ in range(m)] for _ in range(d + 1)]
                    fx_true = eval_poly_mod(coeffs, alphas, x, modulus)
                    fx_dec = 0
                    for mask in range(1, 1 << (d + 1)):
                        S = [j for j in range(d + 1) if (mask >> j) & 1]
                        sign = 1 if (len(S) - 1) % 2 == 0 else -1
                        uS, bS = [], []
                        for i in range(m):
                            val = x[i] + sum(ys[j][i] for j in S)
                            b = val // k
                            u = val % k
                            assert 0 <= b <= d + 1
                            uS.append(u)
                            bS.append(b)
                        f_S = 0
                        for t in range(d + 1):
                            q_pt = [uS[i] + t * bS[i] for i in range(m)]
                            assert all(0 <= c < L for c in q_pt)
                            f_S += lagrange_coeff(d, t, k) * eval_poly_mod(coeffs, alphas, q_pt, modulus)
                        fx_dec += sign * f_S
                    if modulus is not None:
                        fx_dec %= modulus
                    assert fx_dec == fx_true
    print("  PASS cyclic groups (Z, Z/2Z, Z/5Z, Z/6Z, Z/12Z) for d=1..4, m=1..3")

    # 2b. Non-cyclic G = Z/2Z x Z/6Z x Z with extreme corners for d = 1..5
    rng2 = random.Random(2026)
    for d in range(1, 6):
        for m in [1, 2]:
            k = d * (d + 2) * m + d
            L = d * (d + 2) * (m + 1)
            alphas = multi_indices(m, d)
            coeffs = [g_rand(rng2) for _ in alphas]
            extremes_x = [tuple([0] * m), tuple([L - 1] * m)]
            extremes_ys = [
                [tuple([0] * m) for _ in range(d + 1)],
                [tuple([k - 1 - d] * m) for _ in range(d + 1)],
                [tuple([rng2.randrange(k - d) for _ in range(m)]) for _ in range(d + 1)],
            ]
            for x in extremes_x:
                fx = eval_g(coeffs, alphas, x)
                for ys in extremes_ys:
                    dec = g_zero()
                    for mask in range(1, 1 << (d + 1)):
                        S = [j for j in range(d + 1) if (mask >> j) & 1]
                        sign = 1 if (len(S) - 1) % 2 == 0 else -1
                        uS, bS = [], []
                        for i in range(m):
                            sval = x[i] + sum(ys[j][i] for j in S)
                            b = sval // k
                            u = sval % k
                            assert 0 <= b <= d + 1
                            uS.append(u)
                            bS.append(b)
                        inner = g_zero()
                        for t in range(d + 1):
                            qpt = tuple(uS[i] + t * bS[i] for i in range(m))
                            assert all(0 <= cval < L for cval in qpt)
                            inner = g_add(inner, g_scale(lagrange_coeff(d, t, k), eval_g(coeffs, alphas, qpt)))
                        dec = g_add(dec, g_scale(sign, inner))
                    assert dec == fx
    print("  PASS non-cyclic G = Z/2Z x Z/6Z x Z and extreme corners for d=1..5, m=1..2")


def test_injectivity_and_smoothness():
    print("\n=== 3. Exhaustive Coordinatewise Injectivity & Smoothness (Claim 1.5) ===")
    for d in [1, 2, 3]:
        for m in [1, 2]:
            k = d * (d + 2) * m + d
            L = d * (d + 2) * (m + 1)
            for t in range(d + 1):
                for c in range(0, L + d * (k - d)):
                    seen = set()
                    for y in range(k - d):
                        u = (c + y) % k
                        b = (c + y) // k
                        q = u + t * b
                        assert 0 <= q < L
                        assert q not in seen
                        seen.add(q)
            print(f"  PASS 1D injectivity: d={d}, m={m}, k={k}, L={L}")

    for (d, m) in [(1, 2), (2, 1)]:
        k = d * (d + 2) * m + d
        L = d * (d + 2) * (m + 1)
        N = L ** m
        max_prob_bound = ((1.0 + 1.0 / m) ** m) / N
        x = tuple(L - 1 for _ in range(m))
        dom_y = list(itertools.product(range(k - d), repeat=m))
        total_y = len(dom_y) ** (d + 1)
        counts = {(mask, t): Counter() for mask in range(1, 1 << (d + 1)) for t in range(d + 1)}
        for ys in itertools.product(dom_y, repeat=d + 1):
            for mask in range(1, 1 << (d + 1)):
                S = [j for j in range(d + 1) if (mask >> j) & 1]
                uS = tuple((x[i] + sum(ys[j][i] for j in S)) % k for i in range(m))
                bS = tuple((x[i] + sum(ys[j][i] for j in S)) // k for i in range(m))
                for t in range(d + 1):
                    q_pt = tuple(uS[i] + t * bS[i] for i in range(m))
                    counts[(mask, t)][q_pt] += 1
        worst_p = max(max(cnt.values()) / total_y for cnt in counts.values())
        assert worst_p <= max_prob_bound + 1e-12
        assert max_prob_bound < math.e / N
        print(f"  PASS exhaustive smoothness (d={d}, m={m}, L={L}, N={N}): max_prob={worst_p:.6f} <= (1+1/m)^m/N={max_prob_bound:.6f} < e/N={math.e/N:.6f}")


def test_adversarial_decoding_and_min_distance():
    print("\n=== 4. Adversarial 1-Error Decoding & Minimum Hamming Weight (Theorem 1 Part 4) ===")
    d, m = 1, 2
    k = d * (d + 2) * m + d  # 7
    L = d * (d + 2) * (m + 1)  # 9
    N = L ** m  # 81
    q_d = (2 ** (d + 1) - 1) * (d + 1)  # 6
    delta_d = 1.0 / (3.0 * math.e * q_d)
    max_errors = int(math.floor(delta_d * N))  # 1
    x = (L - 1, L - 1)
    dom_y = list(itertools.product(range(k - d), repeat=m))
    total_y = len(dom_y) ** (d + 1)
    hit_sum = Counter()
    for ys in itertools.product(dom_y, repeat=d + 1):
        queried = set()
        for mask in range(1, 1 << (d + 1)):
            S = [j for j in range(d + 1) if (mask >> j) & 1]
            uS = tuple((x[i] + sum(ys[j][i] for j in S)) % k for i in range(m))
            bS = tuple((x[i] + sum(ys[j][i] for j in S)) // k for i in range(m))
            for t in range(d + 1):
                queried.add(tuple(uS[i] + t * bS[i] for i in range(m)))
        for pt in queried:
            hit_sum[pt] += 1
    worst_pt, worst_hits = hit_sum.most_common(1)[0]
    fail_prob = worst_hits / total_y
    assert max_errors == 1 and fail_prob <= 1.0 / 3.0 + 1e-12
    print(f"  PASS adversarial 1-error decoding (d=1, m=2, N={N}, q={q_d}): worst fail prob={fail_prob:.5f} <= 1/3 (at pt {worst_pt})")

    alphas = multi_indices(m, d)
    min_wt = N
    for coeffs in itertools.product(range(2), repeat=len(alphas)):
        if all(c == 0 for c in coeffs):
            continue
        wt = sum(
            1
            for pt in itertools.product(range(L), repeat=m)
            if eval_poly_mod(coeffs, alphas, pt, modulus=2) != 0
        )
        min_wt = min(min_wt, wt)
    bound_wt = N / (math.e * q_d)
    assert min_wt > bound_wt
    print(f"  PASS minimum Hamming weight over Z/2Z (d=1, m=2): actual={min_wt} > N/(e*q(d))={bound_wt:.2f}")


def test_theorem2_3query():
    print("\n=== 5. Theorem 2 (Sharpened 3-Query Z-Linear LCC): Bijectivity, Groups & Finite-n Bounds ===")
    # 5a. Exhaustive bijectivity & smoothness over Z/6Z for n = 1, 2, 3, 4
    for n in [1, 2, 3, 4]:
        k = n + 1
        N = k ** n
        c = [i + 1 for i in range(n)]
        modulus = 6
        x = tuple(k - 1 for _ in range(n))
        fx_true = sum(c[i] * x[i] for i in range(n)) % modulus
        doms = [[v for v in range(k) if v != x[i]] for i in range(n)]
        cnt_y, cnt_r, cnt_q = Counter(), Counter(), Counter()
        total = 0
        for y in itertools.product(*doms):
            r = tuple((x[i] - y[i]) % k for i in range(n))
            q = tuple((x[i] + (k - 1) * y[i]) // k for i in range(n))
            for i in range(n):
                assert k * q[i] + r[i] - (k - 1) * y[i] == x[i]
                assert 0 <= q[i] < k and 0 <= r[i] < k and 0 <= y[i] < k
            fy = sum(c[i] * y[i] for i in range(n)) % modulus
            fr = sum(c[i] * r[i] for i in range(n)) % modulus
            fq = sum(c[i] * q[i] for i in range(n)) % modulus
            assert (k * fq + fr - (k - 1) * fy) % modulus == fx_true
            cnt_y[y] += 1
            cnt_r[r] += 1
            cnt_q[q] += 1
            total += 1
        expected_max = 1.0 / ((k - 1) ** n)
        for cnt in (cnt_y, cnt_r, cnt_q):
            assert len(cnt) == (k - 1) ** n
            assert abs(max(cnt.values()) / total - expected_max) < 1e-12
        delta = (1.0 / 9.0) * (((k - 1) / k) ** n)
        assert delta > 1.0 / (9.0 * math.e)
        print(f"  PASS Theorem 2 bijectivity & smoothness (n={n}, k={k}, N={N}): delta={delta:.6f} > 1/(9e)={1/(9*math.e):.6f}")

    # 5b. Non-cyclic G = Z/2Z x Z/6Z x Z for n = 1, 2, 3
    rng = random.Random(99)
    for n in [1, 2, 3]:
        for k in [2, n + 1, 5 * n]:
            if k ** n > 4000:
                continue
            coeffs = [g_rand(rng) for _ in range(n)]
            x = tuple(rng.randrange(k) for _ in range(n))
            fx = g_zero()
            for ci, xi in zip(coeffs, x):
                fx = g_add(fx, g_scale(xi, ci))
            doms = [[v for v in range(k) if v != x[i]] for i in range(n)]
            for y in itertools.product(*doms):
                r = tuple((x[i] - y[i]) % k for i in range(n))
                q = tuple((x[i] + (k - 1) * y[i]) // k for i in range(n))
                fy, fr, fq = g_zero(), g_zero(), g_zero()
                for i in range(n):
                    fy = g_add(fy, g_scale(y[i], coeffs[i]))
                    fr = g_add(fr, g_scale(r[i], coeffs[i]))
                    fq = g_add(fq, g_scale(q[i], coeffs[i]))
                dec = g_add(g_add(g_scale(k, fq), fr), g_scale(-(k - 1), fy))
                assert dec == fx
    print("  PASS Theorem 2 over non-cyclic G = Z/2Z x Z/6Z x Z for n=1..3, k in {2, n+1, 5n}")

    # 5c. Finite-n monotonicity and exact inequalities for k = n+1 and k = 5n
    lim_n1 = 1.0 / (9.0 * math.e)
    lim_5n = 1.0 / (9.0 * math.exp(0.2))
    prev_n1 = 1.0
    prev_5n = 0.0
    for n in [1, 2, 3, 5, 10, 50, 1000]:
        delta_n1 = (1.0 / 9.0) * ((n / (n + 1)) ** n)
        delta_5n = (1.0 / 9.0) * ((1.0 - 1.0 / (5 * n)) ** n)
        assert delta_n1 < prev_n1 and delta_n1 > lim_n1 > 1.0 / 25.0
        assert delta_5n > prev_5n and delta_5n >= 4.0 / 45.0 - 1e-15 and delta_5n < lim_5n
        assert (n / (n + 1)) ** n > 1.0 / math.e  # equivalent to (5n)^n / (n+1)^n > 5^n / e
        prev_n1, prev_5n = delta_n1, delta_5n
    print(f"  PASS finite-n bounds: k=n+1 strictly decreases to 1/(9e)={lim_n1:.5f} > 1/25; "
          f"k=5n strictly increases from 4/45={4/45:.5f} > 1/12 to 1/(9e^(1/5))={lim_5n:.5f}")


if __name__ == "__main__":
    test_split_injectivity_and_f2_rank()
    test_identities_cyclic_and_noncyclic()
    test_injectivity_and_smoothness()
    test_adversarial_decoding_and_min_distance()
    test_theorem2_3query()
    print("\nALL VERIFICATION CHECKS PASSED (0 VIOLATIONS)!")
