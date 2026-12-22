"""Finite checks for the paper (standard library only; runs in about a second).

Checks the calendar on the first intervals, the pool parameters (1) of Lemma 2 for s <= 200 and
all primes p <= 31, the numerical examples after Lemma 2, the multiplicities of Lemma 3, the layer
identity by brute force in small cases (and its failure at degree P and with a pool one too small),
Lemma 8 for small c, p, h, and the amplitudes of the digit preparation of Lemma 10.
None of this is part of a proof.
"""

import itertools
import math
import random


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def v2(n):
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def interval_prime(j):
    q = 2 + v2(j + 1)
    return q if is_prime(q) else 2


def cal_prime(s):
    """p_s for s small enough that a_3 = 2^65536 is never reached (s < 2^65536)."""
    if s < 4:
        return 2
    a = [4, 16, 65536]
    j = max(i for i in range(3) if a[i] <= s)
    return interval_prime(j)


def pool(p, s):
    thr = 8 * 4 ** s
    P = 1
    while P <= thr:
        P *= p
    if p == 2:
        return P, 4 * P, 8 * P

    def dy(x):
        m = 1
        while m <= x:
            m *= 2
        return m

    K0 = p * p * P
    M0 = dy(K0)
    if K0 + 2 * P <= M0:
        return P, K0, M0
    return P, p * K0, dy(p * K0)


def is_pow(x, b):
    while x % b == 0:
        x //= b
    return x == 1


def check_calendar():
    for p in [q for q in range(2, 40) if is_prime(q)]:
        assert interval_prime(2 ** (p - 2) - 1) == p
        for k in range(5):
            assert interval_prime(2 ** (p - 2) * (2 * k + 1) - 1) == p
    for s in list(range(1, 200)) + [15, 16, 65535, 65536]:
        assert is_prime(cal_prime(s)) and cal_prime(s) <= s + 2
    assert [cal_prime(s) for s in (3, 4, 15, 16, 65535)] == [2, 2, 2, 3, 3]
    return "calendar ok"


def check_pools():
    count = switched = 0
    for p in [q for q in range(2, 32) if is_prime(q)]:
        for s in range(1, 201):
            P, K, M = pool(p, s)
            assert 8 * 4 ** s < P <= 8 * p * 4 ** s and is_pow(P, p)
            assert is_pow(K, p) and K % P == 0 and is_pow(M, 2)
            assert K < M <= 2 * K and K + 2 * P <= M and K <= p ** 3 * P
            assert (4 ** (s + 1) - 4) // 3 < P  # budget of Lemma 5(a)
            assert M - (P - 1) >= K + P + 1
            count += 1
            switched += K == p ** 3 * P
    assert pool(2, 1) == (2 ** 6, 2 ** 8, 2 ** 9)
    P, K, M = pool(3, 16)
    assert (P, K, M) == (3 ** 23, 3 ** 25, 2 ** 40) and M - K == 252223018333
    P, K, M = pool(3, 18)
    assert P == 3 ** 25 and 2 ** 43 - 3 ** 27 == 1170495537221 < 2 * P
    assert (K, M) == (3 ** 28, 2 ** 45)
    return f"pool parameters ok: {count} cases, {switched} with the second choice"


def check_coefficients():
    n = 0
    for p in (2, 3, 5, 7):
        for a in (1, 2):
            P = p ** a
            for m in range(1, 8):
                K = P * m
                for j in range(P):
                    assert math.comb(K + P - 1 - j, K - j) % p == (1 if j == 0 else 0)
                    n += 1
                assert math.comb(K - 1, K - P) % p == 1  # sharpness at j = P
    return f"layer multiplicities ok: {n}"


def eval_poly(poly, x, p):
    tot = 0
    for coeff, mono in poly:
        t = coeff
        for i, e in mono:
            t = t * pow(x[i], e, p) % p
        tot += t
    return tot % p


def random_poly(nvars, deg, p, rng, terms=6):
    poly = []
    for _ in range(terms):
        d = rng.randint(0, deg)
        mono = {}
        for _ in range(d):
            i = rng.randrange(nvars)
            mono[i] = mono.get(i, 0) + 1
        poly.append((rng.randrange(p), list(mono.items())))
    return poly


def layer_sum(poly, pool_vars, K, c, p):
    tot = 0
    for S in itertools.combinations(pool_vars, K):
        x = list(c)
        for i in S:
            x[i] = (x[i] + 1) % p
        tot += eval_poly(poly, x, p)
    return tot % p


def check_layer_identity():
    rng = random.Random(1)
    n = 0
    for p, a, K in ((2, 1, 2), (2, 1, 4), (2, 2, 4), (3, 1, 3), (3, 1, 6), (5, 1, 5)):
        P = p ** a
        pool_vars = list(range(K + P - 1))
        extra = 2
        nv = len(pool_vars) + extra
        for _ in range(25):
            poly = random_poly(nv, P - 1, p, rng)
            c = [0] * len(pool_vars) + [rng.randrange(p) for _ in range(extra)]
            assert layer_sum(poly, pool_vars, K, c, p) == eval_poly(poly, c, p)
            n += 1
        # failure at degree P: the product of P pool variables
        mono = [(1, [(i, 1) for i in range(P)])]
        c = [0] * nv
        assert layer_sum(mono, pool_vars, K, c, p) != eval_poly(mono, c, p)
    # failure with a pool one too small: p = P = K = 2, two variables, F = X_0
    assert layer_sum([(1, [(0, 1)])], [0, 1], 2, [0, 0], 2) != 0
    return f"layer identity ok: {n} random polynomials"


def check_digits():
    n = 0
    for p in (2, 3, 5):
        for h in (1, 2, 3):
            for c in range(0, 400):
                for i in range(h):
                    assert math.comb(c, p ** i) % p == (c // p ** i) % p
                prod = 1
                for i in range(h):
                    prod = prod * (1 - pow(math.comb(c, p ** i), p - 1, p)) % p
                assert (1 - prod) % p == (0 if c % p ** h == 0 else 1)
                n += 1
    for m in (6, 10, 12, 15, 30):
        for p in (2, 3, 5, 7):
            for t in range(1, 12):
                assert (p ** t) % m != 0
    return f"prime-power decisions ok: {n}"


def check_digit_preparation():
    n = 0
    for p in [q for q in range(2, 60) if is_prime(q)]:
        k = max(1, math.ceil(math.log2(p)))
        R = 2 ** k
        assert p <= R < 2 * p
        al, de = math.sqrt(1 - R / (4 * p)), math.sqrt(R / (4 * p))
        assert abs(al - math.sqrt((4 * p - R) * p) / (2 * p)) < 1e-12
        assert abs(de - math.sqrt(R * p) / (2 * p)) < 1e-12
        # state on (index i < R, flag f): u = Y|0>
        u = {}
        for i in range(R):
            if i < p:
                u[(i, 0)] = al / math.sqrt(R)
                u[(i, 1)] = de / math.sqrt(R)
            else:
                u[(i, 0)] = 1 / math.sqrt(R)
        v = {key: (-amp if key[1] == 1 else amp) for key, amp in u.items()}
        uv = sum(u[key] * v[key] for key in u)
        assert abs(uv - 0.5) < 1e-12
        w = {key: v[key] - 2 * uv * u[key] for key in u}  # (I - 2|u><u|) v
        for (i, f), amp in w.items():
            target = -1 / math.sqrt(p) if (f == 1 and i < p) else 0.0
            assert abs(amp - target) < 1e-12
        n += 1
    return f"digit preparations ok: {n}"


if __name__ == "__main__":
    for f in (check_calendar, check_pools, check_coefficients, check_layer_identity,
              check_digits, check_digit_preparation):
        print(f())
