"""
Computational verification for:
"Degree-t Polynomial Combiners for Reed-Solomon Proximity Gaps Down to Minimal Field Size q = n"

Verifies:
1. Step 5 Cases 1 and 2 algebraic upper bounds via exhaustive enumeration over F_q^{<= t}[x].
2. Claim 2.1 sharpened d + t bound (sanity check on distinct canonical triples).
3. Unified deterministic Theorem 2(2) lower bound for ALL agreement losses ell in {0, ..., t}
   via exhaustive enumeration over both F_q^{<= d-t}[x] (confirming no (A - ell)-MCA)
   and F_q^{<= t}[x] (confirming probability >= theta * C(n - A + ell + 1, ell + 1) / q^(ell + 1)
   for ell < t and exact >= C(n - A + t + 1, t + 1) / q^(t + 1) for ell = t).
4. Corollary 1B exact factorial inequality (n / (t + 1)!) * (n / q)^t * (1 / q) < 1 / q
   for n in {100, 10^3, 10^4, 10^5, 10^6} and Stirling bound ln((t + 1)/e) > (1/2) ln ln n
   for all n in [3, 5000].
5. Exact unique-decoding crossover rho* = sqrt(5) - 2 and explicit sharpened (d + t) Theorem 1 constants.
"""

import itertools
import math
import random


def poly_trim(p):
    res = list(p)
    while res and res[-1] == 0:
        res.pop()
    return res


def poly_deg(p):
    return len(p) - 1


def poly_add(a, b, q):
    m = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % q for i in range(m)]
    return poly_trim(res)


def poly_sub(a, b, q):
    m = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % q for i in range(m)]
    return poly_trim(res)


def poly_mul(a, b, q):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % q
    return poly_trim(res)


def poly_divmod(a, b, q):
    a = poly_trim(a)
    b = poly_trim(b)
    assert b, "Division by zero polynomial"
    db = len(b) - 1
    inv_lb = pow(b[-1], q - 2, q)
    quot = [0] * max(0, len(a) - db)
    rem = list(a)
    while len(rem) - 1 >= db and rem:
        shift = len(rem) - 1 - db
        coeff = (rem[-1] * inv_lb) % q
        quot[shift] = coeff
        for i in range(db + 1):
            rem[shift + i] = (rem[shift + i] - coeff * b[i]) % q
        rem = poly_trim(rem)
    return poly_trim(quot), rem


def poly_gcd(a, b, q):
    a = poly_trim(a)
    b = poly_trim(b)
    while b:
        _, r = poly_divmod(a, b, q)
        a, b = b, r
    if a:
        inv_la = pow(a[-1], q - 2, q)
        a = [(c * inv_la) % q for c in a]
    return a


def poly_eval(p, x, q):
    val = 0
    for c in reversed(p):
        val = (val * x + c) % q
    return val


def verify_step5_cases():
    rng = random.Random(20261227)
    q = 11
    d = 5
    t = 3

    # Case 1: deg(Delta) = r in {1, 2, 3}, gcd(W, Delta) = 1, deg(W) <= d, deg(U) <= d+t.
    case1_trials = 30
    for trial in range(case1_trials):
        r = (trial % t) + 1
        Delta = [rng.randrange(q) for _ in range(r)] + [1]
        while True:
            W = poly_trim([rng.randrange(q) for _ in range(d + 1)])
            if poly_gcd(W, Delta, q) == [1]:
                break
        if trial % 3 == 0:
            U = poly_trim([rng.randrange(q) for _ in range(d + t + 1)])
        else:
            P0 = poly_trim([rng.randrange(q) for _ in range(t + 1)])
            w0 = poly_trim([rng.randrange(q) for _ in range(d + 1)])
            U = poly_sub(poly_mul(Delta, w0, q), poly_mul(P0, W, q), q)
            assert poly_deg(U) <= d + t

        count = 0
        for coeffs in itertools.product(range(q), repeat=t + 1):
            P = poly_trim(coeffs)
            num = poly_add(U, poly_mul(P, W, q), q)
            quo, rem = poly_divmod(num, Delta, q)
            if not rem and poly_deg(quo) <= d:
                count += 1
        assert count <= q ** (t + 1 - r) <= q ** t

    # Case 2a: Delta = 1, deg(W) = d - t + r (1 <= r <= t), deg(U) <= d + t.
    case2_trials = 30
    for trial in range(case2_trials):
        r = (trial % t) + 1
        deg_W = d - t + r
        W = [rng.randrange(q) for _ in range(deg_W)] + [rng.randrange(1, q)]
        if trial % 4 == 0 and r < t:
            deg_U = d + r + 1
            U = [rng.randrange(q) for _ in range(deg_U)] + [rng.randrange(1, q)]
            expected = 0
        else:
            U = poly_trim([rng.randrange(q) for _ in range(d + r + 1)])
            expected = q ** (t + 1 - r)

        count = 0
        for coeffs in itertools.product(range(q), repeat=t + 1):
            P = poly_trim(coeffs)
            res = poly_add(U, poly_mul(P, W, q), q)
            if poly_deg(res) <= d:
                count += 1
        assert count == expected and count <= q ** (t + 1 - r) <= q ** t

    # Case 2b: deg(W) <= d - t and deg(U) > d -> count must be 0
    for _ in range(5):
        W = poly_trim([rng.randrange(q) for _ in range(d - t + 1)])
        deg_U = rng.randint(d + 1, d + t)
        U = [rng.randrange(q) for _ in range(deg_U)] + [rng.randrange(1, q)]
        count = 0
        for coeffs in itertools.product(range(q), repeat=t + 1):
            P = poly_trim(coeffs)
            if poly_deg(poly_add(U, poly_mul(P, W, q), q)) <= d:
                count += 1
        assert count == 0

    print(
        f"[PASS] Step 5 Cases 1 & 2: {case1_trials} Case-1 trials + {case2_trials} Case-2a trials "
        f"+ 5 Case-2b trials over F_{q}^{{<={t}}}[x] ({q**(t+1)} polynomials each)."
    )


def verify_claim21_sharpened():
    # Stress-test Claim 2.1: distinct canonical triples share at most d + t points where both
    # agree with some (f(x), g(x)) (i.e., W1*Delta2 = W2*Delta1 and U1*Delta2 = U2*Delta1 with Delta1,Delta2 != 0).
    rng = random.Random(20261227)
    q = 19
    D = list(range(q))
    d = 5
    t = 3

    def sample_canonical():
        r = rng.randrange(0, t + 1)
        Delta = [rng.randrange(q) for _ in range(r)] + [1]
        while True:
            W = poly_trim([rng.randrange(q) for _ in range(d + 1)])
            if poly_gcd(W, Delta, q) == [1]:
                break
        U = poly_trim([rng.randrange(q) for _ in range(d + t + 1)])
        return (U, W, Delta)

    max_common = 0
    for _ in range(200):
        t1 = sample_canonical()
        t2 = sample_canonical()
        if t1 == t2:
            continue
        U1, W1, D1 = t1
        U2, W2, D2 = t2
        common = 0
        for x in D:
            d1x = poly_eval(D1, x, q)
            d2x = poly_eval(D2, x, q)
            if d1x != 0 and d2x != 0:
                if (
                    (poly_eval(W1, x, q) * d2x - poly_eval(W2, x, q) * d1x) % q == 0
                    and (poly_eval(U1, x, q) * d2x - poly_eval(U2, x, q) * d1x) % q == 0
                ):
                    common += 1
        assert common <= d + t, f"Claim 2.1 violated: {common} > {d + t}"
        if common > max_common:
            max_common = common
    print(f"[PASS] Claim 2.1 sharpened d + t bound: 200 pairs over F_{q} (max_common={max_common} <= d+t={d+t}).")


def verify_unified_theorem2():
    configs = [
        (11, 10, 3, 2, 8),
        (11, 10, 4, 2, 9),
        (13, 12, 4, 2, 10),
        (13, 12, 5, 3, 10),
    ]
    for q, n, d, t, A in configs:
        D = list(range(n))
        theta = A / n
        for ell in range(t + 1):
            s1 = A - ell - 1
            assert s1 > d - t
            S = D[:s1]

            # Deterministic g(x) = prod_{z in S} (x - z), f(x) = -x^(t+1) * g(x)
            g_vals = []
            f_vals = []
            for x in D:
                gx = 1
                for z in S:
                    gx = (gx * (x - z)) % q
                g_vals.append(gx)
                f_vals.append((-pow(x, t + 1, q) * gx) % q)

            # Confirm NO v in F_q^{<= d-t}[x] agrees with g on >= A - ell = s1 + 1 points
            max_v_agree = 0
            for v_coeffs in itertools.product(range(q), repeat=d - t + 1):
                v = poly_trim(v_coeffs)
                ag = sum(1 for x in D if poly_eval(v, x, q) == g_vals[x])
                if ag > max_v_agree:
                    max_v_agree = ag
            assert max_v_agree == s1, f"Expected max_v_agree == {s1}, got {max_v_agree}"

            # Count P in F_q^{<= t}[x] such that f + P*g vanishes on >= A points
            good_zero = 0
            for p_coeffs in itertools.product(range(q), repeat=t + 1):
                P = poly_trim(p_coeffs)
                zeros = sum(1 for x in D if (f_vals[x] + poly_eval(P, x, q) * g_vals[x]) % q == 0)
                if zeros >= A:
                    good_zero += 1

            prob = good_zero / (q ** (t + 1))
            binom_term = math.comb(n - A + ell + 1, ell + 1) / (q ** (ell + 1))
            lb = binom_term if ell == t else theta * binom_term
            assert prob + 1e-15 >= lb, f"Theorem 2(2) failed at {(q, n, d, t, A, ell)}: {prob} < {lb}"
            if ell == t:
                assert good_zero == math.comb(n - A + t + 1, t + 1)
            print(
                f"[PASS] Theorem 2(2) (q={q}, n={n}, d={d}, t={t}, A={A}, ell={ell}): "
                f"max_v_agree={max_v_agree} < {A - ell}, good_zero={good_zero}, "
                f"prob={prob:.6f} >= lb={lb:.6f}"
            )


def verify_corollary1b_and_constants():
    # 1. Corollary 1B exact inequality: C(n - A + t + 1, t + 1)/q^(t+1) <= (n/(t+1)!) * (n/q)^t * (1/q) < 1/q
    for n in [100, 1000, 10000, 100000, 1000000]:
        t = math.ceil(2.0 * math.log(n) / math.log(math.log(n)))
        fact = math.factorial(t + 1)
        assert fact > n
        for q in [n, 2 * n]:
            log_ratio = sum(math.log(n - i) - math.log(q) - math.log(i + 1) for i in range(t + 1))
            ratio = math.exp(log_ratio)
            bound = (n / fact) * ((n / q) ** t) * (1.0 / q)
            assert ratio <= bound < 1.0 / q
        print(
            f"[PASS] Corollary 1B (n={n:7d}, t={t:2d}): "
            f"n/(t+1)!={n/fact:.3e} < 1 (verified at q=n and q=2n)"
        )

    # 2. Stirling inequality ln((t+1)/e) > (1/2) ln ln n for ALL n in [3, 5000]
    for n in range(3, 5001):
        t = math.ceil(2.0 * math.log(n) / math.log(math.log(n)))
        lhs = math.log((t + 1) / math.e)
        rhs = 0.5 * math.log(math.log(n))
        assert lhs > rhs and (t + 1) * lhs > math.log(n)
    print("[PASS] Corollary 1B Stirling inequality verified for all integers n in [3, 5000].")

    # 3. Exact unique-decoding crossover rho* = sqrt(5) - 2
    rho_star = math.sqrt(5.0) - 2.0
    assert abs(rho_star ** (1.0 / 3.0) - (1.0 + rho_star) / 2.0) < 1e-15
    assert (rho_star - 1e-6) ** (1.0 / 3.0) < (1.0 + rho_star - 1e-6) / 2.0
    assert (rho_star + 1e-6) ** (1.0 / 3.0) > (1.0 + rho_star + 1e-6) / 2.0
    print(f"[PASS] Exact unique-decoding crossover rho* = sqrt(5) - 2 = {rho_star:.10f}.")

    # 4. Explicit sharpened (d + t) Theorem 1 constants
    for rho, theta, n, t in [
        (0.125, 0.55, 10000, 1),
        (0.125, 0.55, 10000, 2),
        (0.125, 0.55, 10000, 9),
        (0.25, 0.70, 10000, 9),
        (0.50, 0.85, 10000, 9),
    ]:
        d = math.floor(rho * n)
        A = math.ceil(theta * n)
        rho_eff = d / n
        theta_eff = A / n
        gamma = (theta_eff ** 2 - math.sqrt(theta_eff * (rho_eff + t / n))) / 2.0
        T0 = math.ceil((theta_eff ** 2 - gamma) * n)
        s0 = T0 - t
        K = math.floor(A * (s0 - (d + t)) / (s0 ** 2 - A * (d + t)))
        C = theta_eff * K / gamma
        assert gamma > (t + 1) / n and s0 >= d + t + 2 and K >= 1
        print(
            f"[PASS] Theorem 1 sharpened (d+t) constants (rho={rho}, theta={theta}, n={n}, t={t}): "
            f"gamma={gamma:.4f}, s0={s0}, K={K}, theta*K/gamma={C:.2f}"
        )


def main():
    verify_step5_cases()
    verify_claim21_sharpened()
    verify_unified_theorem2()
    verify_corollary1b_and_constants()
    print("\nALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
