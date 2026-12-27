"""
Computational verification for:
"Degree-t Polynomial Combiners for Reed-Solomon Proximity Gaps Down to Minimal Field Size q = n"

Verifies:
1. Step 5 Cases 1 and 2 algebraic upper bounds via exhaustive enumeration over F_q^{<= t}[x].
2. Theorem 2 lower bound (necessity of t coordinates of agreement loss) via exhaustive enumeration.
3. Theorem 3(2) Lagrange-interpolation lower bound via exhaustive enumeration over both
   F_q^{<= d-t}[x] (confirming no (A-t)-MCA) and F_q^{<= t}[x] (confirming exact count).
4. Corollary 1B exact factorial inequality 1/(t+1)! < 1/n for n in {100, 10^3, 10^4, 10^5, 10^6}
   and the Stirling bound ln((t+1)/e) > (1/2) ln ln n for all n in [3, 5000].
5. Exact unique-decoding crossover rho* = sqrt(5) - 2, Helper Lemma gap inequalities,
   and explicit Theorem 1 constants.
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
    # Count P in F_q^{<= t}[x] such that Delta | (U + P*W) and deg((U + P*W)/Delta) <= d.
    case1_trials = 30
    for trial in range(case1_trials):
        r = (trial % t) + 1
        Delta = [rng.randrange(q) for _ in range(r)] + [1]
        while True:
            W = poly_trim([rng.randrange(q) for _ in range(d + 1)])
            if poly_gcd(W, Delta, q) == [1]:
                break
        # Pick U either arbitrarily or seeded from a valid P0 so both empty and nonempty G(tau) are tested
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
        assert count <= q ** (t + 1 - r) <= q ** t, f"Case 1 failed: {count} > {q**(t+1-r)}"

    # Case 2: Delta = 1, deg(W) = d - t + r (1 <= r <= t), deg(U) <= d + t.
    # Also test subcase deg(U) > d + r (where count must be 0) and deg(W) <= d - t, deg(U) > d.
    case2_trials = 30
    for trial in range(case2_trials):
        r = (trial % t) + 1
        deg_W = d - t + r
        W = [rng.randrange(q) for _ in range(deg_W)] + [rng.randrange(1, q)]
        if trial % 4 == 0 and r < t:
            # Force deg(U) > d + r -> count must be 0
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
        assert count == expected and count <= q ** (t + 1 - r) <= q ** t, (
            f"Case 2 failed: got {count}, expected {expected}"
        )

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


def verify_theorem2_lower_bound():
    rng = random.Random(20261227)
    configs = [
        (11, 10, 3, 2, 8),
        (13, 12, 4, 2, 9),
        (13, 12, 5, 3, 9),
    ]
    for q, n, d, t, A in configs:
        D = list(range(n))
        s1 = A - t
        k = s1 + 1 - (d - t)
        cond_i = 2 * s1 >= n + d - t
        cond_ii = (s1 >= d - t) and ((q - 1) ** k > (q ** (d - t + 1)) * math.comb(n - s1, k))
        assert cond_i or cond_ii, f"Neither Lemma 3.1 (i) nor (ii) holds for {(q, n, d, t, A)}"
        S = set(D[:s1])

        # Under (i), r_x = 1 works deterministically; under (ii), random r in (F_q^*)^{D\S} works
        while True:
            g = [0 if x in S else (1 if cond_i else rng.randrange(1, q)) for x in D]
            max_v_agree = 0
            for v_coeffs in itertools.product(range(q), repeat=d - t + 1):
                v = poly_trim(v_coeffs)
                ag = sum(1 for x in D if poly_eval(v, x, q) == g[x])
                if ag > max_v_agree:
                    max_v_agree = ag
            if max_v_agree <= s1:
                break
            assert not cond_i, f"Deterministic Lemma 3.1 (i) failed: {max_v_agree} > {s1}"

        # Count P in F_q^{<= t}[x] such that P*g vanishes on >= A points (so Delta(P*g, RS) <= n-A)
        good_zero = 0
        for p_coeffs in itertools.product(range(q), repeat=t + 1):
            P = poly_trim(p_coeffs)
            zeros = sum(1 for x in D if (poly_eval(P, x, q) * g[x]) % q == 0)
            if zeros >= A:
                good_zero += 1
        exact_lb = (q - 1) * math.comb(n - A + t, t)
        assert good_zero >= exact_lb
        cond_label = "cond(i)" if cond_i else "cond(ii)"
        print(
            f"[PASS] Theorem 2 (q={q}, n={n}, d={d}, t={t}, A={A}, {cond_label}): "
            f"max_v_agree={max_v_agree} <= {s1}, good_zero={good_zero} >= lb={exact_lb}"
        )


def verify_theorem3_lower_bound():
    configs = [
        (11, 10, 3, 1, 8),
        (11, 10, 4, 2, 9),
        (13, 12, 4, 2, 10),
    ]
    for q, n, d, t, A in configs:
        D = list(range(n))
        s1 = A - t - 1
        assert 2 * s1 >= n + d - t
        S = set(D[:s1])
        f = [0 if x in S else (-pow(x, t + 1, q)) % q for x in D]
        g = [0 if x in S else 1 for x in D]

        # Confirm NO v in F_q^{<= d-t}[x] agrees with g on >= A - t = s1 + 1 points
        max_v_agree = 0
        for v_coeffs in itertools.product(range(q), repeat=d - t + 1):
            v = poly_trim(v_coeffs)
            ag = sum(1 for x in D if poly_eval(v, x, q) == g[x])
            if ag > max_v_agree:
                max_v_agree = ag
        assert max_v_agree <= s1

        # Count P in F_q^{<= t}[x] such that f + P*g agrees with 0 on >= A points
        good_zero = 0
        for p_coeffs in itertools.product(range(q), repeat=t + 1):
            P = poly_trim(p_coeffs)
            zeros = sum(1 for x in D if (f[x] + poly_eval(P, x, q) * g[x]) % q == 0)
            if zeros >= A:
                good_zero += 1
        exact_lb = math.comb(n - A + t + 1, t + 1)
        assert good_zero == exact_lb, f"Expected {exact_lb}, got {good_zero}"
        print(
            f"[PASS] Theorem 3(2) (q={q}, n={n}, d={d}, t={t}, A={A}): "
            f"max_v_agree={max_v_agree} <= {s1}, good_zero={good_zero} == C({n-A+t+1},{t+1})={exact_lb}"
        )


def verify_corollary1b_and_crossover():
    # 1. Exact factorial inequality 1/(t+1)! < 1/n for n in {100, 10^3, 10^4, 10^5, 10^6}
    for n in [100, 1000, 10000, 100000, 1000000]:
        t = math.ceil(2.0 * math.log(n) / math.log(math.log(n)))
        fact = math.factorial(t + 1)
        assert fact > n, f"Failed 1/(t+1)! < 1/n at n={n}"
        log_ratio = sum(math.log(n - i) - math.log(n) - math.log(i + 1) for i in range(t + 1))
        ratio = math.exp(log_ratio)
        assert ratio < 1.0 / fact < 1.0 / n
        print(
            f"[PASS] Corollary 1B (q=n={n:7d}, t={t:2d}): "
            f"C(n,t+1)/q^(t+1)={ratio:.3e} < 1/(t+1)!={1/fact:.3e} < 1/n={1/n:.3e}"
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

    # 4. Helper Lemma gap: min((1+rho)/2, 2*rho) < rho^(1/3) and under Theorem 1 hypothesis
    min_gap = min(
        (i / 10000.0) ** (1.0 / 3.0) - min((1.0 + i / 10000.0) / 2.0, 2.0 * i / 10000.0)
        for i in range(1, 10000)
    )
    assert min_gap > 0.0
    worst_t1 = max(
        min((1.0 + rho + tau) / 2.0, 2.0 * rho - tau) - (rho + 2.0 * tau) ** (1.0 / 3.0)
        for i in range(1, 500)
        for rho in [i / 500.0]
        for j in range(0, i + 1)
        for tau in [j / 500.0]
        if rho + 2.0 * tau < 1.0
    )
    assert worst_t1 < 0.0
    print(
        f"[PASS] Helper Lemma gaps: min_rho(rho^(1/3) - min((1+rho)/2, 2rho)) = {min_gap:.6f} > 0; "
        f"max_{{rho+2tau<1}}(min((1+rho+tau)/2, 2rho-tau) - (rho+2tau)^(1/3)) = {worst_t1:.6f} < 0."
    )

    # 5. Explicit Theorem 1 constants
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
        gamma = (theta_eff ** 2 - math.sqrt(theta_eff * (rho_eff + 2 * t / n))) / 2.0
        T0 = math.ceil((theta_eff ** 2 - gamma) * n)
        s0 = T0 - t
        K = math.floor(A * (s0 - (d + 2 * t)) / (s0 ** 2 - A * (d + 2 * t)))
        C = theta_eff * K / gamma
        assert gamma > (t + 1) / n and s0 >= d + 2 * t + 2 and K >= 1
        print(
            f"[PASS] Theorem 1 constants (rho={rho}, theta={theta}, n={n}, t={t}): "
            f"gamma={gamma:.4f}, s0={s0}, K={K}, theta*K/gamma={C:.2f}"
        )


def main():
    verify_step5_cases()
    verify_theorem2_lower_bound()
    verify_theorem3_lower_bound()
    verify_corollary1b_and_crossover()
    print("\nALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
