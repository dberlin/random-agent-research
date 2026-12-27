"""
Literal elementary-instruction verification for:
  "Register-Access Trade-Offs and Exact Two-Register Tightness
   for Catalytic Register Programs"

Verifies over exact arithmetic (fractions.Fraction and Z/pZ):
  1. Theorem 1: Monomials x^{k(t-1)+1} and arbitrary dense degree-d polynomials
     using t registers and L = 2*ceil((d-1)/(t-1)) + 2 accesses.
  2. Theorem 2: Non-compositional monomial families L = 6 (x^{3t-2}) and
     L = 8 (x^{4t-3}) for t = 2..6, sporadic prime check (p = 47 at t = 3),
     general L = 2k root-of-unity family (k = 3 over F_19 with zeta = 7,
     k = 4 over F_17 with zeta = 4), and affine-rescaled k = 4 over F_47.
  3. Theorem 3: Converse Vandermonde walk for t = 2, L = 2..6 over Q and F_7,
     plus the sharp characteristic-p boundary (x^p in 2 accesses over F_p).
  4. Catalytic nesting: 2-level nesting of Vinciguerra's L = 4 program for
     t = 4 registers, L = 16 accesses computing x^{35}.
"""

from fractions import Fraction
from math import comb, factorial
import random


# ==============================================================================
# Exact univariate polynomial helpers over Q (fractions.Fraction)
# ==============================================================================

def poly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, pi in enumerate(p):
        if pi == 0:
            continue
        for j, qj in enumerate(q):
            res[i + j] += pi * qj
    return res


def poly_pow(p, e):
    res = [Fraction(1)]
    for _ in range(e):
        res = poly_mul(res, p)
    return res


def poly_int(p, c0):
    return [c0] + [p[i] / Fraction(i + 1) for i in range(len(p))]


def poly_eval(p, u):
    acc = Fraction(0)
    up = Fraction(1)
    for c in p:
        acc += c * up
        up *= u
    return acc


# ==============================================================================
# Literal Elementary Register-Program Simulator (Lemma 1)
# ==============================================================================
# State: [R_1, ..., R_{t-1}, R_0] (0-indexed: R[0]=R_1, ..., R[t-2]=R_{t-1}, R[t-1]=R_0).
# Each exp(x D) with D = a d_1 + b sum_{j=1}^{t-2} R_j d_{j+1} + P(R_1..R_{t-1}) d_0
# is executed literally as:
#   1. Psi      (t-1 strictly unitriangular elementary register-only instructions, 0 accesses)
#   2. R_1 <- R_1 + a * x  (1 input access)
#   3. Psi^{-1} (t-1 strictly unitriangular elementary register-only instructions, 0 accesses)

def apply_psi(R_vals, a, b, c_terms, t_cat, sign=+1):
    """
    Apply Psi (sign=+1, s = -R_1/a, Z_1(0) = R_1) or Psi^{-1} (sign=-1, s = +R_1/a, Z_1(0) = 0).
    Updates R_0, R_{t-1}, ..., R_2 in reverse order so each update depends ONLY on strictly
    earlier registers (elementary register-only instructions, R_0 passive).
    """
    R = list(R_vals)
    s_val = -sign * R[0] / a

    Z1_0 = R[0] if sign == +1 else Fraction(0)
    Z = [[Z1_0, a]]
    for j in range(1, t_cat):
        bZ = [b * coeff for coeff in Z[j - 1]]
        Z.append(poly_int(bZ, R[j]))

    dR0_poly = [Fraction(0)]
    for coeff, factors in c_terms:
        if coeff == 0:
            continue
        term = [coeff]
        for r_idx, pw in factors:
            term = poly_mul(term, poly_pow(Z[r_idx], pw))
        if len(term) > len(dR0_poly):
            dR0_poly.extend([Fraction(0)] * (len(term) - len(dR0_poly)))
        for i, v in enumerate(term):
            dR0_poly[i] += v
    Z0 = poly_int(dR0_poly, R[t_cat])

    # Strictly elementary updates in reverse register order (R_0, R_{t-1}, ..., R_2)
    new_R = list(R)
    new_R[t_cat] = poly_eval(Z0, s_val)
    for j in range(t_cat - 1, 0, -1):
        new_R[j] = poly_eval(Z[j], s_val)
    return new_R


def run_literal_program(R_init, x_val, steps, t_cat, const_shift=Fraction(0)):
    """Execute a sequence of conjugated steps [(a, b, c_terms), ...] and optional R_0 += const_shift."""
    R = list(R_init)
    accesses = 0
    if const_shift != 0:
        R[t_cat] += const_shift
    for a, b, c_terms in steps:
        R = apply_psi(R, a, b, c_terms, t_cat, sign=+1)
        R[0] = R[0] + a * x_val
        accesses += 1
        R = apply_psi(R, a, b, c_terms, t_cat, sign=-1)
    return R, accesses


# ==============================================================================
# 1. Verify Theorem 1 (Monomials + Arbitrary Dense Polynomial)
# ==============================================================================

def verify_theorem_1(rng):
    print("=== 1. Theorem 1: Monomials and Arbitrary Dense Polynomials ===")
    for t, k in [(2, 2), (3, 2), (3, 3), (4, 3), (4, 4), (5, 3)]:
        t_cat = t - 1
        r = k + 1
        S = Fraction(r)
        u = [Fraction(j) for j in range(r)] + [Fraction(0)]
        d = k * t_cat + 1
        c_tk = Fraction((-1) ** (k * t) * factorial(k), (factorial(t_cat) ** k) * d)
        steps = []
        for j in range(r):
            gamma_j = Fraction(((-1) ** (r - 1 - j)) * comb(r - 1, j)) / c_tk
            steps.append((S - u[j], Fraction(1), [(gamma_j, [(t_cat - 1, k)])]))
            steps.append((u[j + 1] - S, Fraction(-1), []))

        for _ in range(3):
            R_init = [Fraction(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(t)]
            x_val = Fraction(rng.randint(1, 5), rng.randint(1, 3)) * rng.choice([-1, 1])
            R_end, acc = run_literal_program(R_init, x_val, steps, t_cat)
            assert acc == 2 * k + 2, f"Expected {2*k+2} accesses, got {acc}"
            assert R_end[:t_cat] == R_init[:t_cat], f"Catalytic restoration failed for t={t}, k={k}"
            assert R_end[t_cat] - R_init[t_cat] == x_val ** d, f"Output mismatch for t={t}, k={k}"
        print(f"  [PASS] Monomial x^{d} with t={t}, k={k}, L={2*k+2} accesses (exact)")

    # Arbitrary dense degree-10 polynomial on t=4 registers, L=8 accesses
    t, t_cat, K = 4, 3, 3
    r = K + 1
    S = Fraction(r)
    u = [Fraction(j) for j in range(r)] + [Fraction(0)]
    poly_coeffs = {0: -13, 1: 3, 2: 5, 3: -7, 4: 2, 5: 11, 6: -1, 7: 4, 8: 9, 9: -2, 10: 6}

    step_c_terms = [[] for _ in range(r)]
    for m, target_c in poly_coeffs.items():
        if m == 0:
            continue
        q, rem = divmod(m - 1, t_cat)
        factors = []
        k_tot = 0
        denom_fact = 1
        if q > 0:
            factors.append((t_cat - 1, q))
            k_tot += q
            denom_fact *= factorial(t_cat) ** q
        if rem > 0:
            factors.append((rem - 1, 1))
            k_tot += 1
            denom_fact *= factorial(rem)
        produced = Fraction(((-1) ** (k_tot + m - 1)) * factorial(k_tot), denom_fact * m)
        scale = Fraction(target_c) / produced
        for j in range(k_tot + 1):
            gj = Fraction(((-1) ** (k_tot - j)) * comb(k_tot, j)) * scale
            step_c_terms[j].append((gj, factors))

    steps_poly = []
    for j in range(r):
        steps_poly.append((S - u[j], Fraction(1), step_c_terms[j]))
        steps_poly.append((u[j + 1] - S, Fraction(-1), []))

    for _ in range(5):
        R_init = [Fraction(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(t)]
        x_val = Fraction(rng.randint(-4, 4), rng.randint(1, 3))
        R_end, acc = run_literal_program(R_init, x_val, steps_poly, t_cat, const_shift=Fraction(poly_coeffs[0]))
        expected_val = sum(Fraction(c) * (x_val ** m) for m, c in poly_coeffs.items())
        assert acc == 8
        assert R_end[:t_cat] == R_init[:t_cat]
        assert R_end[t_cat] - R_init[t_cat] == expected_val
    print("  [PASS] Arbitrary dense deg-10 polynomial with t=4, L=8 accesses (5 random trials exact)")


# ==============================================================================
# 2. Verify Theorem 2 (L = 6 for x^{3t-2}, L = 8 for x^{4t-3})
# ==============================================================================

def verify_theorem_2(rng):
    print("=== 2. Theorem 2: Non-Compositional Families L = 6 and L = 8 ===")

    # Part 1: L = 6, k = 3, d = 3t - 2
    u6 = [Fraction(v) for v in (0, 2, -2, 0)]
    s6 = [Fraction(v) for v in (3, 4, 5)]
    for t in range(2, 7):
        m = t - 1
        d = 3 * t - 2
        expected_coeff = Fraction(factorial(2 * m) * (24 - 12 * ((-1) ** (m + 1))),
                                  (factorial(m) ** 2) * factorial(3 * m + 1))
        steps = []
        for j in range(3):
            steps.append((s6[j] - u6[j], Fraction(1), [(Fraction(1), [(m - 1, 3)])]))
            steps.append((u6[j + 1] - s6[j], Fraction(-1), [(Fraction(-1), [(m - 1, 3)])]))

        for _ in range(3):
            R_init = [Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(t)]
            x_val = Fraction(rng.randint(1, 4), rng.randint(1, 3)) * rng.choice([-1, 1])
            R_end, acc = run_literal_program(R_init, x_val, steps, m)
            assert acc == 6
            assert R_end[:m] == R_init[:m]
            assert R_end[m] - R_init[m] == expected_coeff * (x_val ** d)
        print(f"  [PASS] L=6, t={t} -> x^{d} (exact coeff = {expected_coeff})")

    # Part 2: L = 8, k = 4, d = 4t - 3
    u8 = [Fraction(v) for v in (0, -4, -3, 1, 0)]
    s8 = [Fraction(v) for v in (2, -10, 10, 22)]
    for t in range(2, 7):
        m = t - 1
        d = 4 * t - 3
        num = ((-1) ** (m + 1)) * 31680 * factorial(3 * m) * factorial(m) + 11520 * (factorial(2 * m) ** 2)
        expected_coeff = Fraction(num, (factorial(m) ** 4) * factorial(4 * m + 1))
        assert expected_coeff != 0
        steps = []
        for j in range(4):
            steps.append((s8[j] - u8[j], Fraction(1), [(Fraction(1), [(m - 1, 4)])]))
            steps.append((u8[j + 1] - s8[j], Fraction(-1), [(Fraction(-1), [(m - 1, 4)])]))

        for _ in range(3):
            R_init = [Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(t)]
            x_val = Fraction(rng.randint(1, 4), rng.randint(1, 3)) * rng.choice([-1, 1])
            R_end, acc = run_literal_program(R_init, x_val, steps, m)
            assert acc == 8
            assert R_end[:m] == R_init[:m]
            assert R_end[m] - R_init[m] == expected_coeff * (x_val ** d)
        if t == 3:
            assert expected_coeff.numerator % 47 == 0, "Expected sporadic prime 47 at t=3"
        print(f"  [PASS] L=8, t={t} -> x^{d} (exact coeff = {expected_coeff})")


# ==============================================================================
# 2b. Literal Elementary-Instruction Simulator over F_p (Theorem 2(3) & Rescaling)
# ==============================================================================

def poly_mul_mod(p_poly, q_poly, p):
    res = [0] * (len(p_poly) + len(q_poly) - 1)
    for i, pi in enumerate(p_poly):
        if pi == 0:
            continue
        for j, qj in enumerate(q_poly):
            res[i + j] = (res[i + j] + pi * qj) % p
    return res


def poly_pow_mod(p_poly, e, p):
    res = [1]
    for _ in range(e):
        res = poly_mul_mod(res, p_poly, p)
    return res


def poly_int_mod(p_poly, c0, p):
    return [c0 % p] + [(p_poly[i] * pow(i + 1, p - 2, p)) % p for i in range(len(p_poly))]


def poly_eval_mod(p_poly, u, p):
    acc = 0
    up = 1
    for c in p_poly:
        acc = (acc + c * up) % p
        up = (up * u) % p
    return acc


def apply_psi_mod_p(R_vals, a, b, c_terms, t_cat, p, sign=+1):
    R = [v % p for v in R_vals]
    a_inv = pow(a % p, p - 2, p)
    s_val = (-sign * R[0] * a_inv) % p

    Z1_0 = R[0] if sign == +1 else 0
    Z = [[Z1_0, a % p]]
    for j in range(1, t_cat):
        bZ = [(b * coeff) % p for coeff in Z[j - 1]]
        Z.append(poly_int_mod(bZ, R[j], p))

    dR0_poly = [0]
    for coeff, factors in c_terms:
        c_mod = coeff % p
        if c_mod == 0:
            continue
        term = [c_mod]
        for r_idx, pw in factors:
            term = poly_mul_mod(term, poly_pow_mod(Z[r_idx], pw, p), p)
        if len(term) > len(dR0_poly):
            dR0_poly.extend([0] * (len(term) - len(dR0_poly)))
        for i, v in enumerate(term):
            dR0_poly[i] = (dR0_poly[i] + v) % p
    Z0 = poly_int_mod(dR0_poly, R[t_cat], p)

    new_R = list(R)
    new_R[t_cat] = poly_eval_mod(Z0, s_val, p)
    for j in range(t_cat - 1, 0, -1):
        new_R[j] = poly_eval_mod(Z[j], s_val, p)
    return new_R


def run_literal_program_mod_p(R_init, x_val, steps, t_cat, p):
    R = [v % p for v in R_init]
    accesses = 0
    for a, b, c_terms in steps:
        assert a % p != 0, "Zero slope mod p!"
        R = apply_psi_mod_p(R, a, b, c_terms, t_cat, p, sign=+1)
        R[0] = (R[0] + a * x_val) % p
        accesses += 1
        R = apply_psi_mod_p(R, a, b, c_terms, t_cat, p, sign=-1)
    return R, accesses


def verify_theorem_2_finite_fields(rng):
    print("=== 2b. Theorem 2(3) Root-of-Unity L=2k & Rescaled k=4 over F_47 ===")

    # 1. Root-of-unity L = 2k family:
    #    (a) k = 3 over F_19 with zeta = 7, t = 3 (d = 7, L = 6)
    #    (b) k = 4 over F_17 with zeta = 4, t = 3 (d = 9, L = 8)
    for k, p, zeta, t in [(3, 19, 7, 3), (4, 17, 4, 3)]:
        assert pow(zeta, k, p) == 1
        assert all(pow(zeta, r, p) != 1 for r in range(1, k))
        m = t - 1
        d = k * m + 1
        # Compute I(C) mod p and pick C in F_p^* with I(C) != 0
        def I_mod_p(C_val):
            inv_denom = pow((factorial(m) ** k) * factorial(d), p - 2, p)
            tot = 0
            for q in range(1, k):
                term = (comb(k, q) * (1 - pow(zeta, q, p)) * ((-1) ** (q * (m + 1)))
                        * factorial(m * (k - q)) * factorial(m * q) * pow(C_val, k - q, p)) % p
                tot = (tot + term) % p
            return (k * inv_denom * tot) % p

        C = next(c for c in range(1, p) if I_mod_p(c) != 0)
        coeff = I_mod_p(C)
        scale = pow(coeff, p - 2, p)

        u = [(pow(zeta, j, p) - 1) % p for j in range(k)] + [0]
        # Pick B in F_p so all 2k slopes are nonzero mod p
        B = next(
            b_val for b_val in range(p)
            if all(((b_val + C * pow(zeta, j, p)) - u[j]) % p != 0
                   and (u[j + 1] - (b_val + C * pow(zeta, j, p))) % p != 0
                   for j in range(k))
        )
        s = [(B + C * pow(zeta, j, p)) % p for j in range(k)]
        steps = []
        for j in range(k):
            steps.append(((s[j] - u[j]) % p, 1, [(scale, [(m - 1, k)])]))
            steps.append(((u[j + 1] - s[j]) % p, p - 1, [(p - scale, [(m - 1, k)])]))

        for _ in range(10):
            R_init = [rng.randrange(p) for _ in range(t)]
            x_val = rng.randrange(p)
            R_end, acc = run_literal_program_mod_p(R_init, x_val, steps, m, p)
            assert acc == 2 * k
            assert R_end[:m] == R_init[:m]
            assert (R_end[m] - R_init[m]) % p == pow(x_val, d, p)
        print(f"  [PASS] Root-of-unity F_{p} (zeta={zeta}): k={k}, t={t}, L={2*k} -> x^{d} (B={B}, C={C}, 10 trials exact)")

    # 2. Affine-rescaled k = 4 tuple over F_47 (eliminating sporadic prime p = 47 at t = 3!)
    p, t, m, d = 47, 3, 2, 9
    u8 = [0, -4, -3, 1, 0]
    s8 = [2, -10, 10, 22]
    inv_denom = pow((factorial(m) ** 4) * factorial(d), p - 2, p)

    def I4_mod_p(C_val):
        num = (((-1) ** (m + 1)) * (30720 * pow(C_val, 3, p) + 960 * C_val) * factorial(3 * m) * factorial(m)
               + 11520 * pow(C_val, 2, p) * (factorial(2 * m) ** 2)) % p
        return (num * inv_denom) % p

    assert I4_mod_p(1) == 0, "Unscaled C=1 should degenerate mod 47"
    C = next(c for c in range(1, p) if I4_mod_p(c) != 0)
    scale = pow(I4_mod_p(C), p - 2, p)
    B = next(
        b_val for b_val in range(p)
        if all(((b_val + C * s8[j]) - u8[j]) % p != 0
               and (u8[j + 1] - (b_val + C * s8[j])) % p != 0
               for j in range(4))
    )
    steps = []
    for j in range(4):
        sj = (B + C * s8[j]) % p
        steps.append(((sj - u8[j]) % p, 1, [(scale, [(m - 1, 4)])]))
        steps.append(((u8[j + 1] - sj) % p, p - 1, [(p - scale, [(m - 1, 4)])]))

    for _ in range(10):
        R_init = [rng.randrange(p) for _ in range(t)]
        x_val = rng.randrange(p)
        R_end, acc = run_literal_program_mod_p(R_init, x_val, steps, m, p)
        assert acc == 8
        assert R_end[:m] == R_init[:m]
        assert (R_end[m] - R_init[m]) % p == pow(x_val, d, p)
    print(f"  [PASS] Rescaled k=4 over F_47 (t=3, L=8 -> x^9): eliminates sporadic p=47 (B={B}, C={C}, 10 trials exact)")


# ==============================================================================
# 3. Verify Theorem 3 (t = 2 Converse Walk over Q and F_7 + char p Boundary)
# ==============================================================================

def vandermonde_inverse_Q(nodes):
    """Compute inverse W of V_{i,j} = nodes[j]^i over Q using exact Gaussian elimination."""
    L = len(nodes)
    M = [[nodes[j] ** i for j in range(L)] + [Fraction(1 if i == k else 0) for k in range(L)] for i in range(L)]
    for col in range(L):
        piv = next(r for r in range(col, L) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv_p = Fraction(1) / M[col][col]
        M[col] = [v * inv_p for v in M[col]]
        for r in range(L):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(2 * L)]
    # W[j][m] = weight w_{j,m} so sum_j w_{j,m} nodes[j]^i = delta_{i,m}
    return [row[L:] for row in M]


def vandermonde_inverse_Fp(nodes, p):
    """Compute inverse W of V_{i,j} = nodes[j]^i mod p using exact Gaussian elimination."""
    L = len(nodes)
    M = [[pow(nodes[j], i, p) for j in range(L)] + [1 if i == k else 0 for k in range(L)] for i in range(L)]
    for col in range(L):
        piv = next(r for r in range(col, L) if M[r][col] % p != 0)
        M[col], M[piv] = M[piv], M[col]
        inv_p = pow(M[col][col], p - 2, p)
        M[col] = [(v * inv_p) % p for v in M[col]]
        for r in range(L):
            if r != col and M[r][col] % p != 0:
                f = M[r][col]
                M[r] = [(M[r][c] - f * M[col][c]) % p for c in range(2 * L)]
    return [row[L:] for row in M]


def verify_theorem_3(rng):
    print("=== 3. Theorem 3: t = 2 Converse Walk (Q and F_7) & char-p Boundary ===")
    # Over Q for L = 2..6
    for L in range(2, 7):
        nodes = [Fraction(j) for j in range(L)]
        W = vandermonde_inverse_Q(nodes)
        coeffs = [Fraction(rng.randint(-7, 7), rng.randint(1, 3)) for _ in range(L)]
        for _ in range(5):
            R_init = Fraction(rng.randint(-5, 5), rng.randint(1, 3))
            R0_init = Fraction(rng.randint(-5, 5), rng.randint(1, 3))
            x_val = Fraction(rng.randint(-4, 4), rng.randint(1, 3))
            R, R0 = R_init, R0_init
            accesses = 0
            for j in range(L):
                if j > 0:
                    R = R + (nodes[j] - nodes[j - 1]) * x_val
                    accesses += 1
                # Register-only update R0 <- R0 + P_j(R)
                R0 = R0 + sum(coeffs[m] * W[j][m] * (R ** m) for m in range(L))
            # Final access restores R
            R = R - nodes[L - 1] * x_val
            accesses += 1
            expected = sum(coeffs[m] * (x_val ** m) for m in range(L))
            assert accesses == L
            assert R == R_init
            assert R0 - R0_init == expected
        print(f"  [PASS] Q: t=2, L={L} computes arbitrary deg-{L-1} polynomial (5 random trials exact)")

    # Over F_7 for L = 2..6 (exhaustive over all (tau, x) in F_7^2)
    p = 7
    for L in range(2, 7):
        nodes = list(range(L))
        W = vandermonde_inverse_Fp(nodes, p)
        coeffs = [rng.randint(0, p - 1) for _ in range(L)]
        for tau in range(p):
            for x_val in range(p):
                R, R0 = tau, 0
                accesses = 0
                for j in range(L):
                    if j > 0:
                        R = (R + (nodes[j] - nodes[j - 1]) * x_val) % p
                        accesses += 1
                    R0 = (R0 + sum(coeffs[m] * W[j][m] * pow(R, m, p) for m in range(L))) % p
                R = (R - nodes[L - 1] * x_val) % p
                accesses += 1
                expected = sum(coeffs[m] * pow(x_val, m, p) for m in range(L)) % p
                assert accesses == L
                assert R == tau
                assert R0 == expected
        print(f"  [PASS] F_7: t=2, L={L} computes arbitrary deg-{L-1} polynomial (all 49 pairs exact)")

    # Sharp char-p boundary: x^p in L = 2 accesses over F_p
    for p in (3, 5, 7):
        for tau in range(p):
            for x_val in range(p):
                R, R0 = tau, 0
                R0 = (R0 - pow(R, p, p)) % p
                R = (R + x_val) % p          # access 1
                R0 = (R0 + pow(R, p, p)) % p
                R = (R - x_val) % p          # access 2
                assert R == tau
                assert R0 == pow(x_val, p, p)
    print("  [PASS] Sharp char-p boundary: (R+x)^p - R^p = x^p in L=2 accesses for p in {3,5,7}")


# ==============================================================================
# 4. Verify Catalytic Nesting (t = 4, L = 16 -> x^{35})
# ==============================================================================

def vinciguerra_L4_steps(t):
    """
    Vinciguerra's L = 4, t-register program computing x^{2t-1}:
    r = 2, u = (0, 1, 0), s = (2, 3), a = (2, -1, 2, -3), P_{2j-1} = +R_{t-1}^2, P_{2j} = -R_{t-1}^2.
    Here E_2(alpha, beta) = 2 * alpha * beta * u_2 * (s_2 - s_1) = 2 * alpha * beta.
    Integral: 2 * (-1)^{m+1} * (m!)^2 / ((m!)^2 * (2m+1)!) = 2 * (-1)^t / (2t-1)!.
    """
    m = t - 1
    d = 2 * t - 1
    coeff = Fraction(2 * ((-1) ** t), factorial(d))
    scale = Fraction(1) / coeff
    u = [Fraction(0), Fraction(1), Fraction(0)]
    s = [Fraction(2), Fraction(3)]
    steps = []
    for j in range(2):
        steps.append((s[j] - u[j], Fraction(1), [(scale, [(m - 1, 2)])]))
        steps.append((u[j + 1] - s[j], Fraction(-1), [(-scale, [(m - 1, 2)])]))
    return steps


def verify_catalytic_nesting(rng):
    print("=== 4. Catalytic Nesting: t = 4, L = 16 -> x^{35} ===")
    # Outer program: t = 4 registers [R_1, R_2, R_3, R_0], L = 4 accesses to y = x^5 -> y^7 = x^{35}.
    # Inner program: t_in = 3 registers [R_2, R_3, R_1] (R_1 is passive output, R_2, R_3 catalytic),
    #                L = 4 accesses to x -> adds a_m * x^5 to R_1 while restoring R_2, R_3 and not touching R_0!
    outer_steps = vinciguerra_L4_steps(4)
    inner_steps_unit = vinciguerra_L4_steps(3)

    for _ in range(3):
        R_init = [Fraction(rng.randint(-3, 3), rng.randint(1, 2)) for _ in range(4)]
        x_val = Fraction(rng.randint(1, 3), rng.randint(1, 2)) * rng.choice([-1, 1])

        R = list(R_init)
        total_accesses = 0
        for a_out, b_out, c_out in outer_steps:
            # 1. Outer Psi on [R_1, R_2, R_3, R_0]
            R = apply_psi(R, a_out, b_out, c_out, t_cat=3, sign=+1)
            # 2. Replace outer access (R_1 += a_out * x^5) by inner 3-register L=4 program
            #    acting on [R_2, R_3, R_1] (leaving R_0 untouched!)
            scaled_inner = [
                (a_in, b_in, [(c * a_out, facs) for (c, facs) in c_in])
                for (a_in, b_in, c_in) in inner_steps_unit
            ]
            sub_state = [R[1], R[2], R[0]]  # [R_2, R_3, R_1]
            sub_end, sub_acc = run_literal_program(sub_state, x_val, scaled_inner, t_cat=2)
            R[1], R[2], R[0] = sub_end[0], sub_end[1], sub_end[2]
            total_accesses += sub_acc
            # 3. Outer Psi^{-1} on [R_1, R_2, R_3, R_0]
            R = apply_psi(R, a_out, b_out, c_out, t_cat=3, sign=-1)

        assert total_accesses == 16
        assert R[:3] == R_init[:3], "Outer catalytic registers not restored!"
        assert R[3] - R_init[3] == x_val ** 35, "Nested output != x^35!"
    print("  [PASS] 2-level catalytic nesting: t=4, L=16 computes x^35 (3 random trials exact)")


def main():
    rng = random.Random(20261227)
    verify_theorem_1(rng)
    verify_theorem_2(rng)
    verify_theorem_2_finite_fields(rng)
    verify_theorem_3(rng)
    verify_catalytic_nesting(rng)
    print("\nALL LITERAL ELEMENTARY-INSTRUCTION VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
