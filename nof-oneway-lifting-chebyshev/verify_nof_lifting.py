#!/usr/bin/env python3
"""
Verification script for:
"Domain-Independent, Complexity-Sensitive Randomized Lifting for One-Way
Number-on-Forehead Communication"

Verifies:
  1. Lemma 5: Truncated Chebyshev approximation P_{2L}(t) of |t| on [-1, 1]
     and bivariate polynomial Q(u, v) = 4 P_{2L}((sqrt(u)+sqrt(v))/2) P_{2L}((sqrt(u)-sqrt(v))/2):
       - P_{2L} uniform error <= 2 / (pi * (2L + 1)) and ||P_{2L}||_{l1} <= (1 + sqrt(2))^{2L} (L=1..15);
       - Q(u, v) is a polynomial in (u, v) of degree <= 2L with ||Q||_{l1} <= 4 (1 + sqrt(2))^{4L}
         and pointwise error |Q(u, v) - |u - v|| <= a (u + v) + (4/a + 4) delta^2 (L=1..6).
  2. Lemma 4: Exact brute-force GIP_{q,r}^k distributions vs. analytical character-sum
     formulas and uniformity bound eta = (q - 1) * ((k - 1) / q)^r.
  3. Lemma 2: Strong LP duality for prt_eps^1(f) via exact HiGHS LP solves on
     INDEX_3, EQ_4, and random matrices with |Y| >> q.
  4. Lemma 1: Dyadic-interval inequality ceil(log2(ceil(x) + 1)) < log2(x) + 2
     across dyadic boundaries and dense grid for x > 1/2.
  5. Theorem 1 (Quadratic sqrt(V) bound): Explicit constant grid across (k, q, V, M)
     verifying eta <= Delta_disc <= 1/(256 V R) < 1/80, Lambda(C, H) <= 1 + M/(12 V),
     and V_tilde / Lambda >= V / 2 for all M >= 0.
"""

from itertools import product
import math
import numpy as np
from numpy.polynomial.chebyshev import Chebyshev
from scipy.optimize import linprog


def cheb_abs_poly_coeffs(L: int) -> np.ndarray:
    """Return monomial coefficients [c_0, c_1, ..., c_{2L}] of P_{2L}(t)."""
    cheb_coeffs = np.zeros(2 * L + 1)
    cheb_coeffs[0] = 2.0 / math.pi
    for m in range(1, L + 1):
        cheb_coeffs[2 * m] = (4.0 / math.pi) * ((-1) ** (m + 1)) / (4 * m * m - 1)
    C = Chebyshev(cheb_coeffs)
    return C.convert(kind=np.polynomial.Polynomial).coef


def expand_bivariate_Q(L: int) -> np.ndarray:
    """
    Compute exact bivariate polynomial coefficients Q_{a,b} (0 <= a, b <= 2L) of
      Q(u, v) = 4 P_{2L}((sqrt(u)+sqrt(v))/2) P_{2L}((sqrt(u)-sqrt(v))/2)
    by expanding in s = sqrt(u), t = sqrt(v) and verifying all odd powers vanish.
    """
    c = cheb_abs_poly_coeffs(L)
    # Build bivariate polynomial in (s, t) of degree <= 4L
    S = np.zeros((4 * L + 1, 4 * L + 1), dtype=np.float64)
    for j in range(L + 1):
        cj = c[2 * j]
        # ((s + t) / 2)^{2j}
        p_plus = np.zeros((2 * j + 1, 2 * j + 1))
        for p in range(2 * j + 1):
            p_plus[p, 2 * j - p] = math.comb(2 * j, p) / (2.0 ** (2 * j))
        for ell in range(L + 1):
            cl = c[2 * ell]
            # ((s - t) / 2)^{2ell}
            p_minus = np.zeros((2 * ell + 1, 2 * ell + 1))
            for q in range(2 * ell + 1):
                p_minus[q, 2 * ell - q] = math.comb(2 * ell, q) * ((-1) ** (2 * ell - q)) / (2.0 ** (2 * ell))
            # Multiply p_plus and p_minus
            for p in range(2 * j + 1):
                for q in range(2 * ell + 1):
                    S[p + q, (2 * j - p) + (2 * ell - q)] += 4.0 * cj * cl * p_plus[p, 2 * j - p] * p_minus[q, 2 * ell - q]

    # Verify all odd powers in s or t vanish
    max_odd = 0.0
    for i in range(4 * L + 1):
        for j in range(4 * L + 1):
            if (i % 2 == 1) or (j % 2 == 1):
                max_odd = max(max_odd, abs(S[i, j]))
    assert max_odd < 1e-10, f"Non-vanishing odd power in Q at L={L}: {max_odd}"

    # Extract coefficients Q[a, b] of u^a v^b = s^{2a} t^{2b}
    Q = S[0::2, 0::2]
    # Verify total degree <= 2L
    for a in range(Q.shape[0]):
        for b in range(Q.shape[1]):
            if a + b > 2 * L:
                assert abs(Q[a, b]) < 1e-10, f"Degree > 2L term at L={L}: Q[{a},{b}]={Q[a,b]}"
    return Q


def check_lemma5_chebyshev_and_Q() -> None:
    print("=== CHECK 1: Lemma 5 (Chebyshev P_{2L} and bivariate polynomial Q(u,v)) ===")
    ts = np.linspace(-1.0, 1.0, 20001)
    base = 1.0 + math.sqrt(2.0)
    max_ratio_P = 0.0
    for L in range(1, 16):
        coef = cheb_abs_poly_coeffs(L)
        vals = np.polyval(coef[::-1], ts)
        err = float(np.max(np.abs(np.abs(ts) - vals)))
        err_bound = 2.0 / (math.pi * (2 * L + 1))
        assert err <= err_bound + 1e-12, f"Uniform error bound failed at L={L}: {err} > {err_bound}"

        l1_norm = float(np.sum(np.abs(coef)))
        l1_bound = base ** (2 * L)
        max_ratio_P = max(max_ratio_P, l1_norm / l1_bound)
        assert l1_norm <= l1_bound + 1e-9, f"L1 bound failed at L={L}: {l1_norm} > {l1_bound}"
        if L in (1, 2, 5, 10, 15):
            print(
                f"  P_{2*L:2d}: err={err:.6f} <= {err_bound:.6f} | "
                f"||P||_1={l1_norm:.4e} <= {l1_bound:.4e} (ratio={l1_norm/l1_bound:.4f})"
            )

    # Check bivariate Q(u, v) for L = 1..6 on simplex u, v >= 0, u + v <= 1
    a_param = 1.0 / 32.0
    grid = np.linspace(0.0, 1.0, 101)
    us, vs = [], []
    for u in grid:
        for v in grid:
            if u + v <= 1.0 + 1e-12:
                us.append(u)
                vs.append(v)
    us = np.array(us)
    vs = np.array(vs)
    As = us + vs
    target = np.abs(us - vs)

    for L in range(1, 7):
        Q = expand_bivariate_Q(L)
        l1_Q = float(np.sum(np.abs(Q)))
        l1_Q_bound = 4.0 * (base ** (4 * L))
        assert l1_Q <= l1_Q_bound + 1e-8, f"||Q||_1 bound failed at L={L}: {l1_Q} > {l1_Q_bound}"

        # Evaluate Q(u, v) on the simplex
        vals = np.zeros_like(us)
        for a_idx in range(2 * L + 1):
            for b_idx in range(2 * L + 1 - a_idx):
                if Q[a_idx, b_idx] != 0.0:
                    vals += Q[a_idx, b_idx] * (us ** a_idx) * (vs ** b_idx)

        delta = 2.0 / (math.pi * (2 * L + 1))
        err_vec = np.abs(vals - target)
        rhs_vec = a_param * As + 132.0 * (delta ** 2)
        max_excess = float(np.max(err_vec - rhs_vec))
        assert max_excess <= 1e-10, f"Pointwise Q bound failed at L={L}: excess={max_excess}"
        print(
            f"  Q (L={L}, deg<={2*L:2d}): ||Q||_1={l1_Q:.4e} <= 4(1+sqrt2)^(4L)={l1_Q_bound:.4e} | "
            f"max(|Q-|u-v|| - (A/32+132*delta^2)) = {max_excess:.4e} <= 0"
        )
    print(f"  PASS: All P_{{2L}} (L=1..15) and Q(u,v) (L=1..6) checks passed (max P ratio={max_ratio_P:.4f}).")


def check_lemma4_gip() -> None:
    print("\n=== CHECK 2: Lemma 4 (Exact brute-force GIP_{q,r}^k distributions) ===")
    cases = [(5, 2, 2), (7, 2, 2), (5, 3, 1)]
    for q, k, r in cases:
        counts = [0] * q
        total = q ** (k * r)
        for coords in product(range(q), repeat=k * r):
            val = 0
            for i in range(r):
                prod_i = 1
                for j in range(k):
                    prod_i = (prod_i * coords[j * r + i]) % q
                val = (val + prod_i) % q
            counts[val] += 1

        alpha = 1.0 - (1.0 - 1.0 / q) ** (k - 1)
        exact_q_p0 = 1.0 + (q - 1) * (alpha ** r)
        exact_q_px = 1.0 - (alpha ** r)
        eta = (q - 1) * (((k - 1) / q) ** r)

        for x in range(q):
            emp_q_px = q * counts[x] / total
            expected = exact_q_p0 if x == 0 else exact_q_px
            assert abs(emp_q_px - expected) < 1e-12
            assert abs(emp_q_px - 1.0) <= eta + 1e-12
        print(
            f"  (q={q}, k={k}, r={r}, |X|={total:5d}): EXACT match to 1e-12 | "
            f"q*Pr[0]={exact_q_p0:.6f}, q*Pr[1]={exact_q_px:.6f}, eta={eta:.6f}"
        )
    print("  PASS: All brute-force GIP distributions matched analytical formulas.")


def solve_prt1_primal_dual(f_mat: np.ndarray, eps: float):
    Y, q = f_mat.shape
    H = 1 << q
    n_vars = H + H * Y
    c = np.zeros(n_vars)
    c[:H] = 1.0

    A_ub = np.zeros((H * Y + Y * q, n_vars))
    b_ub = np.zeros(H * Y + Y * q)
    row = 0
    for h in range(H):
        for y in range(Y):
            A_ub[row, h] = -1.0
            A_ub[row, H + h * Y + y] = 1.0
            row += 1
    for y in range(Y):
        for x in range(q):
            for h in range(H):
                if ((h >> x) & 1) == f_mat[y, x]:
                    A_ub[row, H + h * Y + y] = -1.0
            b_ub[row] = -(1.0 - eps)
            row += 1

    A_eq = np.zeros((Y, n_vars))
    b_eq = np.ones(Y)
    for y in range(Y):
        for h in range(H):
            A_eq[y, H + h * Y + y] = 1.0

    res_p = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    assert res_p.success, f"Primal LP failed: {res_p.message}"

    n_alpha = H * Y
    n_mu = Y * q
    n_d = n_alpha + n_mu + Y
    c_d = np.zeros(n_d)
    c_d[n_alpha : n_alpha + n_mu] = -(1.0 - eps)
    c_d[n_alpha + n_mu :] = -1.0

    A_d = np.zeros((H + H * Y, n_d))
    b_d = np.zeros(H + H * Y)
    for h in range(H):
        for y in range(Y):
            A_d[h, h * Y + y] = 1.0
        b_d[h] = 1.0
    r_idx = H
    for h in range(H):
        for y in range(Y):
            A_d[r_idx, h * Y + y] = -1.0
            A_d[r_idx, n_alpha + n_mu + y] = 1.0
            for x in range(q):
                if ((h >> x) & 1) == f_mat[y, x]:
                    A_d[r_idx, n_alpha + y * q + x] = 1.0
            r_idx += 1

    bounds_d = [(0, None)] * (n_alpha + n_mu) + [(None, None)] * Y
    res_d = linprog(c_d, A_ub=A_d, b_ub=b_d, bounds=bounds_d, method="highs")
    assert res_d.success, f"Dual LP failed: {res_d.message}"

    primal_val = float(res_p.fun)
    dual_val = float(-res_d.fun)
    mu = res_d.x[n_alpha : n_alpha + n_mu].reshape((Y, q))
    psi = res_d.x[n_alpha + n_mu :]

    max_lhs = 0.0
    for h in range(H):
        lhs = 0.0
        for y in range(Y):
            val = psi[y]
            for x in range(q):
                if ((h >> x) & 1) == f_mat[y, x]:
                    val += mu[y, x]
            if val > 0.0:
                lhs += val
        max_lhs = max(max_lhs, lhs)

    assert abs(primal_val - dual_val) < 1e-7
    assert max_lhs <= 1.0 + 1e-7
    return primal_val, float(np.sum(mu)), max_lhs


def check_lemma2_lp_duality() -> None:
    print("\n=== CHECK 3: Lemma 2 (Strong LP duality for prt_eps^1(f)) ===")
    rng = np.random.default_rng(20261227)
    index3 = np.array([[(y >> x) & 1 for x in range(3)] for y in range(8)], dtype=int)
    eq4 = np.eye(4, dtype=int)
    rand10x4 = rng.integers(0, 2, size=(10, 4))
    rand12x4 = rng.integers(0, 2, size=(12, 4))

    for name, mat in [
        ("INDEX_3 (8x3)", index3),
        ("EQ_4 (4x4)", eq4),
        ("Rand (10x4)", rand10x4),
        ("Rand (12x4)", rand12x4),
    ]:
        p14, M14, lhs14 = solve_prt1_primal_dual(mat, 1.0 / 4.0)
        print(f"  {name:14s}: prt_1/4={p14:.4f}, M(1/4)={M14:.4f}, dual_lhs={lhs14:.6f}")
    print("  PASS: Strong LP duality verified on all instances.")


def check_lemma1_dyadic() -> None:
    print("\n=== CHECK 4: Lemma 1 (Dyadic-interval rejection sampling bound) ===")
    xs = [
        0.5 + 1e-12,
        math.log(2.0),
        0.7,
        1.0 - 1e-12,
        1.0,
        1.0 + 1e-12,
        1.5,
        2.0 - 1e-12,
        2.0,
        2.0 + 1e-12,
        math.log(12.0),
    ]
    for k in range(0, 20):
        xs.extend([2**k - 1e-12, float(2**k), 2**k + 1e-12])
    xs.extend([0.5 + i * 0.001 for i in range(1, 10000)])

    worst_gap = -1e9
    worst_x = None
    checked = 0
    for x in xs:
        if x <= 0.5:
            continue
        lhs = math.ceil(math.log2(math.ceil(x) + 1))
        rhs = math.log2(x) + 2.0
        gap = lhs - rhs
        assert gap < 0.0
        if gap > worst_gap:
            worst_gap = gap
            worst_x = x
        checked += 1

    loss_13_14 = math.log2(math.log(12.0)) + 2.0
    assert loss_13_14 < 4.0
    print(
        f"  Checked {checked} points x > 0.5: worst (lhs - rhs) = {worst_gap:.6e} at x={worst_x:.12f} (< 0)."
    )
    print(f"  At eps=1/3, eps'=1/4: log2(ln(12)) + 2 = {loss_13_14:.6f} < 4.")
    print("  PASS: Lemma 1 dyadic-interval bound holds strictly everywhere.")


def check_theorem1_sqrt_constants() -> None:
    print("\n=== CHECK 5: Theorem 1 (Quadratic 82*sqrt(V) explicit constant grid) ===")
    log2_1ps2 = math.log2(1.0 + math.sqrt(2.0))
    a = 1.0 / 32.0
    b = 1.0 / 32.0

    count = 0
    max_eta = 0.0
    max_bracket_times_V = 0.0
    min_ratio_over_V = 1e9

    for k in [2, 3, 4, 5, 10]:
        for q in [2 * k + 1, 101, 1009, 100003]:
            den = math.log2(q / (k - 1.0))
            for V in [1.0, 1.001, 2.0, 10.0, 100.0, 1000.0, 1e6]:
                L = math.ceil(16.0 * math.sqrt(V))
                log2_R = 4.0 * L * log2_1ps2
                delta = 2.0 / (math.pi * (2 * L + 1))

                # Continuous lower bound on r (worst case)
                r = (2 ** (k - 1)) * (82.0 * math.sqrt(V) + math.log2(256.0 * q * V) + 6.0) / den
                log2_eta = math.log2(q - 1.0) - r * den
                eta = 2.0 ** log2_eta if log2_eta > -500 else 0.0
                log2_disc = math.log2(q - 1.0) - (r / (2 ** (k - 1))) * den

                # Verify Delta_disc <= 1 / (256 * V * R)
                log2_R_disc = log2_R + log2_disc
                assert log2_R_disc <= -math.log2(256.0 * V) + 1e-12, (
                    f"R*Delta_disc too large at (k={k},q={q},V={V})"
                )
                assert eta <= 1.0 / 80.0, f"eta={eta} > 1/80"

                # Bracket = ((1 + 4R + a)/2) * Delta_disc + 132 * delta^2 * (1 + eta/2)
                # Since 1 + a < 2R for all L >= 1, (1 + 4R + a)/2 * Delta_disc = (2 + (1+a)/(2R)) * R * Delta_disc
                R_disc = 2.0 ** log2_R_disc
                inv_R = 2.0 ** (-log2_R) if log2_R < 500 else 0.0
                term_disc = (2.0 + 0.5 * (1.0 + a) * inv_R) * R_disc
                term_cheb = 132.0 * (delta ** 2) * (1.0 + 0.5 * eta)
                bracket = term_disc + term_cheb
                assert bracket <= 1.0 / (12.0 * V), f"bracket*V = {bracket*V} > 1/12"

                max_eta = max(max_eta, eta)
                max_bracket_times_V = max(max_bracket_times_V, bracket * V)

                # Verify final ratio V_tilde / Lambda >= V / 2 for arbitrary M >= 0
                for M in [0.0, 0.01, 1.0, 12.0 * V, 1e6 * V]:
                    V_tilde = V + (1.0 / 12.0 - b - (5.0 / 6.0) * eta) * M
                    lam = 1.0 + M * bracket
                    ratio = V_tilde / lam
                    assert ratio >= 0.5 * V - 1e-12, f"ratio={ratio} < V/2 at M={M}"
                    min_ratio_over_V = min(min_ratio_over_V, ratio / V)
                count += 1

    print(
        f"  Checked {count} (k, q, V) grid points x 5 M-values ({5*count} checks): "
        f"max eta = {max_eta:.3e} < 1/80, "
        f"max(bracket * V) = {max_bracket_times_V:.6f} < 1/12 (0.083333), "
        f"min(V_tilde / (Lambda * V)) = {min_ratio_over_V:.6f} >= 0.5."
    )
    print("  PASS: All quadratic 82*sqrt(V) explicit constant checks passed.")


def main() -> None:
    check_lemma5_chebyshev_and_Q()
    check_lemma4_gip()
    check_lemma2_lp_duality()
    check_lemma1_dyadic()
    check_theorem1_sqrt_constants()
    print("\nALL VERIFICATION CHECKS PASSED (exit 0).")


if __name__ == "__main__":
    main()
