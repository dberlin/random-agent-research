#!/usr/bin/env python3
"""
Verification script for:
"Domain-Independent, Complexity-Sensitive Randomized Lifting for One-Way
Number-on-Forehead Communication"

Verifies:
  1. Lemma 5: Truncated Chebyshev approximation P_{2L}(t) of |t| on [-1, 1]
     (uniform error <= 2 / (pi * (2L + 1)) and monomial l1-norm <= (1 + sqrt(2))^{2L})
     for L = 1..15.
  2. Lemma 4: Exact brute-force GIP_{q,r}^k distributions vs. analytical character-sum
     formulas and uniformity bound eta = (q - 1) * ((k - 1) / q)^r.
  3. Lemma 2: Strong LP duality and convexity dual-mass bound
     M <= (prt_{eps2}^1(f) - prt_{eps1}^1(f)) / (eps1 - eps2) <= 12 * prt_{1/6}^1(f)
     via exact HiGHS LP solves on INDEX_3, EQ_4, and random matrices with |Y| >> q.
  4. Lemma 1: Dyadic-interval inequality ceil(log2(ceil(x) + 1)) < log2(x) + 2
     across dyadic boundaries and dense grid for x > 1/2.
  5. Theorem 1 / Step 6: Explicit constant grid (140 (k, q, M) points) verifying
     eta <= 0.1 and Lambda(C, H) <= 1.5 < 2, plus direct Theorem 1 formula check.
"""

from itertools import product
import math
import numpy as np
from numpy.polynomial.chebyshev import Chebyshev
from scipy.optimize import linprog


def check_lemma5_chebyshev() -> None:
    print("=== CHECK 1: Lemma 5 (Chebyshev approximation P_{2L} of |t|) ===")
    ts = np.linspace(-1.0, 1.0, 20001)
    base = 1.0 + math.sqrt(2.0)
    max_ratio = 0.0
    for L in range(1, 16):
        cheb_coeffs = np.zeros(2 * L + 1)
        cheb_coeffs[0] = 2.0 / math.pi
        for m in range(1, L + 1):
            cheb_coeffs[2 * m] = (4.0 / math.pi) * ((-1) ** (m + 1)) / (4 * m * m - 1)
        C = Chebyshev(cheb_coeffs)
        err = float(np.max(np.abs(np.abs(ts) - C(ts))))
        err_bound = 2.0 / (math.pi * (2 * L + 1))
        assert err <= err_bound + 1e-12, f"Uniform error bound failed at L={L}: {err} > {err_bound}"

        poly = C.convert(kind=np.polynomial.Polynomial)
        l1_norm = float(np.sum(np.abs(poly.coef)))
        l1_bound = base ** (2 * L)
        ratio = l1_norm / l1_bound
        max_ratio = max(max_ratio, ratio)
        assert l1_norm <= l1_bound + 1e-9, f"L1 bound failed at L={L}: {l1_norm} > {l1_bound}"
        if L in (1, 2, 5, 10, 15):
            print(
                f"  L={L:2d} (deg {2*L:2d}): err={err:.6f} <= {err_bound:.6f} | "
                f"||P||_1={l1_norm:.4e} <= {l1_bound:.4e} (ratio={ratio:.4f})"
            )
    print(f"  PASS: All L=1..15 passed (max ||P||_1 / (1+sqrt(2))^(2L) = {max_ratio:.4f}).")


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

        # Exact single-coordinate Fourier coefficient for a != 0:
        # alpha = 1 - (1 - 1/q)^{k-1} <= (k-1)/q
        alpha = 1.0 - (1.0 - 1.0 / q) ** (k - 1)
        exact_q_p0 = 1.0 + (q - 1) * (alpha ** r)
        exact_q_px = 1.0 - (alpha ** r)
        eta = (q - 1) * (((k - 1) / q) ** r)

        for x in range(q):
            emp_q_px = q * counts[x] / total
            expected = exact_q_p0 if x == 0 else exact_q_px
            assert abs(emp_q_px - expected) < 1e-12, (
                f"Mismatch at (q={q},k={k},r={r},x={x}): {emp_q_px} vs {expected}"
            )
            assert abs(emp_q_px - 1.0) <= eta + 1e-12, (
                f"Uniformity bound failed at (q={q},k={k},r={r},x={x})"
            )
        print(
            f"  (q={q}, k={k}, r={r}, |X|={total:5d}): EXACT match to 1e-12 | "
            f"q*Pr[0]={exact_q_p0:.6f}, q*Pr[1]={exact_q_px:.6f}, eta={eta:.6f}"
        )
    print("  PASS: All brute-force GIP distributions matched analytical formulas.")


def solve_prt1_primal_dual(f_mat: np.ndarray, eps: float):
    """
    Solve the primal and dual LP for prt_eps^1(f) for a total Boolean matrix
    f_mat of shape (|Y|, q).
    """
    Y, q = f_mat.shape
    H = 1 << q

    # Primal variables: [W_0..W_{H-1}, w_{0,0}..w_{H-1,Y-1}]
    n_vars = H + H * Y
    c = np.zeros(n_vars)
    c[:H] = 1.0

    # Inequalities:
    # (1) w_{h,y} - W_h <= 0  (H*Y constraints)
    # (2) -sum_{h: h(x)=f(y,x)} w_{h,y} <= -(1 - eps)  (Y*q constraints)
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

    # Equalities: sum_h w_{h,y} = 1  (Y constraints)
    A_eq = np.zeros((Y, n_vars))
    b_eq = np.ones(Y)
    for y in range(Y):
        for h in range(H):
            A_eq[y, H + h * Y + y] = 1.0

    res_p = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    assert res_p.success, f"Primal LP failed: {res_p.message}"

    # Dual variables: [alpha_{h,y} >= 0, mu_{y,x} >= 0, psi_y free]
    # Maximize (1 - eps) * sum mu_{y,x} + sum psi_y
    # s.t. sum_y alpha_{h,y} <= 1   for all h
    #      psi_y + sum_{x: h(x)=f(y,x)} mu_{y,x} - alpha_{h,y} <= 0   for all h, y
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

    # Explicitly verify dual constraint (1):
    # sum_y max(0, psi_y + sum_{x: h(x)=f(y,x)} mu_{y,x}) <= 1 for all h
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

    assert abs(primal_val - dual_val) < 1e-7, f"Duality gap: {primal_val} vs {dual_val}"
    assert max_lhs <= 1.0 + 1e-7, f"Dual constraint (1) violated: {max_lhs}"
    return primal_val, float(np.sum(mu)), max_lhs


def check_lemma2_lp_duality() -> None:
    print("\n=== CHECK 3: Lemma 2 (LP duality & convexity mass bound) ===")
    rng = np.random.default_rng(20261227)

    # 1. INDEX_3: |Y| = 8 > q = 3
    index3 = np.array([[(y >> x) & 1 for x in range(3)] for y in range(8)], dtype=int)
    # 2. EQ_4: 4 x 4 identity
    eq4 = np.eye(4, dtype=int)
    # 3. Random 10 x 4 (|Y| > q)
    rand10x4 = rng.integers(0, 2, size=(10, 4))
    # 4. Random 12 x 4 (|Y| >> q)
    rand12x4 = rng.integers(0, 2, size=(12, 4))

    instances = [
        ("INDEX_3 (8x3)", index3),
        ("EQ_4 (4x4)", eq4),
        ("Rand (10x4)", rand10x4),
        ("Rand (12x4)", rand12x4),
    ]
    for name, mat in instances:
        p16, _, lhs16 = solve_prt1_primal_dual(mat, 1.0 / 6.0)
        p14, M14, lhs14 = solve_prt1_primal_dual(mat, 1.0 / 4.0)
        convex_rhs = 12.0 * (p16 - p14)
        loose_rhs = 12.0 * p16
        assert M14 <= convex_rhs + 1e-6, f"Convexity bound failed on {name}: {M14} > {convex_rhs}"
        assert M14 <= loose_rhs + 1e-6, f"12*prt_{{1/6}} bound failed on {name}"
        print(
            f"  {name:14s}: prt_1/6={p16:.4f}, prt_1/4={p14:.4f}, "
            f"M(1/4)={M14:.4f} <= 12*(prt_1/6-prt_1/4)={convex_rhs:.4f} <= 12*prt_1/6={loose_rhs:.4f} "
            f"(dual_lhs={max(lhs16, lhs14):.6f})"
        )
    print("  PASS: Strong LP duality and convexity mass bound verified on all instances.")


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
        assert gap < 0.0, f"Inequality failed at x={x}: lhs={lhs}, rhs={rhs}"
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


def check_theorem1_constants() -> None:
    print("\n=== CHECK 5: Theorem 1 / Step 6 (140-point explicit constant grid) ===")
    log2_1ps2 = math.log2(1.0 + math.sqrt(2.0))
    count = 0
    max_eta = 0.0
    max_lambda = 0.0

    # Grid 1: 140 (k, q, M) points from Step 6 intermediate bound
    for k in [2, 3, 4, 5, 10]:
        for q in [2 * k + 1, 101, 1009, 100003]:
            for M in [0.01, 0.5, 1.0, 10.0, 100.0, 1000.0, 1e6]:
                L = max(1, math.ceil(2.0 * M))
                d = 2 * L
                delta = 2.0 / (math.pi * (d + 1))
                r = math.ceil(
                    (2 ** (k - 1))
                    * (5.2 * M + math.log2(3.0 * q * max(1.0, M)) + 3.0)
                    / math.log2(q / (k - 1))
                )
                log2_eta = math.log2(q - 1) - r * math.log2(q / (k - 1))
                eta = 2.0 ** log2_eta if log2_eta > -500 else 0.0
                log2_disc = math.log2(q - 1) - (r / (2 ** (k - 1))) * math.log2(q / (k - 1))
                log2_err_disc = math.log2(M) + d * log2_1ps2 + log2_disc
                err_disc = 2.0 ** log2_err_disc if log2_err_disc > -500 else 0.0
                err_cheb = delta * M * (1.0 + 0.5 * eta)
                lam = 1.0 + err_cheb + err_disc

                assert eta <= 0.1, f"eta={eta} > 0.1 at (k={k},q={q},M={M})"
                assert lam <= 1.5, f"Lambda={lam} > 1.5 at (k={k},q={q},M={M})"
                max_eta = max(max_eta, eta)
                max_lambda = max(max_lambda, lam)
                count += 1

    # Grid 2: Direct Theorem 1 formula in terms of P_{1/6} >= 1 and M in (0, 12*P_{1/6}]
    thm_count = 0
    max_thm_lam = 0.0
    for k in [2, 3, 5, 10]:
        for q in [2 * k + 1, 101, 10007]:
            for P16 in [1.0, 1.001, 2.0, 10.0, 100.0]:
                num = 63.0 * P16 + math.log2(36.0 * q * max(1.0, P16)) + 3.0
                den = math.log2(q / (k - 1.0))
                r = (2 ** (k - 1)) * num / den  # continuous lower bound (worst case)
                log2_eta = math.log2(q - 1) - r * den
                eta = 2.0 ** log2_eta if log2_eta > -500 else 0.0
                log2_disc = math.log2(q - 1) - (r / (2 ** (k - 1))) * den
                for frac in [1e-6, 0.01, 0.1, 0.5, 1.0]:
                    M = frac * 12.0 * P16
                    L = max(1, math.ceil(2.0 * M))
                    d = 2 * L
                    delta = 2.0 / (math.pi * (d + 1))
                    log2_err_disc = math.log2(M) + d * log2_1ps2 + log2_disc
                    err_disc = 2.0 ** log2_err_disc if log2_err_disc > -500 else 0.0
                    lam = 1.0 + delta * M * (1.0 + 0.5 * eta) + err_disc
                    assert eta <= 0.1 and lam < 2.0
                    max_thm_lam = max(max_thm_lam, lam)
                    thm_count += 1

    print(
        f"  Step-6 140-point grid ({count} points): max eta = {max_eta:.3e} <= 0.1, "
        f"max Lambda = {max_lambda:.6f} <= 1.5 < 2."
    )
    print(
        f"  Theorem-1 continuous lower-bound grid ({thm_count} points): "
        f"max Lambda = {max_thm_lam:.6f} < 2."
    )
    print("  PASS: All explicit constant checks passed.")


def main() -> None:
    check_lemma5_chebyshev()
    check_lemma4_gip()
    check_lemma2_lp_duality()
    check_lemma1_dyadic()
    check_theorem1_constants()
    print("\nALL VERIFICATION CHECKS PASSED (exit 0).")


if __name__ == "__main__":
    main()
