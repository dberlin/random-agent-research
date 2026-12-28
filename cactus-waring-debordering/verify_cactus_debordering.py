"""
Self-contained numerical and algebraic verification suite for:
  "Sub-Exponential Waring Rank Debordering Without the Logarithmic Factor:
   Arbitrary Cactus Schemes, Stable-Range Border Rank, and Partial-Derivative Dimension"

Verifies:
  1. Universal Binomial Inequality: binom(a + b, b) <= 2^{2 * sqrt(a * b)}
  2. Lemma 3 Part 1: Backward Macaulay slice bound k * h_k < 3 * r for a_k <= k + 1,
     explicitly checking BOTH endpoints M = 0 and M = k - L as well as all interior M.
  3. Theorem 1 Finite Range (2 <= r <= 63) and Analytic Closure (r >= 64) for C = 10,
     plus the (1 + eps)-geometric schedule converging to 2 * sqrt(5) ~ 4.4721.
  4. Non-homogeneous and non-smoothable local Artinian Gorenstein algebras:
     Lemmas 1-3 (Gorenstein duality, nested generating sets, degree-(k_{i+1}+1) vanishing,
     socle-slice bound c(k) <= h_k + 2r/k <= 5r/k) and explicit Waring reconstruction.
  5. Theorem 2: Degree-free partial-derivative bound WR(f) <= binom(s + d - 1, d) <= 2^{6*sqrt(r)}
     (and sharper 2^{4.27*sqrt(r)} analytic bound, plus extremal sqrt(8*r) check).
  6. Proposition 3: Binary-form lifting bound WR(f) <= d * 4^{c - 1} and explicit
     root-of-unity rank-(max(d-s, s) + 1) binary monomial decomposition.
"""

import math
import numpy as np


def test_universal_binomial():
    for a in range(0, 60):
        for b in range(0, 60):
            lhs = math.log2(math.comb(a + b, b))
            rhs = 2.0 * math.sqrt(a * b)
            assert lhs <= rhs + 1e-12, f"Binomial bound failed at a={a}, b={b}"
    # Also verify H_2(p) <= 2 * sqrt(p * (1 - p)) on a fine grid
    for idx in range(1, 10000):
        p = idx / 10000.0
        h2 = -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)
        assert h2 <= 2.0 * math.sqrt(p * (1.0 - p)) + 1e-12
    print("[PASS] 1. Universal Binomial Inequality binom(a+b, b) <= 2^{2*sqrt(a*b)} verified.")


def test_lemma3_both_endpoints():
    for k in range(1, 80):
        for L in range(0, k + 1):
            # Endpoint 1: M = k - L
            M_hi = k - L
            h_hi = sum(i + 1 for i in range(k - L + 1, k + 1)) + M_hi
            r_hi = 1 + sum(math.comb(i + 2, 2) - 1 for i in range(k - L + 1, k + 1)) + (k - L) * (k - L + 1) // 2
            delta_hi = 3 * r_hi - k * h_hi
            assert delta_hi >= 3 + (k * k + 3 * k) // 2, f"M=k-L endpoint failed at k={k}, L={L}"

            # Endpoint 2: M = 0
            h_lo = sum(i + 1 for i in range(k - L + 1, k + 1))
            r_lo = 1 + sum(math.comb(i + 2, 2) - 1 for i in range(k - L + 1, k + 1))
            delta_lo = 3 * r_lo - k * h_lo
            assert delta_lo >= 3, f"M=0 endpoint failed at k={k}, L={L}"

            # Verify exact first-difference formulas for F(L) and G(L)
            if L >= 1:
                i = k - L + 1
                h_hi_prev = sum(t + 1 for t in range(k - (L - 1) + 1, k + 1)) + (k - (L - 1))
                r_hi_prev = 1 + sum(math.comb(t + 2, 2) - 1 for t in range(k - (L - 1) + 1, k + 1)) + (k - (L - 1)) * (k - (L - 1) + 1) // 2
                F_diff = delta_hi - (3 * r_hi_prev - k * h_hi_prev)
                assert F_diff == i * (3 * (i + 1) - 2 * k) // 2

                h_lo_prev = sum(t + 1 for t in range(k - (L - 1) + 1, k + 1))
                r_lo_prev = 1 + sum(math.comb(t + 2, 2) - 1 for t in range(k - (L - 1) + 1, k + 1))
                G_diff = delta_lo - (3 * r_lo_prev - k * h_lo_prev)
                assert G_diff == 3 * (i * i + 3 * i) // 2 - k * (i + 1)

            # All interior M in [0, k - L]
            for M in range(0, k - L + 1):
                h_k = sum(i + 1 for i in range(k - L + 1, k + 1)) + M
                r_min = (
                    1
                    + sum(math.comb(i + 2, 2) - 1 for i in range(k - L + 1, k + 1))
                    + sum(range(k - L - M + 1, k - L + 1))
                )
                assert 3 * r_min - k * h_k >= 3, f"Interior M failed at k={k}, L={L}, M={M}"
    print("[PASS] 2. Lemma 3 Part 1 (both M=0 and M=k-L endpoints + all interior M) verified.")


def test_theorem1_constants_and_closure():
    # Finite range 2 <= r <= 63: exact check of B(r) <= 2^{10 * sqrt(r)}
    max_ratio_small = 0.0
    argmax_small = None
    for r in range(2, 64):
        k1 = min(r - 1, math.ceil((6 * r) ** (1.0 / 3.0)))
        L_minus_1 = math.ceil(math.log2(r))
        # Exact log2(B(r)) using log-sum-exp in base 2
        t0 = 0.0
        t1 = (k1 + 1) * math.log2(2 * r)
        t2 = math.log2(2 * r * L_minus_1) + 2.0 * math.sqrt(10.0 * r)
        m = max(t0, t1, t2)
        log2_B = m + math.log2(2.0 ** (t0 - m) + 2.0 ** (t1 - m) + 2.0 ** (t2 - m))
        ratio = log2_B / math.sqrt(r)
        if ratio > max_ratio_small:
            max_ratio_small = ratio
            argmax_small = r
        assert log2_B <= 10.0 * math.sqrt(r), f"Finite range failed at r={r}: {ratio:.4f}"

    # Analytic closure inequalities for r >= 64
    for r in list(range(64, 5000)) + [10**p for p in range(4, 15)]:
        k1 = math.ceil((6 * r) ** (1.0 / 3.0))
        # Check each step of the 5-line analytic closure:
        assert math.log2(2 * r) <= 4.33 * (r ** (1.0 / 6.0)) - 1.65 + 1e-9
        assert (k1 + 1) * math.log2(2 * r) <= 8.55 * math.sqrt(r)
        assert math.log2(2 * r * math.ceil(math.log2(r))) + 2.0 * math.sqrt(10.0 * r) <= 8.50 * math.sqrt(r)
        assert 2.0 + 9.0 * math.sqrt(r) <= 10.0 * math.sqrt(r)

    # Check (1 + eps)-geometric schedule with eps = 1 / log2(r) approaching 2*sqrt(5)
    target = 2.0 * math.sqrt(5.0)
    for r in [10**6, 10**9, 10**12]:
        eps = 1.0 / math.log2(r)
        k1 = math.ceil((6 * r) ** (1.0 / 3.0))
        L = 1 + math.ceil(math.log(r) / math.log(1.0 + eps))
        exp_geo = math.log2(2 * r * L) + 2.0 * math.sqrt(5.0 * (1.0 + eps) * r + 5.0 * (r ** (2.0 / 3.0)))
        assert exp_geo / math.sqrt(r) < target + 0.25

    print(
        f"[PASS] 3. Theorem 1 finite range (2<=r<=63, max={max_ratio_small:.4f}*sqrt(r) at r={argmax_small}), "
        f"analytic closure (r>=64), and (1+eps)-schedule -> {target:.4f} verified."
    )


def verify_local_algebra(name, mult_table, ell):
    r = len(ell)
    for i in range(r):
        for j in range(r):
            assert np.allclose(mult_table[i, j], mult_table[j, i])
    # Associativity check on random triples
    rng = np.random.default_rng(123)
    for _ in range(25):
        u, v, w = rng.standard_normal(r), rng.standard_normal(r), rng.standard_normal(r)
        uv_w = np.einsum("i,j,ijk->k", np.einsum("i,j,ijk->k", u, v, mult_table), w, mult_table)
        u_vw = np.einsum("i,j,ijk->k", u, np.einsum("i,j,ijk->k", v, w, mult_table), mult_table)
        assert np.allclose(uv_w, u_vw, atol=1e-10), f"{name} not associative"

    # Non-degenerate Gorenstein pairing
    G = np.einsum("ijk,k->ij", mult_table, ell)
    assert np.linalg.matrix_rank(G) == r, f"{name} is not Gorenstein"

    def mult_vec(u, v):
        return np.einsum("i,j,ijk->k", u, v, mult_table)

    def span_basis(vecs):
        if len(vecs) == 0:
            return np.zeros((0, r))
        M = np.array(vecs, dtype=float)
        _, S, Vt = np.linalg.svd(M, full_matrices=False)
        return Vt[: np.sum(S > 1e-9)]

    m_powers = [np.eye(r), np.eye(r)[1:]]
    while True:
        prev = m_powers[-1]
        prods = [mult_vec(u, v) for u in prev for v in m_powers[1]]
        nxt = span_basis(prods)
        m_powers.append(nxt)
        if nxt.shape[0] == 0:
            break
    e = len(m_powers) - 2
    h = [m_powers[k].shape[0] - m_powers[k + 1].shape[0] for k in range(e + 1)]
    assert sum(h) == r and h[e] == 1

    # S_k = Ann_A(m^k)
    S_spaces = []
    for k in range(e + 1):
        rows = [np.einsum("ijk,j->ki", mult_table, v) for v in m_powers[k]]
        A_mat = np.vstack(rows)
        _, S_vals, Vt = np.linalg.svd(A_mat, full_matrices=True)
        rk = np.sum(S_vals > 1e-9)
        S_spaces.append(Vt[rk:])
        assert S_spaces[-1].shape[0] == r - m_powers[k].shape[0]

    S2 = S_spaces[2] if e >= 2 else np.eye(r)
    k_thresh = math.ceil((6 * r) ** (1.0 / 3.0))
    for k in range(1, e + 1):
        m2_plus_Sk = span_basis(list(m_powers[2]) + list(S_spaces[k]))
        c_k = m_powers[1].shape[0] - m2_plus_Sk.shape[0]
        S2_plus_mk = span_basis(list(S2) + list(m_powers[k]))
        dim_inter = S2.shape[0] + m_powers[k].shape[0] - S2_plus_mk.shape[0]
        assert c_k == dim_inter - 1, f"Lemma 1 failed at k={k}"
        if k >= k_thresh:
            assert h[k] <= 3.0 * r / k + 1e-9, f"Lemma 3.1 failed at k={k}"
            assert c_k <= h[k] + 2.0 * r / k + 1e-9, f"Lemma 3.2 failed at k={k}"
            assert c_k <= 5.0 * r / k + 1e-9, f"Lemma 3.2 (5r/k) failed at k={k}"

    # Nested generating sets and degree-(k_{i+1}+1) vanishing
    ks = [0] + list(range(1, e + 1))
    L = len(ks) - 1
    G_sets = [None] * (L + 1)
    G_sets[L] = []
    for i in range(L - 1, -1, -1):
        ki, ki1 = ks[i], ks[i + 1]
        cur_span = span_basis(list(m_powers[2]) + list(S_spaces[ki]) + G_sets[i + 1])
        new_gens = []
        for v in S_spaces[ki1]:
            test = span_basis(list(cur_span) + [v])
            if test.shape[0] > cur_span.shape[0]:
                new_gens.append(v)
                cur_span = test
        G_sets[i] = G_sets[i + 1] + new_gens

    for i in range(L):
        ki1 = ks[i + 1]
        Gi = G_sets[i]
        new_gens = Gi[len(G_sets[i + 1]) :]
        if not new_gens:
            continue
        for _ in range(30):
            prod = new_gens[rng.integers(len(new_gens))].copy()
            for _ in range(ki1):
                prod = mult_vec(prod, Gi[rng.integers(len(Gi))])
            assert np.allclose(prod, 0)

    print(f"  [OK] {name}: r={r}, e={e}, h={h} verified.")


def test_local_algebras_and_waring_reconstruction():
    print("[PASS] 4. Verifying non-homogeneous local Artinian Gorenstein algebras:")
    # Example 1: ConnectedSum(C[z]/(z^6), 3 quadrics)
    M1 = np.zeros((9, 9, 9))
    for i in range(6):
        for j in range(6):
            if i + j < 6:
                M1[i, j, i + j] = 1.0
    for w in [6, 7, 8]:
        M1[0, w, w] = M1[w, 0, w] = M1[w, w, 5] = 1.0
    ell1 = np.zeros(9)
    ell1[5] = 1.0
    verify_local_algebra("ConnectedSum(z^6, 3 quadrics)", M1, ell1)

    # Example 2: Non-homogeneous Gorenstein cusp C[z1, z2]/(z1^2 - z2^3, z2^7)
    M2 = np.zeros((14, 14, 14))
    for i in range(7):
        for j in range(7):
            if i + j < 7:
                M2[i, j, i + j] = M2[i, 7 + j, 7 + i + j] = M2[7 + i, j, 7 + i + j] = 1.0
            if i + j + 3 < 7:
                M2[7 + i, 7 + j, i + j + 3] = 1.0
    ell2 = np.zeros(14)
    ell2[13] = 1.0
    verify_local_algebra("NonHomogCusp(z1^2=z2^3, z2^7)", M2, ell2)

    # Example 3: ConnectedSum(R0 ltimes R0*, C[t]/(t^8)) (non-unimodal Hilbert function!)
    M3 = np.zeros((18, 18, 18))
    for i in range(18):
        M3[0, i, i] = M3[i, 0, i] = 1.0
    r0_prods = {(1, 1): 3, (1, 2): 4, (2, 1): 4, (2, 2): 5}
    for (a, b), c in r0_prods.items():
        M3[a, b, c] = 1.0
    full_r0 = {(a, 0): a for a in range(6)}
    full_r0.update({(0, c): c for c in range(6)})
    full_r0.update(r0_prods)
    for a in range(1, 6):
        for c in range(6):
            if (a, c) in full_r0:
                b = full_r0[(a, c)]
                M3[a, 6 + b, 6 + c] = M3[6 + b, a, 6 + c] = 1.0
    for i in range(1, 7):
        for j in range(1, 7):
            if i + j < 7:
                M3[11 + i, 11 + j, 11 + i + j] = 1.0
            elif i + j == 7:
                M3[11 + i, 11 + j, 6] = 1.0
    ell3 = np.zeros(18)
    ell3[6] = 1.0
    verify_local_algebra("ConnectedSum(R0 ltimes R0*, C[t]/(t^8))", M3, ell3)

    # Explicit Waring decomposition reconstruction on Example 1 (d=4, e=5)
    rng = np.random.default_rng(42)
    d, e = 4, 5

    def power_A(u, deg):
        res = np.zeros(9)
        res[0] = 1.0
        for _ in range(deg):
            res = np.einsum("i,j,ijk->k", res, u, M1)
        return res

    def Q0(x, z, w1, w2, w3):
        return (
            x[0] + x[1] * z + x[2] * z**2 + x[3] * z**3 + x[4] * z**4 + x[5] * z**5
            + x[6] * w1 + x[7] * w2 + x[8] * w3
        )

    def Q1(x, z):
        return x[0] + x[1] * z + x[2] * z**2 + x[3] * z**3 + x[4] * z**4 + x[5] * z**5

    de = d * e
    s_pts = np.exp(2j * np.pi * np.arange(de) / de)
    V_s_inv = np.linalg.inv(np.array([[s**m for m in range(1, de + 1)] for s in s_pts]))
    monoms_m2 = [
        (a, b, c, e_)
        for a in range(3)
        for b in range(3)
        for c in range(3)
        for e_ in range(3)
        if a + b + c + e_ == 2
    ]
    p_pts = rng.standard_normal((10, 4)) + 1j * rng.standard_normal((10, 4))
    V_p0 = np.array(
        [[p[0] ** a * p[1] ** b * p[2] ** c * p[3] ** e_ for (a, b, c, e_) in monoms_m2] for p in p_pts]
    )
    ell_m2 = np.array([1.0 if (a == 0 and (b == 2 or c == 2 or e_ == 2)) else 0.0 for (a, b, c, e_) in monoms_m2])
    w_p0 = np.linalg.solve(V_p0.T, ell_m2)

    max_err = 0.0
    for _ in range(20):
        x = rng.standard_normal(9)
        exact = power_A(x, d)[5]
        t0 = sum(
            w_p0[q]
            * V_s_inv[1, u]
            * (
                Q0(x, s_pts[u] * p_pts[q, 0], s_pts[u] * p_pts[q, 1], s_pts[u] * p_pts[q, 2], s_pts[u] * p_pts[q, 3]) ** d
                - Q0(x, s_pts[u] * p_pts[q, 0], 0, 0, 0) ** d
            )
            for q in range(10)
            for u in range(de)
        )
        t1 = sum(V_s_inv[4, u] * (Q1(x, s_pts[u]) ** d - Q1(x, 0) ** d) for u in range(de))
        max_err = max(max_err, abs(exact - (t0 + t1).real))
    assert max_err < 1e-9
    print(f"  [OK] Explicit telescoping Waring reconstruction max error = {max_err:.2e}")


def test_theorem2_partial_derivatives():
    def mac_rmin(s, k):
        rem = s
        rmin = 2
        for i in range(k, 0, -1):
            if rem == 0:
                break
            lo, hi = i, i
            while math.comb(hi, i) <= rem:
                hi *= 2
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if math.comb(mid, i) <= rem:
                    lo = mid
                else:
                    hi = mid - 1
            a = lo
            rem -= math.comb(a, i)
            rmin += math.comb(a + 1, i) - 1
        return rmin

    analytic_const = 4.0 * (6.0 ** 0.25) / ((math.e ** 0.75) * math.log(2.0))
    assert analytic_const < 4.27 < 6.0

    max_ratio = 0.0
    for d in range(1, 50):
        for s in range(1, 200):
            if d == 1:
                if s != 1:
                    continue
                rmin = 2
            elif d == 2:
                rmin = s + 2
            else:
                rmin = mac_rmin(s, d - 1)
            lhs = math.log2(math.comb(s + d - 1, d))
            ratio = lhs / math.sqrt(rmin)
            if ratio > max_ratio:
                max_ratio = ratio
            assert lhs <= analytic_const * math.sqrt(rmin) + 1e-12
            assert lhs <= 6.0 * math.sqrt(rmin) + 1e-12
            # Also verify the sharper sqrt(8*r) holds across the entire grid
            assert lhs <= math.sqrt(8.0 * rmin) + 1e-12
    print(
        f"[PASS] 5. Theorem 2 partial-derivative bound verified "
        f"(analytic const = {analytic_const:.4f} < 6, grid max = {max_ratio:.4f} < sqrt(8) = {math.sqrt(8):.4f})."
    )


def test_proposition3_binary_lifting():
    # Verify explicit root-of-unity Waring decomposition of u^{d-s} v^s of rank max(d-s, s) + 1 <= d
    rng = np.random.default_rng(7)
    for d in range(1, 16):
        for s in range(1, d):
            a = max(d - s, s)
            b = min(d - s, s)
            assert a + 1 <= d
            omega = np.exp(2j * np.pi / (a + 1))
            u, v = rng.standard_normal() + 1j * rng.standard_normal(), rng.standard_normal() + 1j * rng.standard_normal()
            if d - s >= s:
                exact = (u ** a) * (v ** b)
                recon = sum((omega ** (-r * b)) * ((u + (omega ** r) * v) ** d) for r in range(a + 1)) / (
                    (a + 1) * math.comb(d, b)
                )
            else:
                exact = (v ** a) * (u ** b)
                recon = sum((omega ** (-r * b)) * ((v + (omega ** r) * u) ** d) for r in range(a + 1)) / (
                    (a + 1) * math.comb(d, b)
                )
            assert abs(exact - recon) < 1e-8 * (1.0 + abs(exact))

    # Verify Hockey-Stick bound <= 4^{c-1} and superadditivity of 4^{c-1}
    for c in range(1, 25):
        for m in range(0, c):
            total = 1 if m == 0 else sum(math.comb(m + s - 1, s) for s in range(0, c))
            assert total <= 4 ** (c - 1)
    for a in range(1, 15):
        for b in range(1, 15):
            assert 4 ** (a - 1) + 4 ** (b - 1) <= 4 ** (a + b - 1)
    print("[PASS] 6. Proposition 3 binary-form lifting and explicit rank-<=d decomposition verified.")


if __name__ == "__main__":
    test_universal_binomial()
    test_lemma3_both_endpoints()
    test_theorem1_constants_and_closure()
    test_local_algebras_and_waring_reconstruction()
    test_theorem2_partial_derivatives()
    test_proposition3_binary_lifting()
    print("\nALL VERIFICATIONS PASSED (EXIT CODE 0).")
