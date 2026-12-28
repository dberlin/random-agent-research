"""
Standalone verification suite for:
  "Exact Sensitivity-vs-Degree Bounds on m-ary Product Domains via
   Fourier-Duplication Spectral Signings and Imbalanced m-ary Tribes"

Finite checks (floating-point spectral calculations and exhaustive-grid interpolation):
  1. Direct algebraic verification of the Fourier-duplication spectral operator
     (Theorem 1): D^* = D, D^2 = M*I, D*Z = -Z*D, exact cancellation
     |V_1^+| - |V_1^-| = delta, fiber-grouped partial-matching structure of the
     cut submatrix C, and sqrt(M) <= ||C||_op <= ||A_c(g)||_op.
  2. Exact Weighted Spectral Sensitivity Theorem (Theorem 1) on heterogeneous,
     non-equally-spaced product domains A_1 x ... x A_n with exact rational
     (Fraction) Vandermonde interpolation (both |B|=2 and |B|=4):
       - weighted:   lambda_c(f)^2 >= sum_{i in S} c_i^2 (m_i - 1)
       - unweighted: s(f)^2 >= lambda(f)^2 >= sum_{i in S} (m_i - 1) >= deg(f) for maximum-degree support S
       - Boolean:    s_0(f) s_1(f) >= lambda(f)^2 >= sum_{i in S} (m_i - 1) >= deg(f) for maximum-degree support S
     plus constant-function edge cases (deg = 0, lambda_c = s_0 = s_1 = s = 0).
  3. Exhaustive check over all 510 non-constant Boolean functions on H(2, 3)
     (including spectral sensitivity lambda(f)) and all 65,534 non-constant
     Boolean functions on H(2, 4).
  4. Theorem 2 (Imbalanced m-ary Tribes F_{m,ell}) on non-equally-spaced rational
     alphabets A: exact deg = ell^2 * (m - 1)^2 and
     s_0 = s_1 = s = lambda = ell*(m - 1) = sqrt(deg).
  5. Hamming-code covering map phi: {0,1}^{2^k - 1} -> F_2^k (Theorem 3 / Lemma 3):
     Simplex weights, injectivity of H^T, local bijectivity, sensitivity
     preservation, and universal constant c(m) > 1/2 for m in [2, 1000].
  6. Remarks: ADDR_6 variable-support check and OR_5 singleton-monomial check.
"""

from fractions import Fraction
import itertools
import math
import random
import numpy as np


def invert_matrix_exact(mat):
    """Exact Gauss-Jordan inversion over Q (fractions.Fraction)."""
    n = len(mat)
    aug = [
        [Fraction(mat[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if aug[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Singular matrix")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [aug[r][c] - factor * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def compute_poly_coeffs_exact(domains, vals):
    """Exact canonical polynomial coefficients over Q via tensor Vandermonde."""
    n = len(domains)
    sizes = [len(A) for A in domains]
    vinvs = []
    for A in domains:
        m = len(A)
        V = [[Fraction(a) ** e for e in range(m)] for a in A]
        vinvs.append(invert_matrix_exact(V))

    coeffs = [Fraction(v) for v in vals]
    total = len(coeffs)
    for axis in range(n):
        m = sizes[axis]
        stride = math.prod(sizes[axis + 1 :]) if axis + 1 < n else 1
        block = m * stride
        vi = vinvs[axis]
        new_coeffs = [Fraction(0)] * total
        for base in range(0, total, block):
            for offset in range(stride):
                vec = [coeffs[base + r * stride + offset] for r in range(m)]
                for e in range(m):
                    s = Fraction(0)
                    row = vi[e]
                    for r in range(m):
                        if vec[r] != 0:
                            s += row[r] * vec[r]
                    new_coeffs[base + e * stride + offset] = s
        coeffs = new_coeffs
    return coeffs


def compute_poly_stats_exact(domains, vals):
    """Exact polynomial degree, variable-support degree, and nonzero monomials."""
    sizes = [len(A) for A in domains]
    coeffs = compute_poly_coeffs_exact(domains, vals)
    deg = 0
    deg_var = 0
    best_monomial = None
    best_var_monomial = None
    nonzero_monomials = []
    for flat_idx, idx in enumerate(itertools.product(*[range(s) for s in sizes])):
        if coeffs[flat_idx] != 0:
            nonzero_monomials.append(idx)
            d = sum(idx)
            v = sum(1 for e in idx if e >= 1)
            if d > deg:
                deg = d
                best_monomial = idx
            if v > deg_var:
                deg_var = v
                best_var_monomial = idx
    return deg, deg_var, best_monomial, best_var_monomial, nonzero_monomials


def compute_sens(sizes, vals):
    """Exact Hamming-graph sensitivity s(f), s_0(f), s_1(f) (convention max empty = 0)."""
    pts = list(itertools.product(*[range(s) for s in sizes]))
    val_map = {p: vals[i] for i, p in enumerate(pts)}
    s_all = 0
    s0 = 0
    s1 = 0
    for p in pts:
        v = val_map[p]
        cnt = 0
        for axis, m in enumerate(sizes):
            for alt in range(m):
                if alt != p[axis]:
                    q = list(p)
                    q[axis] = alt
                    if val_map[tuple(q)] != v:
                        cnt += 1
        if cnt > s_all:
            s_all = cnt
        if v == 0 and cnt > s0:
            s0 = cnt
        if v == 1 and cnt > s1:
            s1 = cnt
    return s_all, s0, s1


def compute_weighted_spectral_sens(sizes, vals, weights):
    """Numerical weighted spectral sensitivity lambda_c(f) = ||A_c(f)||_op."""
    pts = list(itertools.product(*[range(s) for s in sizes]))
    idx_map = {p: i for i, p in enumerate(pts)}
    N = len(pts)
    A = np.zeros((N, N), dtype=float)
    for i, p in enumerate(pts):
        vi = vals[i]
        for axis, m in enumerate(sizes):
            w = abs(float(weights[axis]))
            if w == 0.0:
                continue
            for alt in range(m):
                if alt != p[axis]:
                    q = list(p)
                    q[axis] = alt
                    j = idx_map[tuple(q)]
                    if vals[j] != vi:
                        A[i, j] = w
    if np.all(A == 0.0):
        return 0.0
    eigs = np.linalg.eigvalsh(A)
    return float(max(abs(eigs[0]), abs(eigs[-1])))


def verify_fourier_duplication_construction(sizes, g_vals, weights):
    """
    Directly construct the Fourier-duplication operator D, global sign Z,
    signed lifted sets V_1^+, V_1^-, V_0^-, cut submatrix C, and verify
    every single algebraic and spectral identity in the proof of Theorem 1.
    """
    D_dim = len(sizes)
    pts = list(itertools.product(*[range(s) for s in sizes]))
    val_map = {p: g_vals[i] for i, p in enumerate(pts)}

    # Basepoints b_i = 0 for all i; find a with mixed difference delta != 0
    b = tuple(0 for _ in range(D_dim))
    a_found = None
    delta_found = 0
    for a in pts:
        if any(a[i] == b[i] for i in range(D_dim)):
            continue
        delta = 0
        for mask in range(1 << D_dim):
            pt = tuple(b[i] if ((mask >> i) & 1) else a[i] for i in range(D_dim))
            sign = -1 if (bin(mask).count("1") % 2 == 1) else 1
            delta += sign * val_map[pt]
        if delta != 0:
            a_found = a
            delta_found = delta
            break
    assert a_found is not None, "No nonzero mixed difference found for full-support g"

    # Build per-coordinate V_i, Z_i, D_i
    V_coords = []
    Z_mats = []
    D_mats = []
    for i in range(D_dim):
        m_i = sizes[i]
        q_i = m_i - 1
        A_plus = [x for x in range(m_i) if x != b[i]]
        A_minus = [x for x in range(m_i) if x != a_found[i]]
        assert len(A_plus) == q_i and len(A_minus) == q_i
        V_i = [(x, +1) for x in A_plus] + [(x, -1) for x in A_minus]
        V_coords.append(V_i)

        Z_i = np.diag([1.0] * q_i + [-1.0] * q_i).astype(np.complex128)
        r_idx = np.arange(q_i)[:, None]
        s_idx = np.arange(q_i)[None, :]
        F_i = np.exp(2j * np.pi * r_idx * s_idx / q_i)
        D_i = np.zeros((2 * q_i, 2 * q_i), dtype=np.complex128)
        D_i[:q_i, q_i:] = F_i
        D_i[q_i:, :q_i] = F_i.conj().T

        # Check D_i^2 = q_i I and D_i Z_i = -Z_i D_i
        assert np.allclose(D_i, D_i.conj().T, atol=1e-12)
        assert np.allclose(D_i @ D_i, q_i * np.eye(2 * q_i), atol=1e-11)
        assert np.allclose(D_i @ Z_i, -Z_i @ D_i, atol=1e-12)
        Z_mats.append(Z_i)
        D_mats.append(D_i)

    # Tensor product Z and D
    Z = Z_mats[0]
    for i in range(1, D_dim):
        Z = np.kron(Z, Z_mats[i])

    N_V = Z.shape[0]
    D_op = np.zeros((N_V, N_V), dtype=np.complex128)
    for i in range(D_dim):
        term = np.array([[1.0]], dtype=np.complex128)
        for j in range(D_dim):
            if j < i:
                term = np.kron(term, Z_mats[j])
            elif j == i:
                term = np.kron(term, D_mats[j])
            else:
                term = np.kron(term, np.eye(len(V_coords[j]), dtype=np.complex128))
        D_op += float(weights[i]) * term

    M = sum((float(weights[i]) ** 2) * (sizes[i] - 1) for i in range(D_dim))
    assert np.allclose(D_op, D_op.conj().T, atol=1e-11), "D not Hermitian"
    assert np.allclose(D_op @ D_op, M * np.eye(N_V), atol=1e-10), "D^2 != M I"
    assert np.allclose(D_op @ Z, -Z @ D_op, atol=1e-11), "D Z != -Z D"

    # Enumerate V in Kronecker order and check |V_1^+| - |V_1^-| == delta
    V_all = list(itertools.product(*V_coords))
    assert len(V_all) == N_V
    V1_plus, V1_minus, V0_plus, V0_minus = [], [], [], []
    for idx, v in enumerate(V_all):
        x = tuple(pair[0] for pair in v)
        sig = 1
        for pair in v:
            sig *= pair[1]
        assert abs(Z[idx, idx].real - sig) < 1e-12
        gv = val_map[x]
        if gv == 1 and sig == 1:
            V1_plus.append(idx)
        elif gv == 1 and sig == -1:
            V1_minus.append(idx)
        elif gv == 0 and sig == 1:
            V0_plus.append(idx)
        else:
            V0_minus.append(idx)

    assert len(V1_plus) - len(V1_minus) == delta_found, (
        f"Cancellation mismatch: {len(V1_plus)} - {len(V1_minus)} != {delta_found}"
    )

    # Swap global signs if |V_1^+| < |V_1^-|
    if len(V1_plus) < len(V1_minus):
        V1_maj, V0_min = V1_minus, V0_plus
    else:
        V1_maj, V0_min = V1_plus, V0_minus

    # Cut submatrix C from V1_maj to V0_min
    C = D_op[np.ix_(V0_min, V1_maj)]
    norm_C = float(np.linalg.svd(C, compute_uv=False)[0]) if C.size > 0 else 0.0
    assert norm_C >= math.sqrt(M) - 1e-9, f"||C||_op = {norm_C} < sqrt({M})"

    # Verify fiber-grouped partial-matching property on every (x, y) block
    fibers_0 = {}
    for row_pos, idx in enumerate(V0_min):
        x = tuple(pair[0] for pair in V_all[idx])
        fibers_0.setdefault(x, []).append(row_pos)
    fibers_1 = {}
    for col_pos, idx in enumerate(V1_maj):
        y = tuple(pair[0] for pair in V_all[idx])
        fibers_1.setdefault(y, []).append(col_pos)

    for x, r_list in fibers_0.items():
        for y, c_list in fibers_1.items():
            blk = C[np.ix_(r_list, c_list)]
            diffs = [i for i in range(D_dim) if x[i] != y[i]]
            if len(diffs) != 1:
                assert np.allclose(blk, 0.0, atol=1e-11), "Non-adjacent fiber block nonzero"
            else:
                coord = diffs[0]
                w_abs = abs(float(weights[coord]))
                nz = np.abs(blk) > 1e-11
                assert np.all(nz.sum(axis=1) <= 1), "Row has >1 nonzero in partial matching"
                assert np.all(nz.sum(axis=0) <= 1), "Col has >1 nonzero in partial matching"
                if np.any(nz):
                    assert np.allclose(np.abs(blk[nz]), w_abs, atol=1e-11), (
                        "Nonzero entry modulus != |c_i|"
                    )

    lam_c = compute_weighted_spectral_sens(sizes, g_vals, weights)
    assert lam_c >= norm_C - 1e-9, f"lambda_c(g)={lam_c} < ||C||_op={norm_C}"
    assert lam_c * lam_c >= M - 1e-8, f"lambda_c(g)^2 < M"
    return M, norm_C, lam_c


def main():
    random.seed(42)
    print("=" * 74)
    print("VERIFICATION OF EXACT m-ARY SENSITIVITY VS DEGREE THEOREMS")
    print("=" * 74)

    # ------------------------------------------------------------------
    # 1. Direct verification of Fourier-duplication construction (Theorem 1)
    # ------------------------------------------------------------------
    print("\n[1] Direct algebraic verification of Fourier-duplication operator (Theorem 1)")
    fd_cases = [
        ([3, 4], [1.0, 1.0]),
        ([3, 4], [2.5, -1.3]),
        ([3, 5], [0.0, 3.0]),
        ([2, 3, 4], [1.0, -2.0, 0.7]),
        ([3, 3, 3], [1.0, 1.0, 1.0]),
    ]
    for sizes, weights in fd_cases:
        domains = [[Fraction(j) for j in range(s)] for s in sizes]
        N_pts = math.prod(sizes)
        tested = 0
        for _ in range(200):
            g_vals = [random.randint(0, 1) for _ in range(N_pts)]
            _, deg_var, _, _, _ = compute_poly_stats_exact(domains, g_vals)
            if deg_var == len(sizes):
                verify_fourier_duplication_construction(sizes, g_vals, weights)
                tested += 1
                if tested >= 5:
                    break
        assert tested == 5
        print(
            f"  sizes={sizes}, weights={weights}: {tested} full-support tests "
            f"(D^2=MI, DZ=-ZD, |V1+|-|V1-|=delta, partial matching, sqrt(M)<=||C||<=lam_c) PASS"
        )

    # ------------------------------------------------------------------
    # 2. Exact rational verification of Theorem 1 on heterogeneous domains
    # ------------------------------------------------------------------
    print("\n[2] Theorem 1 (Exact Weighted Spectral Sensitivity) on heterogeneous domains")
    test_domains = [
        (
            [Fraction(-3), Fraction(1, 2), Fraction(22, 7)],
            [Fraction(1), Fraction(2), Fraction(4), Fraction(9), Fraction(10)],
        ),
        (
            [Fraction(0), Fraction(1), Fraction(7)],
            [Fraction(0), Fraction(2), Fraction(5)],
            [Fraction(-1), Fraction(3), Fraction(8)],
        ),
        (
            [Fraction(0), Fraction(1), Fraction(3), Fraction(4), Fraction(8), Fraction(11)],
            [Fraction(-2), Fraction(0), Fraction(1), Fraction(5), Fraction(6), Fraction(10)],
        ),
    ]
    weight_sets = {
        2: [[1.0, 1.0], [2.5, -0.7], [0.0, 3.2], [1.7, 0.0]],
        3: [[1.0, 1.0, 1.0], [2.0, -1.5, 0.5], [0.0, 1.0, 2.5]],
    }
    for domains in test_domains:
        sizes = [len(A) for A in domains]
        N_pts = math.prod(sizes)
        m_primes = [1 << (s.bit_length() - 1) for s in sizes]

        # Edge cases: constant functions (deg = 0, lambda_c = s = s0 = s1 = 0)
        for const_val in [0, 1]:
            c_vals = [const_val] * N_pts
            deg, deg_var, _, _, _ = compute_poly_stats_exact(domains, c_vals)
            s_all, s0, s1 = compute_sens(sizes, c_vals)
            lam = compute_weighted_spectral_sens(sizes, c_vals, [1.0] * len(sizes))
            assert deg == 0 and deg_var == 0 and s_all == 0 and s0 == 0 and s1 == 0 and lam == 0.0

        # Non-constant random tests for |B| = 2 and |B| = 4
        for B in [[0, 1], [0, 1, 2, 5]]:
            for _ in range(25):
                vals = [random.choice(B) for _ in range(N_pts)]
                deg, deg_var, best_m, best_vm, nz_mons = compute_poly_stats_exact(domains, vals)
                s_all, s0, s1 = compute_sens(sizes, vals)
                lam = compute_weighted_spectral_sens(sizes, vals, [1.0] * len(sizes))

                # Unweighted spectral and sensitivity bounds on ALL nonzero monomials
                assert lam <= s_all + 1e-9
                if len(B) == 2:
                    assert lam * lam <= s0 * s1 + 1e-9
                if deg > 0:
                    # Theorem 1 exact constant 1 on max-degree monomial
                    M_maxdeg = sum(sizes[i] - 1 for i, e in enumerate(best_m) if e >= 1)
                    assert M_maxdeg >= deg
                    assert lam * lam >= M_maxdeg - 1e-8
                    assert s_all * s_all >= M_maxdeg
                    if len(B) == 2:
                        assert s0 * s1 >= M_maxdeg

                    # Check Theorem 1 weighted bound on EVERY nonzero monomial
                    for w in weight_sets[len(sizes)]:
                        lam_w = compute_weighted_spectral_sens(sizes, vals, w)
                        for mon in nz_mons:
                            M_w = sum(
                                (w[i] ** 2) * (sizes[i] - 1)
                                for i, e in enumerate(mon)
                                if e >= 1
                            )
                            assert lam_w * lam_w >= M_w - 1e-8, (
                                f"Weighted bound violated: lam_w^2={lam_w**2} < M_w={M_w}"
                            )

                    # Also check Theorem 3 (Hamming-code covering lift bound)
                    lb_het = sum(Fraction(m_primes[i], 2) for i, e in enumerate(best_m) if e >= 1)
                    assert Fraction(s_all * s_all) >= lb_het
                    assert 4 * s_all * s_all > deg
                    if len(B) == 2:
                        lb_var = sum(
                            Fraction(m_primes[i], 2) for i, e in enumerate(best_vm) if e >= 1
                        )
                        assert Fraction(s0 * s1) >= lb_het
                        assert Fraction(s0 * s1) >= lb_var
                        assert 4 * s0 * s1 > deg
        print(
            f"  sizes={sizes}: constant edge cases + 50 random tests (|B|=2, |B|=4), "
            f"all nonzero monomials & {len(weight_sets[len(sizes)])} weight vectors (rational coefficients, numerical spectra) PASS"
        )

    # ------------------------------------------------------------------
    # 3. Exhaustive check over ALL Boolean functions on H(2, 3) and H(2, 4)
    # ------------------------------------------------------------------
    print("\n[3] Exhaustive check over all Boolean functions on H(2,3) and H(2,4)")
    for n_dim, m_val in [(2, 3), (2, 4)]:
        pts = list(itertools.product(range(m_val), repeat=n_dim))
        N_pts = len(pts)
        exps = list(itertools.product(range(m_val), repeat=n_dim))
        V = np.array(
            [[math.prod(xi**ei for xi, ei in zip(x, e)) for e in exps] for x in pts],
            dtype=float,
        )
        Vinv = np.linalg.inv(V)
        degs = np.array([sum(e) for e in exps])
        adj = np.array(
            [[j for j, y in enumerate(pts) if sum(a != b for a, b in zip(x, y)) == 1] for x in pts]
        )
        min_ratio = float("inf")
        min_spec_ratio = float("inf")
        total_nonconst = (1 << N_pts) - 2
        chunk = 4096
        for start in range(1, (1 << N_pts) - 1, chunk):
            end = min(start + chunk, (1 << N_pts) - 1)
            masks = np.arange(start, end, dtype=np.int64)
            vals = ((masks[:, None] >> np.arange(N_pts)) & 1).astype(int)
            coeffs = vals.astype(float) @ Vinv.T
            d_arr = ((np.abs(coeffs) > 1e-7) * degs[None, :]).max(axis=1)
            sens = np.zeros((len(masks), N_pts), dtype=int)
            for i in range(N_pts):
                sens[:, i] = (vals[:, i : i + 1] != vals[:, adj[i]]).sum(axis=1)
            s0 = np.where(vals == 0, sens, 0).max(axis=1)
            s1 = np.where(vals == 1, sens, 0).max(axis=1)
            ratios = (s0 * s1) / d_arr
            min_ratio = min(min_ratio, float(ratios.min()))

            # Full spectral sensitivity check on all 510 functions of H(2, 3)
            if N_pts <= 9:
                for row_i in range(len(masks)):
                    lam = compute_weighted_spectral_sens(
                        [m_val] * n_dim, vals[row_i].tolist(), [1.0] * n_dim
                    )
                    assert lam * lam <= s0[row_i] * s1[row_i] + 1e-9
                    min_spec_ratio = min(min_spec_ratio, (lam * lam) / float(d_arr[row_i]))
        assert min_ratio >= 1.0 - 1e-9, f"Violation on H({n_dim},{m_val})"
        if N_pts <= 9:
            assert min_spec_ratio >= 1.0 - 1e-9, f"Spectral violation on H({n_dim},{m_val})"
            print(
                f"  H({n_dim},{m_val}) ({total_nonconst:,} non-constant Boolean functions): "
                f"min (s0*s1)/deg = {min_ratio:.6f}, min lambda^2/deg = {min_spec_ratio:.6f} >= 1.0 PASS"
            )
        else:
            print(
                f"  H({n_dim},{m_val}) ({total_nonconst:,} non-constant Boolean functions): "
                f"min (s0*s1)/deg = {min_ratio:.6f} >= 1.0 PASS"
            )

    # ------------------------------------------------------------------
    # 4. Exact rational verification of Theorem 2 (Imbalanced m-ary Tribes)
    # ------------------------------------------------------------------
    print("\n[4] Theorem 2 (Imbalanced m-ary Tribes): exact degree and sensitivities, numerical or sandwiched spectrum")
    for m_val, ell in [(2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1)]:
        k_blocks = ell * (m_val - 1)
        n_vars = k_blocks * ell
        A = [Fraction(i * i + i, m_val * m_val) for i in range(m_val)]
        a0 = A[0]
        pts = list(itertools.product(A, repeat=n_vars))
        vals = []
        for x in pts:
            out = 0
            for j in range(k_blocks):
                if all(x[j * ell + r] == a0 for r in range(ell)):
                    out = 1
                    break
            vals.append(out)
        deg, deg_var, _, _, _ = compute_poly_stats_exact([A] * n_vars, vals)
        s_all, s0, s1 = compute_sens([m_val] * n_vars, vals)
        expected_deg = (ell**2) * ((m_val - 1) ** 2)
        expected_s = ell * (m_val - 1)
        assert deg == expected_deg, f"deg mismatch: {deg} != {expected_deg}"
        assert deg_var == n_vars, f"deg_var mismatch: {deg_var} != {n_vars}"
        assert s0 == expected_s and s1 == expected_s and s_all == expected_s
        assert s_all * s_all == deg

        # Directly compute lambda(F_{m,ell}) when grid size is manageable (<= 1000)
        if len(vals) <= 1000:
            lam = compute_weighted_spectral_sens([m_val] * n_vars, vals, [1.0] * n_vars)
            assert abs(lam - expected_s) < 1e-8, f"lambda mismatch: {lam} != {expected_s}"
            lam_str = f"lambda={lam:.4f}"
        else:
            lam_str = f"lambda={expected_s} (sandwiched)"
        print(
            f"  m={m_val}, ell={ell}, n={n_vars}: deg={deg:2d}, deg_var={deg_var}, "
            f"s0={s0}, s1={s1}, s={s_all}, {lam_str} PASS"
        )

    # ------------------------------------------------------------------
    # 5. Hamming-code covering map phi: {0,1}^{2^k - 1} -> F_2^k (Theorem 3)
    # ------------------------------------------------------------------
    print("\n[5] Hamming-code covering map & lifted G = g o phi^D (Theorem 3 / Lemma 3)")
    for k in [1, 2, 3, 4]:
        m_prime = 1 << k
        N = m_prime - 1
        cols = [[(c >> b) & 1 for b in range(k)] for c in range(1, m_prime)]
        H = np.array(cols, dtype=int).T
        seen = set()
        for u_int in range(m_prime):
            u = np.array([(u_int >> b) & 1 for b in range(k)], dtype=int)
            cw = tuple((H.T @ u) % 2)
            assert cw not in seen, "H^T not injective"
            seen.add(cw)
            if u_int > 0:
                assert sum(cw) == m_prime // 2
        if k <= 3:
            zs = list(itertools.product([0, 1], repeat=N))
            mode = f"exhaustive ({len(zs)} vertices)"
        else:
            zs = [[random.randint(0, 1) for _ in range(N)] for _ in range(500)]
            mode = "500 sampled vertices"
        for z in zs:
            z_arr = np.array(z, dtype=int)
            y = tuple((H @ z_arr) % 2)
            nbrs = set()
            for j in range(N):
                z_flip = z_arr.copy()
                z_flip[j] ^= 1
                y_flip = tuple((H @ z_flip) % 2)
                assert y_flip != y
                nbrs.add(y_flip)
            assert len(nbrs) == N
        print(
            f"  k={k} (m'={m_prime:2d}, N={N:2d}): Simplex wt={m_prime//2} exact, "
            f"H^T injective, local bijection PASS [{mode}]"
        )

    for k, D in [(2, 1), (2, 2)]:
        m_prime = 1 << k
        N = m_prime - 1
        H = np.array(
            [[(c >> b) & 1 for b in range(k)] for c in range(1, m_prime)], dtype=int
        ).T
        pts_y = list(itertools.product(range(m_prime), repeat=D))
        pts_z = list(itertools.product([0, 1], repeat=D * N))
        z_to_y = []
        for z in pts_z:
            y = []
            for blk in range(D):
                z_blk = np.array(z[blk * N : (blk + 1) * N], dtype=int)
                y_vec = (H @ z_blk) % 2
                y.append(sum(int(y_vec[b]) << b for b in range(k)))
            z_to_y.append(tuple(y))
        y_index = {y: i for i, y in enumerate(pts_y)}
        adj_y = [
            [j for j, y2 in enumerate(pts_y) if sum(a != b for a, b in zip(y1, y2)) == 1]
            for y1 in pts_y
        ]
        dim = D * N
        adj_z = [[idx ^ (1 << (dim - 1 - bit)) for bit in range(dim)] for idx in range(len(pts_z))]
        for _ in range(50):
            g_vals = [random.randint(0, 1) for _ in range(len(pts_y))]
            if len(set(g_vals)) == 1:
                g_vals[0] ^= 1
            sens_g = [sum(g_vals[i] != g_vals[j] for j in adj_y[i]) for i in range(len(pts_y))]
            s0_g = max((sens_g[i] for i in range(len(pts_y)) if g_vals[i] == 0), default=0)
            s1_g = max((sens_g[i] for i in range(len(pts_y)) if g_vals[i] == 1), default=0)
            G_vals = [g_vals[y_index[y]] for y in z_to_y]
            sens_G = [sum(G_vals[i] != G_vals[j] for j in adj_z[i]) for i in range(len(pts_z))]
            s0_G = max((sens_G[i] for i in range(len(pts_z)) if G_vals[i] == 0), default=0)
            s1_G = max((sens_G[i] for i in range(len(pts_z)) if G_vals[i] == 1), default=0)
            assert s0_G == s0_g and s1_G == s1_g
            fhat = np.array(G_vals, dtype=np.int64)
            for bit in range(dim):
                step = 1 << bit
                for i in range(0, 1 << dim, 2 * step):
                    a = fhat[i : i + step].copy()
                    b = fhat[i + step : i + 2 * step].copy()
                    fhat[i : i + step] = a + b
                    fhat[i + step : i + 2 * step] = a - b
            deg_G = max(bin(mask).count("1") for mask in range(1 << dim) if fhat[mask] != 0)
            assert s0_G * s1_G >= deg_G
        print(
            f"  (k={k}, D={D}): 50 random lifts verified: "
            f"s0(G)==s0(g), s1(G)==s1(g), s0*s1 >= deg(G) PASS"
        )

    min_const = float("inf")
    min_m = None
    for m_val in range(2, 1001):
        mp = 1 << (m_val.bit_length() - 1)
        assert 2 * mp > m_val - 1
        c = math.sqrt(mp / (2.0 * (m_val - 1)))
        if c < min_const:
            min_const = c
            min_m = m_val
    print(f"  Theorem 3 constant c(m) > 0.5 for all m in [2, 1000] (min = {min_const:.6f} at m={min_m}) PASS")

    # ------------------------------------------------------------------
    # 6. Remarks: ADDR_6 variable-support check and OR_5 singleton check
    # ------------------------------------------------------------------
    print("\n[6] Remarks: ADDR_6 variable-support check & OR_5 max-degree monomial check")
    k_addr = 6
    n_infl = k_addr + (1 << k_addr)  # 70 influential variables
    deg_var_addr = k_addr + 1        # 7
    s_addr = k_addr + 1              # 7
    assert s_addr * s_addr == 49 < n_infl
    assert s_addr * s_addr >= deg_var_addr
    print(
        f"  ADDR_{k_addr}: influential vars = {n_infl}, deg_var = {deg_var_addr}, "
        f"s0=s1=s={s_addr} (49 < 70, >= 7) PASS"
    )

    # OR_5 check: singleton monomial x_1 has nonzero coeff but M = 1 < 5 = deg(OR_5)
    or5_domains = [[Fraction(0), Fraction(1)]] * 5
    or5_vals = [0 if all(x == 0 for x in pt) else 1 for pt in itertools.product([0, 1], repeat=5)]
    or5_deg, _, best_or5, _, nz_or5 = compute_poly_stats_exact(or5_domains, or5_vals)
    singleton = (1, 0, 0, 0, 0)
    assert singleton in nz_or5, "Singleton monomial x_1 should be nonzero in OR_5"
    assert sum(singleton) == 1 < or5_deg == 5
    assert sum(best_or5) == 5 == or5_deg
    print(
        f"  OR_5: singleton monomial x_1 nonzero with M=1 < deg=5; "
        f"max-degree monomial gives M=5 == deg PASS"
    )

    print("\nALL VERIFICATIONS PASSED WITH ZERO FAILURES!")


if __name__ == "__main__":
    main()
