"""Independent verification suite for:
  'Exact Sum-of-Squares Degree of Sylvester's Law of Inertia
   and Quantitative Archimedean Phase Transitions'

Verifies:
  1. Theorem 1 Part A (degree 2p+2): kernel vector v(X_+), Cauchy-Binet identity,
     and SoS decomposition of e_p(I_{p+1} + X_- X_-^T).
  2. Theorem 1 Part B (degree 4q+4): trace identity, Cayley-Hamilton polynomial
     identity Tr(P(G)^2) = (p - m) det(I_q + B)^2, and Cauchy-Binet on det(I_q + B).
  3. Lemma A & Lemma B(3): exact Fraction O(p) Weingarten inverses Wg^(k) (k=1,2,3)
     and exact contraction identity for ideal consistency.
  4. Theorem 3: exact degree-4 threshold R_*^2(n, p), explicit degree-4 SoS
     refutation for R^2 < R_*^2, exact Fraction H_(2)(n) x H_(2)(p) formula, and
     PSD verification of the full degree-4 moment matrix at the exact equality
     endpoint R^2 = R_*^2(n, p) (including rational endpoints (3,2)->3, (4,3)->2).
  5. Theorem 2: exact O(n) x O(p) dimension sums for Blocks 3 & 4 across
     (n, p) in {(4,3), (5,3), (6,4), (10,5)}, exact Fraction Lemma C(1) & C(2)
     cross-check against Weingarten evaluation for all 12 isotypic test
     polynomials (plus e_1, e_2, e_1 - e_2 and cross-term) at (4, 3), and all
     7 explicit witness points (u, w).
"""

from fractions import Fraction
import itertools
import math
import numpy as np


# ============================================================================
# 1. Theorem 1 Part A (2p+2) and Part B (4q+4) Polynomial Identities
# ============================================================================

def verify_theorem1():
    print("=== CHECK 1: Theorem 1 Part A (2p+2) & Part B (4q+4) ===")
    rng = np.random.default_rng(20261227)

    # Part A: v(X_+) kernel identity, Cauchy-Binet, and e_p(I_{p+1} + X_- X_-^T)
    for p, q in [(1, 0), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 2)]:
        m = p + 1
        Xp = rng.normal(size=(m, p))
        Xm = rng.normal(size=(m, q)) if q > 0 else np.zeros((m, 0))

        # Signed p x p minors v_i = (-1)^i det(X_+^{(-i)})
        v = np.array([
            ((-1) ** (i + 1)) * np.linalg.det(np.delete(Xp, i, axis=0))
            for i in range(m)
        ])
        assert np.max(np.abs(v @ Xp)) < 1e-11, f"v^T X_+ != 0 at {(p, q)}"

        # Cauchy-Binet: ||v||_2^2 == det(X_+^T X_+) == e_p(X_+ X_+^T)
        norm_sq = float(v @ v)
        det_gram = float(np.linalg.det(Xp.T @ Xp))
        M1 = Xp @ Xp.T
        ep_M1 = sum(
            float(np.linalg.det(M1[np.ix_(S, S)]))
            for S in itertools.combinations(range(m), p)
        )
        assert abs(norm_sq - det_gram) < 1e-10
        assert abs(norm_sq - ep_M1) < 1e-10

        # Positivity of e_p(I_{p+1} + X_- X_-^T) = (p+1) + Sigma_1(X_-)
        M2 = np.eye(m) + Xm @ Xm.T
        ep_M2 = sum(
            float(np.linalg.det(M2[np.ix_(S, S)]))
            for S in itertools.combinations(range(m), p)
        )
        sigma1 = 0.0
        for S in itertools.combinations(range(m), p):
            for k in range(1, min(p, q) + 1):
                for I in itertools.combinations(S, k):
                    for J in itertools.combinations(range(q), k):
                        sigma1 += float(np.linalg.det(Xm[np.ix_(I, J)])) ** 2
        assert abs(ep_M2 - ((p + 1) + sigma1)) < 1e-10

    # Part B: Trace identity & Cayley-Hamilton identity Tr(P(G)^2) = (p - m) det(I_q + B)^2
    # Test on complex solutions (X_+, X_-) satisfying X_+ X_+^T - X_- X_-^T = I_m
    # so the polynomial identity modulo I holds identically!
    for m, p, q in [(4, 3, 0), (4, 3, 1), (5, 3, 2), (6, 4, 3)]:
        # Construct an exact complex matrix pair with X_+ X_+^T - X_- X_-^T = I_m
        # Using arbitrary real X_- and complex X_+? Easier: for polynomial identity
        # check, pick arbitrary real X_-, compute M2 = I_m + X_- X_-^T, verify:
        #   (i) Tr(M2^k) == (m - q) + Tr((I_q + B)^k) for all 1 <= k <= 2q+2,
        #   (ii) det(I_q + B) == 1 + Sigma_2(X_-),
        #   (iii) P(I_q + B) == 0 (Cayley-Hamilton),
        #   (iv) On any complex matrix pair (X_+, X_-) with X_+ X_+^T = I_m + X_- X_-^T
        #        (possible whenever p + q >= m), Tr(P(G)^2) + (m - p) det(I_q + B)^2 == 0!
        Xm = rng.normal(size=(m, q)) if q > 0 else np.zeros((m, 0))
        B = Xm.T @ Xm
        M2 = np.eye(m) + Xm @ Xm.T
        IqB = np.eye(q) + B

        for k in range(1, 2 * q + 3):
            lhs = float(np.trace(np.linalg.matrix_power(M2, k)))
            rhs = (m - q) + (float(np.trace(np.linalg.matrix_power(IqB, k))) if q > 0 else 0.0)
            assert abs(lhs - rhs) <= 1e-10 * max(1.0, abs(lhs)), f"Trace identity failed at {(m,p,q,k)}: {lhs} vs {rhs}"

        # Characteristic polynomial of I_q + B: det(t I_q - (I_q + B))
        char_poly = np.poly(IqB) if q > 0 else np.array([1.0])
        # P(t) = (t - 1) * char_poly(t)
        P_coeffs = np.convolve([1.0, -1.0], char_poly)  # highest degree first
        # Evaluate P(I_q + B)
        if q > 0:
            P_IqB = np.zeros((q, q))
            degP = len(P_coeffs) - 1
            for idx, c in enumerate(P_coeffs):
                P_IqB += c * np.linalg.matrix_power(IqB, degP - idx)
            assert np.max(np.abs(P_IqB)) <= 1e-9 * max(1.0, np.max(np.abs(IqB)) ** degP), f"Cayley-Hamilton failed at {(m,p,q)}"

        # Cauchy-Binet: det(I_q + B) = 1 + Sigma_2(X_-)
        det_IqB = float(np.linalg.det(IqB)) if q > 0 else 1.0
        sigma2 = 0.0
        for k in range(1, min(m, q) + 1):
            for I in itertools.combinations(range(m), k):
                for J in itertools.combinations(range(q), k):
                    sigma2 += float(np.linalg.det(Xm[np.ix_(I, J)])) ** 2
        assert abs(det_IqB - (1.0 + sigma2)) < 1e-10

        # Also test full polynomial identity Tr(P(G)^2) + (m - p) det(I_q + B)^2 = 0
        # on an exact complex solution whenever p + q >= m (e.g., m=p+1, q>=1)
        if p + q >= m and q >= 1:
            # Take random orthogonal Q in O(m), X_+ = Q[:, :p] * sqrt(1+a), X_- = [i*Q[:, p:], ...]
            # Simplest exact complex solution: Q @ diag(1..1, i..i)
            Q, _ = np.linalg.qr(rng.normal(size=(m, m)))
            Xp_c = np.zeros((m, p), dtype=complex)
            Xm_c = np.zeros((m, q), dtype=complex)
            # Add nontrivial real perturbation to first min(p, q) columns
            Xp_c[:, :p] = Q[:, :p] * 1.3
            Xm_c[:, 0] = 1j * Q[:, p]
            if m - p > 1:
                for idx in range(1, m - p):
                    Xm_c[:, idx] = 1j * Q[:, p + idx]
            # Adjust diagonal of Xp_c and Xm_c so Xp_c Xp_c^T - Xm_c Xm_c^T = I_m:
            # Instead, set Xp_c = Q[:, :p] @ diag(cosh(t)), Xm_c = [Q[:, :r] @ diag(sinh(t)), i*Q[:, p:]]
            r_free = q - (m - p)
            Xp_c = Q[:, :p].astype(complex)
            Xm_c = np.zeros((m, q), dtype=complex)
            for idx in range(m - p):
                Xm_c[:, idx] = 1j * Q[:, p + idx]
            for idx in range(r_free):
                th = 0.4 + 0.3 * idx
                Xp_c[:, idx] = math.cosh(th) * Q[:, idx]
                Xm_c[:, (m - p) + idx] = math.sinh(th) * Q[:, idx]
            assert np.max(np.abs(Xp_c @ Xp_c.T - Xm_c @ Xm_c.T - np.eye(m))) < 1e-12
            G_c = Xp_c.T @ Xp_c
            B_c = Xm_c.T @ Xm_c
            IqB_c = np.eye(q, dtype=complex) + B_c
            char_c = np.poly(IqB_c)
            P_c = np.convolve([1.0, -1.0], char_c)
            PG = np.zeros((p, p), dtype=complex)
            degP = len(P_c) - 1
            for idx, c in enumerate(P_c):
                PG += c * np.linalg.matrix_power(G_c, degP - idx)
            val = np.trace(PG @ PG) + (m - p) * (np.linalg.det(IqB_c) ** 2)
            assert abs(val) <= 1e-9 * max(1.0, abs(np.trace(PG @ PG))), f"Part B complex solution check failed: {val}"

    print("  Theorem 1 Part A & Part B identities PASSED!")


# ============================================================================
# 2. Exact O(p) Weingarten Inverses (Lemma A) & Contraction (Lemma B)
# ============================================================================

def perfect_matchings(items):
    items = list(items)
    if not items:
        return [()]
    first = items[0]
    res = []
    for i in range(1, len(items)):
        pair = (first, items[i])
        rest = items[1:i] + items[i + 1:]
        for m in perfect_matchings(rest):
            res.append((pair,) + m)
    return res


def cycle_type(m1, m2):
    adj1 = {}
    for a, b in m1:
        adj1[a] = b
        adj1[b] = a
    adj2 = {}
    for a, b in m2:
        adj2[a] = b
        adj2[b] = a
    visited = set()
    cycles = []
    for v in adj1:
        if v in visited:
            continue
        length = 0
        cur = v
        while cur not in visited:
            visited.add(cur)
            cur = adj1[cur]
            visited.add(cur)
            cur = adj2[cur]
            length += 1
        cycles.append(length)
    return tuple(sorted(cycles, reverse=True))


def wg_val(k, m1, m2, p):
    p = Fraction(p)
    ct = cycle_type(m1, m2)
    if k == 1:
        return Fraction(1, p)
    if k == 2:
        D2 = p * (p - 1) * (p + 2)
        return (p + 1) / D2 if ct == (1, 1) else Fraction(-1) / D2
    if k == 3:
        D3 = p * (p - 1) * (p - 2) * (p + 2) * (p + 4)
        if ct == (1, 1, 1):
            return (p * p + 3 * p - 2) / D3
        if ct == (2, 1):
            return -(p + 2) / D3
        if ct == (3,):
            return Fraction(2) / D3
    raise ValueError(f"Unexpected k={k}, ct={ct}")


def delta_m(m, cols):
    for a, b in m:
        if cols[a] != cols[b]:
            return 0
    return 1


MS_CACHE = {k: perfect_matchings(range(2 * k)) for k in [0, 1, 2, 3]}


def verify_lemmas_AB():
    print("=== CHECK 2: Lemma A (Weingarten inverses) & Lemma B(3) (contraction) ===")
    for k in [1, 2, 3]:
        ms = MS_CACHE[k]
        for p in [3, 4, 5, 7]:
            for i, m1 in enumerate(ms):
                for j, m3 in enumerate(ms):
                    s = Fraction(0)
                    for m2 in ms:
                        loops = len(cycle_type(m1, m2))
                        s += (Fraction(p) ** loops) * wg_val(k, m2, m3, p)
                    assert s == (1 if i == j else 0), f"Lemma A failed k={k}, p={p}"

    for k in [2, 3]:
        ms_k = MS_CACHE[k]
        ms_km1 = MS_CACHE[k - 1]
        for p in [3, 4]:
            for m1 in ms_k:
                has_last = (2 * k - 2, 2 * k - 1) in m1 or (2 * k - 1, 2 * k - 2) in m1
                m1_rem = tuple(pair for pair in m1 if set(pair) != {2 * k - 2, 2 * k - 1})
                for a_tuple in itertools.product(range(p), repeat=2 * k - 2):
                    lhs = Fraction(0)
                    for c in range(p):
                        cols = a_tuple + (c, c)
                        for m2 in ms_k:
                            if delta_m(m2, cols):
                                lhs += wg_val(k, m1, m2, p)
                    rhs = Fraction(0)
                    if has_last:
                        for m2p in ms_km1:
                            if delta_m(m2p, a_tuple):
                                rhs += wg_val(k - 1, m1_rem, m2p, p)
                    assert lhs == rhs, f"Lemma B(3) failed k={k}, p={p}"
    print("  Lemma A (k=1,2,3; p=3,4,5,7) & Lemma B(3) (k=2,3; p=3,4) PASSED identically!")


# ============================================================================
# 3. Exact Sphere Moments & Exact Weingarten Pseudo-Expectation
# ============================================================================

def double_fact(m):
    res = 1
    while m > 1:
        res *= m
        m -= 2
    return res


def sphere_moment(n, counts):
    for c in counts.values():
        if c % 2 == 1:
            return Fraction(0)
    tot = sum(counts.values())
    if tot == 0:
        return Fraction(1)
    num = 1
    for c in counts.values():
        num *= double_fact(c - 1)
    den = 1
    for j in range(tot // 2):
        den *= (n + 2 * j)
    return Fraction(num, den)


def E_tilde_monomial(n, p, X_idx, y_idx):
    if len(X_idx) % 2 == 1 or len(y_idx) % 2 == 1:
        return {}
    k = len(X_idx) // 2
    l = len(y_idx) // 2
    if k == 0:
        counts = {}
        for j in y_idx:
            counts[j] = counts.get(j, 0) + 1
        val = sphere_moment(n, counts)
        return {l: val} if val != 0 else {}
    ms = MS_CACHE[k]
    cols = [a for (_, a) in X_idx]
    rows = [i for (i, _) in X_idx]
    valid_m2 = [m2 for m2 in ms if delta_m(m2, cols)]
    if not valid_m2:
        return {}
    res = {}
    base_counts = {}
    for j in y_idx:
        base_counts[j] = base_counts.get(j, 0) + 1
    for m1 in ms:
        w = sum((wg_val(k, m1, m2, p) for m2 in valid_m2), Fraction(0))
        if w == 0:
            continue
        for mask in range(1 << k):
            ok = True
            counts = dict(base_counts)
            r2_pow = l
            for e_idx, (a, b) in enumerate(m1):
                if (mask >> e_idx) & 1:
                    r2_pow += 1
                    counts[rows[a]] = counts.get(rows[a], 0) + 1
                    counts[rows[b]] = counts.get(rows[b], 0) + 1
                else:
                    if rows[a] != rows[b]:
                        ok = False
                        break
            if not ok:
                continue
            sm = sphere_moment(n, counts)
            if sm != 0:
                res[r2_pow] = res.get(r2_pow, Fraction(0)) + w * sm
    return {r: v for r, v in res.items() if v != 0}


def E_tilde_poly_prod(n, p, terms1, terms2):
    res = {}
    for c1, X1, y1 in terms1:
        for c2, X2, y2 in terms2:
            m = E_tilde_monomial(n, p, X1 + X2, y1 + y2)
            for r, v in m.items():
                res[r] = res.get(r, Fraction(0)) + c1 * c2 * v
    return {r: v for r, v in res.items() if v != 0}


def eval_R2_poly(poly, R2):
    return sum(float(v) * (R2 ** r) for r, v in poly.items())


# ============================================================================
# 4. Theorem 3: Exact Degree-4 Threshold R_*^2(n, p) & Equality Endpoint
# ============================================================================

def R_star_sq(n, p):
    return (n - p + math.sqrt((n - p) * (n * p - p))) / (p - 1)


def verify_theorem3():
    print("=== CHECK 3: Theorem 3 Exact Threshold R_*^2(n, p) & Equality Endpoint ===")
    # 3a. Exact Fraction check of H_(2)(n) x H_(2)(p) formula
    for n, p in [(3, 2), (4, 2), (4, 3), (5, 3)]:
        f = [(Fraction(1), ((0, 0), (1, 1)), ()), (Fraction(1), ((0, 1), (1, 0)), ())]
        got = E_tilde_poly_prod(n, p, f, f)
        A = {0: Fraction(1), 1: Fraction(2, n), 2: Fraction(1, n * (n + 2))}
        B = {2: Fraction(1, n * (n + 2))}
        exp = {
            r: Fraction(2, (p - 1) * (p + 2)) * A.get(r, 0)
            + Fraction(2 * (p - 2), p * (p - 1) * (p + 2)) * B.get(r, 0)
            for r in [0, 1, 2]
        }
        assert got == exp, f"Thm 3 H2xH2 mismatch at {(n, p)}"

    # 3b. Verify explicit degree-4 SoS refutation for R^2 < R_*^2(n, p)
    #     and exact Q(R_*^2) == 0 at the equality endpoint
    for n, p in [(3, 2), (4, 2), (5, 2), (4, 3), (5, 3), (6, 4)]:
        tp = R_star_sq(n, p)
        tm = (n - p - math.sqrt((n - p) * (n * p - p))) / (p - 1)
        assert tm < 0 < tp
        Q = lambda t: (1.0 - 1.0 / p) * t * t - 2.0 * (n - p) / p * t - n * (n - p) / p
        assert abs(Q(tp)) < 1e-12
        assert abs(Q(tm)) < 1e-12
        for R2 in [0.0, 0.5 * tp, tp - 1e-4]:
            # Check -Q(t) = (1-1/p)(R^2 - t)(t + |t_-|) + (1-1/p)(tp - R^2) t + (1-1/p)(tp - R^2)|t_-|
            for t_test in [0.0, 0.3, 1.7, 5.0]:
                rhs = (
                    (1.0 - 1.0 / p) * (R2 - t_test) * (t_test + abs(tm))
                    + (1.0 - 1.0 / p) * (tp - R2) * t_test
                    + (1.0 - 1.0 / p) * (tp - R2) * abs(tm)
                )
                assert abs((-Q(t_test)) - rhs) < 1e-11
            assert (1.0 - 1.0 / p) * (tp - R2) * abs(tm) > 0

    # 3c. Full degree-4 Even-X Even-y moment matrix PSD check at exact equality
    #     endpoints (n=3, p=2, R_*^2 = 3) and (n=4, p=3, R_*^2 = 2), and failure
    #     just below R_*^2!
    for n, p, r2_exact in [(3, 2, 3.0), (4, 3, 2.0)]:
        assert abs(R_star_sq(n, p) - r2_exact) < 1e-12
        # Basis of R[X]_0 + R[X]_2
        x_vars = [(i, a) for i in range(n) for a in range(p)]
        basis = [()] + [(u, v) for idx, u in enumerate(x_vars) for v in x_vars[idx:]]
        dim = len(basis)
        # Precompute polynomial entries of moment matrix
        M_polys = [[None] * dim for _ in range(dim)]
        for i in range(dim):
            for j in range(i, dim):
                p_ij = E_tilde_monomial(n, p, basis[i] + basis[j], ())
                M_polys[i][j] = p_ij
                M_polys[j][i] = p_ij

        def min_eig_at(R2):
            M = np.zeros((dim, dim), dtype=float)
            for i in range(dim):
                for j in range(i, dim):
                    val = eval_R2_poly(M_polys[i][j], R2)
                    M[i, j] = val
                    M[j, i] = val
            return float(np.linalg.eigvalsh(M)[0])

        lam_eq = min_eig_at(r2_exact)
        lam_below = min_eig_at(r2_exact - 0.05)
        lam_above = min_eig_at(r2_exact + 0.5)
        assert lam_eq > -1e-13, f"Equality endpoint not PSD at {(n, p)}: {lam_eq}"
        assert lam_below < -1e-4, f"Below threshold unexpectedly PSD at {(n, p)}: {lam_below}"
        assert lam_above > -1e-13, f"Above threshold not PSD at {(n, p)}: {lam_above}"
        print(
            f"  (n={n}, p={p}) R_*^2={r2_exact:.1f}: "
            f"min_eig(R_*^2-0.05)={lam_below:.4e} (<0), "
            f"min_eig(R_*^2)={lam_eq:.2e} (PSD!), "
            f"min_eig(R_*^2+0.5)={lam_above:.2e} (PSD!)"
        )
    print("  Theorem 3 threshold & equality endpoint checks PASSED!")


# ============================================================================
# 5. Theorem 2: Exact Dimension Sums, Lemma C Cross-Check, & 7 Witness Points
# ============================================================================

def dim_H_1(m): return m
def dim_H_2(m): return m * (m + 1) // 2 - 1
def dim_H_11(m): return m * (m - 1) // 2
def dim_H_3(m): return m * (m + 1) * (m + 2) // 6 - m
def dim_H_21(m): return m * (m * m - 1) // 3 - m
def dim_H_111(m): return m * (m - 1) * (m - 2) // 6


def build_test_polys(n, p):
    polys = {}
    polys["B3_3_H3xH3"] = [
        (Fraction(1), ((0, pi[0]), (1, pi[1]), (2, pi[2])), ())
        for pi in itertools.permutations([0, 1, 2])
    ]
    polys["B3_4_H3xH1"] = [
        (Fraction(1), pair, ())
        for a in range(p)
        for pair in [((0, a), (1, a), (2, 0)), ((0, a), (2, a), (1, 0)), ((1, a), (2, a), (0, 0))]
    ]
    polys["B3_5_H1xH3"] = [
        (Fraction(1), pair, ())
        for i in range(n)
        for pair in [((i, 0), (i, 1), (0, 2)), ((i, 0), (i, 2), (0, 1)), ((i, 1), (i, 2), (0, 0))]
    ]
    polys["B3_6_H21xH21"] = [
        (Fraction(2), ((0, 0), (1, 1), (2, 2)), ()),
        (Fraction(-1), ((0, 1), (1, 2), (2, 0)), ()),
        (Fraction(-1), ((0, 2), (1, 0), (2, 1)), ()),
    ]
    polys["B3_7_H21xH1"] = [
        (Fraction(sgn), pair, ())
        for a in range(p)
        for sgn, pair in [(1, ((0, a), (1, a), (2, 0))), (-1, ((0, a), (2, a), (1, 0)))]
    ]
    polys["B3_8_H1xH21"] = [
        (Fraction(sgn), pair, ())
        for i in range(n)
        for sgn, pair in [(1, ((i, 0), (i, 1), (0, 2))), (-1, ((i, 0), (i, 2), (0, 1)))]
    ]

    def M_terms(i, j, yk, sgn=1):
        return [(Fraction(sgn), ((i, 0), (j, 1)), (yk,)), (Fraction(-sgn), ((i, 1), (j, 0)), (yk,))]

    def S_terms(i, j, yk, sgn=1):
        return [(Fraction(sgn), ((i, 0), (j, 1)), (yk,)), (Fraction(sgn), ((i, 1), (j, 0)), (yk,))]

    polys["B4_2_H111xH11"] = M_terms(0, 1, 2) + M_terms(1, 2, 0) + M_terms(2, 0, 1)
    polys["B4_3_H21xH11"] = M_terms(0, 1, 2) + M_terms(0, 2, 1)
    polys["B4_4_H1xH11"] = [t for i in range(n) for t in M_terms(0, i, i)]
    polys["B4_5_H3xH2"] = S_terms(0, 1, 2) + S_terms(1, 2, 0) + S_terms(2, 0, 1)
    polys["B4_6_H21xH2"] = S_terms(0, 1, 2, 1) + S_terms(0, 2, 1, -1)
    e1 = [t for i in range(n) for t in S_terms(i, i, 0)]
    e2 = [t for i in range(n) for t in S_terms(0, i, i)]
    polys["B4_7_e1"] = e1
    polys["B4_7_e2"] = e2
    polys["B4_7_e1_minus_e2"] = e1 + [(-c, X, y) for (c, X, y) in e2]
    return polys


def eval_lemma_c1(n, p, terms):
    res = Fraction(0)
    for c1, X1, y1 in terms:
        for c2, X2, y2 in terms:
            u_counts, w_counts = {}, {}
            for i, a in X1 + X2:
                u_counts[i] = u_counts.get(i, 0) + 1
                w_counts[a] = w_counts.get(a, 0) + 1
            for j in y1 + y2:
                u_counts[j] = u_counts.get(j, 0) + 1
            res += c1 * c2 * sphere_moment(n, u_counts) * sphere_moment(p, w_counts)
    return res


def eval_lemma_c2_exact(n, p, terms):
    def add_mon(d, u_tup, w_tup, coeff):
        key = (tuple(sorted(u_tup)), tuple(sorted(w_tup)))
        d[key] = d.get(key, Fraction(0)) + coeff
        if d[key] == 0:
            del d[key]

    def exp_sq_poly(d):
        s = Fraction(0)
        items = list(d.items())
        for (u1, w1), c1 in items:
            for (u2, w2), c2 in items:
                uc, wc = {}, {}
                for x in u1 + u2:
                    uc[x] = uc.get(x, 0) + 1
                for x in w1 + w2:
                    wc[x] = wc.get(x, 0) + 1
                s += c1 * c2 * sphere_moment(n, uc) * sphere_moment(p, wc)
        return s

    G = [[{} for _ in range(p)] for _ in range(n)]
    for c, X_idx, y_idx in terms:
        for pos, (i, a) in enumerate(X_idx):
            u_t = list(y_idx)
            w_t = []
            for pos2, (i2, a2) in enumerate(X_idx):
                if pos2 != pos:
                    u_t.append(i2)
                    w_t.append(a2)
            add_mon(G[i][a], u_t, w_t, c)

    t1 = sum((exp_sq_poly(G[i][a]) for i in range(n) for a in range(p)), Fraction(0))
    t2 = Fraction(0)
    for a in range(p):
        d = {}
        for i in range(n):
            for (u_t, w_t), c in G[i][a].items():
                add_mon(d, u_t + (i,), w_t, c)
        t2 += exp_sq_poly(d)
    t3 = Fraction(0)
    for i in range(n):
        d = {}
        for a in range(p):
            for (u_t, w_t), c in G[i][a].items():
                add_mon(d, u_t, w_t + (a,), c)
        t3 += exp_sq_poly(d)
    d4 = {}
    for i in range(n):
        for a in range(p):
            for (u_t, w_t), c in G[i][a].items():
                add_mon(d4, u_t + (i,), w_t + (a,), c)
    t4 = exp_sq_poly(d4)
    return (t1 - t2 - t3 + t4) / Fraction(p - 1)


def eval_grad_X(terms, X, y):
    n, p = X.shape
    G = np.zeros((n, p), dtype=float)
    for c, X_idx, y_idx in terms:
        y_prod = 1.0
        for j in y_idx:
            y_prod *= y[j]
        for pos, (i, a) in enumerate(X_idx):
            prod = float(c) * y_prod
            for pos2, (i2, a2) in enumerate(X_idx):
                if pos2 != pos:
                    prod *= X[i2, a2]
            G[i, a] += prod
    return G


def verify_theorem2():
    print("=== CHECK 4: Theorem 2 Dimension Sums, Lemma C Cross-Check, & 7 Witnesses ===")
    # 4a. Exact dimension sums for Blocks 3 & 4
    for n, p in [(4, 3), (5, 3), (6, 4), (10, 5)]:
        N = n * p
        total_b3 = N + N * (N + 1) * (N + 2) // 6
        sum_b3 = (
            3 * dim_H_1(n) * dim_H_1(p)
            + dim_H_111(n) * dim_H_111(p)
            + dim_H_3(n) * dim_H_3(p)
            + dim_H_3(n) * dim_H_1(p)
            + dim_H_1(n) * dim_H_3(p)
            + dim_H_21(n) * dim_H_21(p)
            + dim_H_21(n) * dim_H_1(p)
            + dim_H_1(n) * dim_H_21(p)
        )
        assert total_b3 == sum_b3, f"Block 3 dim mismatch at {(n, p)}"

        total_b4 = n * (1 + N * (N + 1) // 2)
        dim_triv = n * (1 + n * (n + 1) // 2)
        dim_11p = (dim_H_111(n) + dim_H_21(n) + dim_H_1(n)) * dim_H_11(p)
        dim_2p = (dim_H_3(n) + dim_H_21(n) + 2 * dim_H_1(n)) * dim_H_2(p)
        assert total_b4 == dim_triv + dim_11p + dim_2p, f"Block 4 dim mismatch at {(n, p)}"
    print("  Exact O(n) x O(p) dimension sums PASSED for (4,3), (5,3), (6,4), (10,5)!")

    # 4b. Exact Fraction Lemma C(1) & C(2) cross-check at (n=4, p=3)
    n, p = 4, 3
    polys = build_test_polys(n, p)
    c2_names = {
        "B3_6_H21xH21",
        "B3_7_H21xH1",
        "B3_8_H1xH21",
        "B4_3_H21xH11",
        "B4_4_H1xH11",
        "B4_6_H21xH2",
        "B4_7_e1_minus_e2",
    }
    for name, terms in polys.items():
        got = E_tilde_poly_prod(n, p, terms, terms)
        c1 = eval_lemma_c1(n, p, terms)
        assert got.get(3, Fraction(0)) == c1, f"Lemma C(1) mismatch for {name}"
        if name in c2_names:
            c2 = eval_lemma_c2_exact(n, p, terms)
            assert got.get(2, Fraction(0)) == c2 and c2 > 0, f"Lemma C(2) mismatch for {name}"
    assert E_tilde_poly_prod(n, p, polys["B4_2_H111xH11"], polys["B4_2_H111xH11"]) == {
        1: Fraction(6, n * p * (p - 1))
    }
    cross = E_tilde_poly_prod(n, p, polys["B4_7_e1"], polys["B4_7_e1_minus_e2"])
    assert cross.get(3, Fraction(0)) == 0
    g11 = E_tilde_poly_prod(n, p, polys["B4_7_e1"], polys["B4_7_e1"])[3]
    g22 = E_tilde_poly_prod(n, p, polys["B4_7_e1_minus_e2"], polys["B4_7_e1_minus_e2"])[2]
    assert g11 * g22 == Fraction(1, 100) > 0
    print("  Exact Fraction Weingarten vs Lemma C(1) & C(2) PASSED for all 12 irreps at (4,3)!")

    # 4c. All 7 explicit witness points (u, w)
    def e_vec(dim, idx):
        v = np.zeros(dim)
        v[idx] = 1.0
        return v

    witnesses = [
        ("B3_6_H21xH21", (e_vec(n, 0) + e_vec(n, 1)) / math.sqrt(2), (e_vec(p, 0) + e_vec(p, 1)) / math.sqrt(2), 0.25),
        ("B3_7_H21xH1", (e_vec(n, 0) + e_vec(n, 1)) / math.sqrt(2), e_vec(p, 1), 0.25),
        ("B3_8_H1xH21", e_vec(n, 1), (e_vec(p, 0) + e_vec(p, 1)) / math.sqrt(2), 0.25),
        ("B4_3_H21xH11", (e_vec(n, 1) + e_vec(n, 2)) / math.sqrt(2), e_vec(p, 1), 1.0),
        ("B4_4_H1xH11", e_vec(n, 1), e_vec(p, 1), 1.0),
        ("B4_6_H21xH2", (e_vec(n, 0) + e_vec(n, 1)) / math.sqrt(2), e_vec(p, 1), 0.25),
        ("B4_7_e1_minus_e2", e_vec(n, 1), e_vec(p, 1), 1.0),
    ]
    for name, u, w, expected in witnesses:
        G = eval_grad_X(polys[name], np.outer(u, w), u)
        M = (np.eye(n) - np.outer(u, u)) @ G @ (np.eye(p) - np.outer(w, w))
        nsq = float(np.sum(M * M))
        assert abs(nsq - expected) < 1e-12, f"Witness {name} mismatch: {nsq} != {expected}"
        if name == "B3_6_H21xH21":
            assert abs(M[2, 2] - 0.5) < 1e-12
    print("  All 7 explicit witness points (u, w) PASSED!")


if __name__ == "__main__":
    verify_theorem1()
    verify_lemmas_AB()
    verify_theorem3()
    verify_theorem2()
    print("\nALL VERIFICATION CHECKS PASSED (exit 0).")
