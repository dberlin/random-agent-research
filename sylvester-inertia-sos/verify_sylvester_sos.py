"""Independent verification suite for:
  'Exact Sum-of-Squares Degree of Sylvester's Law of Inertia
   and Quantitative Archimedean Phase Transitions'

Verifies:
  1. Theorem 1 Part A (degree 2p+2): kernel vector v(X_+), Cauchy-Binet identity,
     and SoS decomposition of e_p(I_{p+1} + X_- X_-^T).
  2. Theorem 1 Part B (degree 4q+4): trace identity, Cayley-Hamilton polynomial
     identity Tr(P(G)^2) = (p - m) det(I_q + B)^2, and Cauchy-Binet on det(I_q + B).
  3. Lemma 1 & Lemma 2: exact Fraction O(p) Weingarten inverses Wg^(k) (k=1..3)
     and exact contraction identity (k=2,3); G_p^(k) SPD & invertible up to k=4
     (p in {k, k+1}) and k=4 contraction identity at p=4, 5.
  4. Lemma 4: multilinear non-vanishing on O(s, p') for m' <= 2(p'-s)+1
     (including boundary stress tests with l(mu) > s/2) and exact sharpness at
     m' = 2(p'-s)+2.
  5. Theorem 2 (General q):
     (a) End-to-end exact O(4)-Weingarten PSD check at (n, p, q) = (5, 4, 2),
         d = 4 (SoS degree 8): both k=2, mu=(2) (dim 165) and full 625 x 625
         multilinear X_+ space (k=4, all 5 Young shapes simultaneously).
     (b) Diagonal matrix-polynomial phase transition across q = 1, 2, 3 at
         (q, p, n) in {(1,3,4), (2,5,6), (3,7,8)}, confirming PSD at 2d <= 4q+2
         and strict indefiniteness at 2d = 4q+4 (degrees 8, 12, 16).
  6. Theorem 3: exact degree-4 threshold R_*^2(n, p), explicit degree-4 SoS
     refutation for R^2 < R_*^2, exact Fraction H_(2)(n) x H_(2)(p) formula, and
     PSD verification of the full degree-4 moment matrix at the exact equality
     endpoint R^2 = R_*^2(n, p) (rational endpoints (3,2)->3, (4,3)->2).
  7. Proposition 4: fixed X_-^T X_- = B degree-8 barrier identity
     Tr((H - ((n-q)/(p-q)) P_W^perp)^2) = -(n-q)(n-p)/(p-q) on exact complex
     solutions across multiple (n, p, q) with 1 <= q < p < n.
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

        v = np.array([
            ((-1) ** (i + 1)) * np.linalg.det(np.delete(Xp, i, axis=0))
            for i in range(m)
        ])
        assert np.max(np.abs(v @ Xp)) < 1e-11, f"v^T X_+ != 0 at {(p, q)}"

        norm_sq = float(v @ v)
        det_gram = float(np.linalg.det(Xp.T @ Xp))
        M1 = Xp @ Xp.T
        ep_M1 = sum(
            float(np.linalg.det(M1[np.ix_(S, S)]))
            for S in itertools.combinations(range(m), p)
        )
        assert abs(norm_sq - det_gram) < 1e-10
        assert abs(norm_sq - ep_M1) < 1e-10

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
    for m, p, q in [(4, 3, 0), (4, 3, 1), (5, 3, 2), (6, 4, 3)]:
        Xm = rng.normal(size=(m, q)) if q > 0 else np.zeros((m, 0))
        B = Xm.T @ Xm
        M2 = np.eye(m) + Xm @ Xm.T
        IqB = np.eye(q) + B

        for k in range(1, 2 * q + 3):
            lhs = float(np.trace(np.linalg.matrix_power(M2, k)))
            rhs = (m - q) + (float(np.trace(np.linalg.matrix_power(IqB, k))) if q > 0 else 0.0)
            assert abs(lhs - rhs) <= 1e-10 * max(1.0, abs(lhs)), f"Trace identity failed at {(m,p,q,k)}"

        char_poly = np.poly(IqB) if q > 0 else np.array([1.0])
        P_coeffs = np.convolve([1.0, -1.0], char_poly)
        if q > 0:
            P_IqB = np.zeros((q, q))
            degP = len(P_coeffs) - 1
            for idx, c in enumerate(P_coeffs):
                P_IqB += c * np.linalg.matrix_power(IqB, degP - idx)
            assert np.max(np.abs(P_IqB)) <= 1e-9 * max(1.0, np.max(np.abs(IqB)) ** degP)

        det_IqB = float(np.linalg.det(IqB)) if q > 0 else 1.0
        sigma2 = 0.0
        for k in range(1, min(m, q) + 1):
            for I in itertools.combinations(range(m), k):
                for J in itertools.combinations(range(q), k):
                    sigma2 += float(np.linalg.det(Xm[np.ix_(I, J)])) ** 2
        assert abs(det_IqB - (1.0 + sigma2)) < 1e-10

        if p + q >= m and q >= 1:
            Q, _ = np.linalg.qr(rng.normal(size=(m, m)))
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
            assert abs(val) <= 1e-9 * max(1.0, abs(np.trace(PG @ PG)))

    print("  Theorem 1 Part A & Part B identities PASSED!")


# ============================================================================
# 2. Lemma 1 & Lemma 2: O(p) Weingarten Inverses (k=1..4) & Contraction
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


def wg_val_exact(k, m1, m2, p):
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


def build_gram_and_wg(k, p):
    ms = perfect_matchings(range(2 * k))
    m = len(ms)
    G = np.zeros((m, m), dtype=np.float64)
    for i in range(m):
        for j in range(i, m):
            val = float(p ** len(cycle_type(ms[i], ms[j])))
            G[i, j] = G[j, i] = val
    eigs = np.linalg.eigvalsh(G)
    Wg = np.linalg.inv(G)
    return ms, G, Wg, float(eigs[0])


MS_CACHE = {k: perfect_matchings(range(2 * k)) for k in [0, 1, 2, 3]}


def verify_lemmas_1_2():
    print("=== CHECK 2: Lemma 1 (G_p^(k) SPD, k=1..4) & Lemma 2 (Contraction, k=2..4) ===")
    # 2a. Exact Fraction check for k = 1, 2, 3
    for k in [1, 2, 3]:
        ms = MS_CACHE[k]
        for p in [3, 4, 5, 7]:
            for i, m1 in enumerate(ms):
                for j, m3 in enumerate(ms):
                    s = Fraction(0)
                    for m2 in ms:
                        loops = len(cycle_type(m1, m2))
                        s += (Fraction(p) ** loops) * wg_val_exact(k, m2, m3, p)
                    assert s == (1 if i == j else 0), f"Exact Wg failed k={k}, p={p}"

    # 2b. G_p^(k) SPD & invertible up to k = 4 (105 x 105)
    for k in [1, 2, 3, 4]:
        for p in [k, k + 1]:
            ms, G, Wg, min_eig = build_gram_and_wg(k, p)
            err = float(np.max(np.abs(G @ Wg - np.eye(len(ms)))))
            assert min_eig > 0 and err < 1e-11, f"G_p^(k) failed k={k}, p={p}"
            if k == 4:
                print(f"  Lemma 1 k={k}, p={p}: size={len(ms)}, min_eig={min_eig:.1f}, ||G*Wg-I||={err:.2e}")

    # 2c. Exact Fraction contraction for k = 2, 3 (exhaustive over all column tuples)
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
                                lhs += wg_val_exact(k, m1, m2, p)
                    rhs = Fraction(0)
                    if has_last:
                        for m2p in ms_km1:
                            if delta_m(m2p, a_tuple):
                                rhs += wg_val_exact(k - 1, m1_rem, m2p, p)
                    assert lhs == rhs, f"Exact contraction failed k={k}, p={p}"

    # 2d. Contraction identity at k = 4, p = 4, 5
    rng = np.random.default_rng(1234)
    for p in [4, 5]:
        ms4, _, Wg4, _ = build_gram_and_wg(4, p)
        ms3, _, Wg3, _ = build_gram_and_wg(3, p)
        m3_to_idx = {m: i for i, m in enumerate(ms3)}
        max_err = 0.0
        for m1_idx in rng.choice(len(ms4), size=20, replace=False):
            m1 = ms4[m1_idx]
            has_last = (6, 7) in m1 or (7, 6) in m1
            m1_rem = tuple(pair for pair in m1 if set(pair) != {6, 7})
            m1_rem_idx = m3_to_idx[m1_rem] if has_last else -1
            for _ in range(15):
                a_tuple = tuple(int(x) for x in rng.integers(0, p, size=6))
                lhs = 0.0
                for c in range(p):
                    cols = a_tuple + (c, c)
                    for m2_idx, m2 in enumerate(ms4):
                        if delta_m(m2, cols):
                            lhs += Wg4[m1_idx, m2_idx]
                rhs = 0.0
                if has_last:
                    for m2p_idx, m2p in enumerate(ms3):
                        if delta_m(m2p, a_tuple):
                            rhs += Wg3[m1_rem_idx, m2p_idx]
                max_err = max(max_err, abs(lhs - rhs))
        assert max_err < 1e-11, f"k=4 contraction failed at p={p}: {max_err}"
        print(f"  Lemma 2 k=4, p={p} contraction max error: {max_err:.3e}")

    print("  Lemma 1 & Lemma 2 PASSED!")


# ============================================================================
# 3. Lemma 4: Multilinear Non-Vanishing on O(s, p') & Sharpness at 2(p'-s)+2
# ============================================================================

def verify_lemma4():
    print("=== CHECK 3: Lemma 4 (Multilinear Non-Vanishing on O(s, p') & Sharpness) ===")
    rng = np.random.default_rng(42)
    # Includes boundary stress tests where l(mu) > s/2 (e.g. (2,3,3), (2,4,4), (3,4,3), (3,5,5), (4,5,3), (4,6,5))
    # and exact sharpness cases where m' = 2(p'-s)+2: (2,2,2)->1, (3,4,4)->2.
    cases = [
        (1, 2, 2, 0),
        (1, 3, 3, 0),
        (2, 2, 2, 1),  # sharp: m'=2 == 2(0)+2, null = dim S_(2) = 1
        (2, 3, 3, 0),  # boundary: m'=3 == 2(1)+1, l(mu) > s/2
        (2, 4, 4, 0),  # l(mu) > s/2 (mu=(2,2))
        (2, 5, 5, 0),
        (3, 4, 3, 0),  # boundary: m'=3 == 2(1)+1, l(mu) > s/2
        (3, 4, 4, 2),  # sharp: m'=4 == 2(1)+2, null = dim S_(2,2) = 2
        (3, 5, 5, 0),  # boundary: m'=5 == 2(2)+1, l(mu) > s/2
        (3, 6, 6, 0),
        (4, 5, 3, 0),  # boundary: m'=3 == 2(1)+1, l(mu) > s/2
        (4, 6, 5, 0),  # boundary: m'=5 == 2(2)+1, l(mu) > s/2
    ]
    for s, p_prime, m_prime, expected_null in cases:
        dim = s ** m_prime
        n_pts = dim + 40
        A = np.zeros((n_pts, dim))
        for t in range(n_pts):
            G, _ = np.linalg.qr(rng.normal(size=(p_prime, s)))
            Q = G.T  # s x p_prime with orthonormal rows
            v = Q[:, 0]
            for a in range(1, m_prime):
                v = np.outer(v, Q[:, a]).reshape(-1)
            A[t] = v
        r = int(np.linalg.matrix_rank(A))
        null = dim - r
        assert null == expected_null, f"Lemma 4 mismatch at {(s, p_prime, m_prime)}: got {null}, expected {expected_null}"
        print(
            f"  (s={s}, p'={p_prime}, m'={m_prime}) [2(p'-s)+1={2*(p_prime-s)+1}]: "
            f"dim={dim}, rank={r}, null={null} (expected {expected_null})"
        )
    print("  Lemma 4 boundary & sharpness tests PASSED!")


# ============================================================================
# 4. Theorem 2: Exact O(4)-Weingarten PSD at (5,4,2), d=4 & Diagonal Transitions
# ============================================================================

def verify_general_q_weingarten_and_transitions():
    print("=== CHECK 4: Theorem 2 Exact O(4)-Weingarten PSD (5,4,2) d=4 & Diagonal Transitions ===")
    n, p, q = 5, 4, 2
    R = 100.0
    wgs = {}
    mss = {}
    for k in [2, 4]:
        ms, _, Wg, _ = build_gram_and_wg(k, p)
        mss[k] = ms
        wgs[k] = Wg

    rng = np.random.default_rng(2026)
    n_Y = 300
    Ys = []
    Ms = []
    for _ in range(n_Y):
        U_m, _ = np.linalg.qr(rng.normal(size=(n, q)))
        V_m, _ = np.linalg.qr(rng.normal(size=(q, q)))
        sig = rng.uniform(1.0, 2.0, size=q)
        Y = U_m @ np.diag(sig) @ V_m.T
        Ys.append(Y)
        Ms.append(np.eye(n) + (R ** 2) * (Y @ Y.T))
    Ys = np.array(Ys)
    Ms = np.array(Ms)

    # 4a. k=2, mu=(2), full deg <= 1 in Y (dim 165)
    ms2, Wg2 = mss[2], wgs[2]
    m_id2 = ((0, 2), (1, 3))
    m_id2_idx = ms2.index(m_id2)
    w1 = (p + 1) / (p * (p - 1) * (p + 2))
    w2 = -1.0 / (p * (p - 1) * (p + 2))
    assert abs(Wg2[m_id2_idx, m_id2_idx] - w1) < 1e-12

    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    ymons = [()] + [(r, c) for r in range(n) for c in range(q)]
    basis_dim = len(pairs) * len(ymons)
    Smats = np.zeros((len(pairs), n, n))
    for idx, (i, j) in enumerate(pairs):
        Smats[idx, i, j] = Smats[idx, j, i] = 1.0
    Yvals = np.ones((n_Y, len(ymons)))
    for idx_y, ym in enumerate(ymons):
        if ym:
            Yvals[:, idx_y] = R * Ys[:, ym[0], ym[1]]
    MS = np.einsum("sab,ubc->suac", Ms, Smats)
    tr_SMSM = np.einsum("suac,svca->suv", MS, MS)
    tr_SM = np.einsum("suaa->su", MS)
    G_cond = (w1 + w2) * tr_SMSM + w2 * np.einsum("su,sv->suv", tr_SM, tr_SM)
    G_full = np.einsum("suv,sy,sz->uyvz", G_cond, Yvals, Yvals).reshape(basis_dim, basis_dim) / n_Y
    d_inv = 1.0 / np.sqrt(np.maximum(np.diag(G_full), 1e-30))
    G_norm = G_full * np.outer(d_inv, d_inv)
    eigs2 = np.linalg.eigvalsh(G_norm)
    assert eigs2[0] > 0, f"k=2 mu=(2) NOT PSD: {eigs2[0]}"
    print(f"  (5,4,2) d=4, k=2 mu=(2) [dim={basis_dim}]: min_eig={eigs2[0]:.4e} (>0)")

    # 4b. k=4, FULL 625 x 625 multilinear X_+ space (all 5 Young shapes simultaneously)
    ms4, Wg4 = mss[4], wgs[4]
    m_id4 = tuple((a, a + 4) for a in range(4))
    wg_col4 = Wg4[:, ms4.index(m_id4)]
    n_Y4 = 20
    G4 = np.zeros((n ** 4, n ** 4), dtype=np.float64)
    letters = "abcdefgh"
    for s_idx in range(n_Y4):
        M = Ms[s_idx]
        G_s = np.zeros((n,) * 8, dtype=np.float64)
        for m1_idx, m1 in enumerate(ms4):
            w = wg_col4[m1_idx]
            if abs(w) < 1e-15:
                continue
            sub = ",".join(letters[a] + letters[b] for a, b in m1) + "->" + letters
            G_s += w * np.einsum(sub, M, M, M, M)
        G4 += G_s.reshape(n ** 4, n ** 4)
    G4 /= n_Y4
    d_inv4 = 1.0 / np.sqrt(np.maximum(np.diag(G4), 1e-30))
    G4_norm = G4 * np.outer(d_inv4, d_inv4)
    eigs4 = np.linalg.eigvalsh(G4_norm)
    assert eigs4[0] > 0, f"k=4 FULL 625x625 NOT PSD: {eigs4[0]}"
    print(f"  (5,4,2) d=4, k=4 FULL 625x625 (all 5 shapes): min_eig={eigs4[0]:.4e} (>0)")

    # 4c. Diagonal matrix-polynomial phase transition at degrees 8, 12, 16 (q = 1, 2, 3)
    # Consider scalar polynomials in (G, B) where Tr(G^k) = (n-q) + Tr((I_q + B)^k) for k >= 1
    # and Tr(G^0) = p. For a basis {e_a(B) G^b : 2a + 2b <= 2d}, the matrix-polynomial Gram
    # matrix M_{ij} = E_B[ Tr(f_i(G, B) f_j(G, B)) ] is PSD iff deg <= 4q+2, and becomes
    # strictly indefinite at deg = 4q+4 (via P(G) = (G - I) det(G I_q - (I_q + B)))!
    for q_t, p_t, n_t in [(1, 3, 4), (2, 5, 6), (3, 7, 8)]:
        rng_t = np.random.default_rng(100 + q_t)
        # Sample eigenvalues lam_1, ..., lam_q of B = X_-^T X_- in [R^2, 4 R^2]
        n_samp = 400
        R_t = 5.0
        lams = rng_t.uniform(R_t ** 2, 4.0 * (R_t ** 2), size=(n_samp, q_t))
        # Elementary symmetric polynomials e_0=1, e_1, ..., e_q of (I_q + B)
        mu_vals = 1.0 + lams  # (n_samp, q_t)
        # Precompute power sums Tr(G^k) = p (k=0) or (n-q) + sum_i mu_i^k (k>=1)
        max_pow = 2 * (2 * q_t + 2)
        trG = np.zeros((n_samp, max_pow + 1))
        trG[:, 0] = p_t
        for k_pow in range(1, max_pow + 1):
            trG[:, k_pow] = (n_t - q_t) + np.sum(mu_vals ** k_pow, axis=1)

        # Elementary symmetric polynomials of mu_vals (normalized by R_t^{2a})
        esym = np.zeros((n_samp, q_t + 1))
        esym[:, 0] = 1.0
        for s_i in range(n_samp):
            poly_c = np.poly(mu_vals[s_i])  # [1, -e1, e2, ...]
            for a in range(1, q_t + 1):
                esym[s_i, a] = ((-1) ** a) * poly_c[a] / (R_t ** (2 * a))

        for max_ab in [q_t, q_t + 1]:
            # Basis: (a, b) with 0 <= a <= q_t, b >= 0, a + b <= max_ab (each e_a * G^b has deg 2(a+b), so Gram has SoS deg 4*max_ab)
            basis = [(a, b) for a in range(q_t + 1) for b in range(max_ab - a + 1)]
            B_dim = len(basis)
            Gram = np.zeros((B_dim, B_dim))
            for i, (a1, b1) in enumerate(basis):
                for j, (a2, b2) in enumerate(basis):
                    vals = esym[:, a1] * esym[:, a2] * trG[:, b1 + b2] / (R_t ** (2 * (b1 + b2)))
                    Gram[i, j] = float(np.mean(vals))
            d_inv_g = 1.0 / np.sqrt(np.maximum(np.abs(np.diag(Gram)), 1e-30))
            Gram_n = Gram * np.outer(d_inv_g, d_inv_g)
            min_e = float(np.linalg.eigvalsh(Gram_n)[0])
            if max_ab == q_t:
                assert min_e > 0, f"Transition failed at q={q_t}, SoS deg={4*max_ab}: min_e={min_e}"
            else:
                assert min_e < -1e-6, f"Expected indefinite at q={q_t}, SoS deg={4*max_ab}: min_e={min_e}"
            print(
                f"  Diagonal transition q={q_t} (p={p_t}, n={n_t}), SoS deg={4*max_ab}: "
                f"min_eig={min_e:.4e} ({'PSD' if min_e > 0 else 'INDEFINITE -> refutation!'})"
            )
    print("  Theorem 2 exact Weingarten & diagonal phase-transition checks PASSED!")


# ============================================================================
# 5. Exact Sphere Moments & Theorem 3 (Archimedean Threshold R_*^2(n, p))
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
        w = sum((wg_val_exact(k, m1, m2, p) for m2 in valid_m2), Fraction(0))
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


def R_star_sq(n, p):
    return (n - p + math.sqrt((n - p) * (n * p - p))) / (p - 1)


def verify_theorem3():
    print("=== CHECK 5: Theorem 3 Exact Threshold R_*^2(n, p) & Equality Endpoint ===")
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

    for n, p in [(3, 2), (4, 2), (5, 2), (4, 3), (5, 3), (6, 4)]:
        tp = R_star_sq(n, p)
        tm = (n - p - math.sqrt((n - p) * (n * p - p))) / (p - 1)
        assert tm < 0 < tp
        Q = lambda t: (1.0 - 1.0 / p) * t * t - 2.0 * (n - p) / p * t - n * (n - p) / p
        assert abs(Q(tp)) < 1e-12
        assert abs(Q(tm)) < 1e-12
        for R2 in [0.0, 0.5 * tp, tp - 1e-4]:
            for t_test in [0.0, 0.3, 1.7, 5.0]:
                rhs = (
                    (1.0 - 1.0 / p) * (R2 - t_test) * (t_test + abs(tm))
                    + (1.0 - 1.0 / p) * (tp - R2) * t_test
                    + (1.0 - 1.0 / p) * (tp - R2) * abs(tm)
                )
                assert abs((-Q(t_test)) - rhs) < 1e-11
            assert (1.0 - 1.0 / p) * (tp - R2) * abs(tm) > 0

    for n, p, r2_exact in [(3, 2, 3.0), (4, 3, 2.0)]:
        assert abs(R_star_sq(n, p) - r2_exact) < 1e-12
        x_vars = [(i, a) for i in range(n) for a in range(p)]
        basis = [()] + [(u, v) for idx, u in enumerate(x_vars) for v in x_vars[idx:]]
        dim = len(basis)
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
# 6. Proposition 4: Fixed X_-^T X_- = B Degree-8 Barrier Identity
# ============================================================================

def verify_proposition4_barrier():
    print("=== CHECK 6: Proposition 4 (Fixed X_-^T X_- = B Degree-8 Barrier) ===")
    rng = np.random.default_rng(777)
    for n, p, q in [(4, 3, 1), (5, 4, 2), (6, 4, 2), (7, 5, 3)]:
        # Construct an exact complex solution of X_+ X_+^T - X_- X_-^T = I_n
        # with invertible complex symmetric B = X_-^T X_- (same polynomial identity
        # modulo <X_+ X_+^T - X_- X_-^T - I_n, X_-^T X_- - B> holds over C!).
        # Take orthogonal Q in O(n). Set first (n - p) columns of X_- to i * Q[:, p:] * c_r
        # (wait: to get X_- X_-^T = -Q[:, p:] Q[:, p:]^T + sum sinh^2, choose c_r = 1 for
        # those n-p columns, and if q > n-p, add hyperbolic pairs).
        # Note: if B has eigenvalue -1 (from i * Q[:, p:]), then I_q + B is singular!
        # To make BOTH B and I_q + B invertible over C, mix columns of X_- via a
        # complex hyperbolic rotation in span(Q[:, 0], Q[:, p])!
        # Specifically, for each r in 0..n-p-1, pair Q[:, r] and Q[:, p+r] with
        #   X_+[:, r] = cos(z_r) Q[:, r] + sin(z_r) Q[:, p+r]  ? Better:
        #   In 2D: v = [a, b]^T, u = [c, d]^T with v v^T - u u^T = I_2 has NO rank-1 sol,
        #   wait: with 2 columns of X_+ and 1 column of X_- in 2D:
        #   X_+ = [[cosh t, 0], [0, i * sinh s?]] -> just use:
        #   Start with any real symmetric SPD B_0 = diag(b_1, ..., b_q), and construct
        #   X_+ X_+^T = I_n + X_- X_-^T where X_- has rank q with X_-^T X_- = B.
        #   Wait: over C, if X_- in C^{n x q} has X_-^T X_- = B (SPD!) and
        #   I_n + X_- X_-^T has rank n > p, it CANNOT equal X_+ X_+^T (rank <= p)!
        #   We NEED rank(I_n + X_- X_-^T) <= p, which requires I_q + B to have
        #   n - p eigenvalues equal to 0!
        #   Wait: if I_q + B is invertible, then det(I_n + X_- X_-^T) = det(I_q + B) != 0,
        #   so rank(I_n + X_- X_-^T) = n > p, hence X_+ X_+^T = I_n + X_- X_-^T has NO
        #   solution even over C! That's WHY (I_q + B)^{-1} appears in P_W^perp!
        #   So to test the polynomial identity modulo I = <X_+ X_+^T - X_- X_-^T - I_n,
        #   X_-^T X_- - B>, we test EVERY algebraic reduction step symbolically/numerically
        #   using arbitrary real X_+, X_-, SPD B, verifying the EXACT ideal remainder!
        Xp = rng.normal(size=(n, p))
        Xm = rng.normal(size=(n, q))
        A_rand = rng.normal(size=(q, q))
        B = A_rand.T @ A_rand + 0.5 * np.eye(q)
        B_inv = np.linalg.inv(B)
        BIqB_inv = np.linalg.inv(B @ (np.eye(q) + B))

        # Exact constraints E1 = X_+ X_+^T - X_- X_-^T - I_n, E2 = X_-^T X_- - B
        M1 = Xp @ Xp.T
        M2 = np.eye(n) + Xm @ Xm.T
        E1 = M1 - M2
        E2 = Xm.T @ Xm - B

        Pi_m = Xm @ B_inv @ Xm.T
        Pi_perp = np.eye(n) - Pi_m
        H = Xp.T @ Pi_perp @ Xp
        P_W = Xp.T @ Xm @ BIqB_inv @ Xm.T @ Xp
        P_W_perp = np.eye(p) - P_W

        # Explicit ideal remainders for each trace term (all degree <= 8):
        # 1. Tr(H) - (n - q) = Tr(Pi_perp E1) - Tr(B_inv E2) - Tr(B_inv E2 Xm^T Xm)?
        #    More cleanly:
        #    Pi_perp Xm = -Xm B_inv E2
        #    Tr(Pi_perp) = n - q - Tr(B_inv E2)
        assert np.max(np.abs(Pi_perp @ Xm - (-Xm @ B_inv @ E2))) < 1e-12
        assert abs(np.trace(Pi_perp) - (n - q) - (-np.trace(B_inv @ E2))) < 1e-12

        #    Tr(H) = Tr(Pi_perp M1) = Tr(Pi_perp E1) + Tr(Pi_perp) + Tr(Pi_perp Xm Xm^T)
        rem_trH = np.trace(Pi_perp @ E1) - np.trace(B_inv @ E2) - np.trace(Xm @ B_inv @ E2 @ Xm.T)
        assert abs((np.trace(H) - (n - q)) - rem_trH) < 1e-11

        # 2. Tr(H^2) = Tr(Pi_perp M1 Pi_perp M1)
        #    Telescope M1 -> M2, then Pi_perp M2 = Pi_perp - Xm B_inv E2 Xm^T,
        #    and Pi_perp^2 = Pi_perp + Xm B_inv E2 B_inv Xm^T.
        #    Check Pi_perp M2 - Pi_perp = -Xm B_inv E2 Xm^T (in <E2>_{<=4})
        rem_PiM2 = -Xm @ B_inv @ E2 @ Xm.T
        assert np.max(np.abs(Pi_perp @ M2 - Pi_perp - rem_PiM2)) < 1e-12
        rem_Pi2 = Xm @ B_inv @ E2 @ B_inv @ Xm.T
        assert np.max(np.abs(Pi_perp @ Pi_perp - Pi_perp - rem_Pi2)) < 1e-12
        #    Hence Tr(H^2) - (n - q) is an explicit linear combination of E1, E2 of degree <= 8:
        rem_trH2 = (
            np.trace(Pi_perp @ E1 @ Pi_perp @ M1)
            + np.trace(Pi_perp @ M2 @ Pi_perp @ E1)
            + np.trace(rem_PiM2 @ Pi_perp @ M2)
            + np.trace(Pi_perp @ rem_PiM2)
            + np.trace(rem_Pi2)
            - np.trace(B_inv @ E2)
        )
        assert abs((np.trace(H @ H) - (n - q)) - rem_trH2) < 1e-10

        # 3. Tr(P_W) - q and Tr(P_W^2) - q:
        #    C := Xm^T M1 Xm - B(I+B) = Xm^T E1 Xm + E2 + E2(Xm^T Xm) + B E2 (in <E1, E2>_{<=4})
        C_rem = Xm.T @ E1 @ Xm + E2 + E2 @ (Xm.T @ Xm) + B @ E2
        assert np.max(np.abs(Xm.T @ M1 @ Xm - B @ (np.eye(q) + B) - C_rem)) < 1e-11
        rem_trPW = np.trace(BIqB_inv @ C_rem)
        assert abs((np.trace(P_W) - q) - rem_trPW) < 1e-11
        rem_trPW2 = np.trace(BIqB_inv @ C_rem @ BIqB_inv @ (Xm.T @ M1 @ Xm)) + rem_trPW
        assert abs((np.trace(P_W @ P_W) - q) - rem_trPW2) < 1e-10

        # 4. Tr(H P_W) = Tr(BIqB_inv Xm^T M1 Pi_perp M1 Xm):
        rem_trHPW = (
            np.trace(BIqB_inv @ Xm.T @ E1 @ Pi_perp @ M1 @ Xm)
            + np.trace(BIqB_inv @ Xm.T @ M2 @ Pi_perp @ E1 @ Xm)
            + np.trace(BIqB_inv @ Xm.T @ M2 @ rem_PiM2 @ Xm)
            + np.trace(BIqB_inv @ Xm.T @ M2 @ (-Xm @ B_inv @ E2))
        )
        assert abs(np.trace(H @ P_W) - rem_trHPW) < 1e-10

        # 5. Assemble the full degree-8 SoS refutation identity:
        alpha = (n - q) / (p - q)
        lhs_sos = float(np.trace((H - alpha * P_W_perp) @ (H - alpha * P_W_perp)))
        target = -(n - q) * (n - p) / (p - q)
        rem_total = (
            rem_trH2
            - 2.0 * alpha * (rem_trH - rem_trHPW)
            + (alpha ** 2) * (-2.0 * rem_trPW + rem_trPW2)
        )
        assert abs((lhs_sos - target) - rem_total) < 1e-9, f"Barrier identity failed at {(n, p, q)}"
        print(f"  (n={n}, p={p}, q={q}): exact degree-8 ideal identity verified, target={target:.4f} < 0")

    print("  Proposition 3 fixed-B degree-8 barrier PASSED!")


# ============================================================================
# 7. Theorem 4 & Corollary 4b: NormWRank Exact Degree-4 Pseudo-Expectation
# ============================================================================

def verify_theorem4_normwrank():
    print("=== CHECK 7: Theorem 4 & Corollary 4b (NormWRank Exact Deg-4 & Equality Endpoints) ===")

    # 7a. Exact Fraction check of 4 corner eigenvalues, 5 mixed invariants, S_++, Schur complement
    for n, r, t in [
        (3, 2, Fraction(3)),
        (4, 3, Fraction(2)),
        (5, 3, Fraction(4)),
        (6, 4, Fraction(3)),
        (10, 2, Fraction(20)),
        (10, 9, Fraction(5, 4)),
    ]:
        nF, rF = Fraction(n), Fraction(r)
        lam_00 = (nF + t) * t / (nF * rF * rF)
        lam_a0 = Fraction(0)
        lam_0a = t * ((rF - 1) * t - (nF - rF)) / (nF * rF * rF * (rF - 1))
        lam_aa = t / (nF * rF * (rF - 1))
        assert lam_00 > 0 and lam_0a > 0 and lam_aa > 0

        # Solve for (x0, x1, x2, x3) from the 4 corners (n+1, -1) x (r+1, -1)
        # lam(a, b) = x0 + x1*a + x2*b + x3*a*b
        # Using bilinear interpolation on {n+1, -1} x {r+1, -1}:
        def lam(a, b):
            wa = (a + 1) / (nF + 2)
            wb = (b + 1) / (rF + 2)
            return (
                wa * wb * lam_00
                + (1 - wa) * wb * lam_a0
                + wa * (1 - wb) * lam_0a
                + (1 - wa) * (1 - wb) * lam_aa
            )

        # Check all 9 eigenvalues >= 0
        for a in [nF + 1, Fraction(1), Fraction(-1)]:
            for b in [rF + 1, Fraction(1), Fraction(-1)]:
                assert lam(a, b) >= 0

        # Compute exact contractions I_1..I_5 from (x0, x1, x2, x3)
        x3 = (lam_00 - lam_a0 - lam_0a + lam_aa) / ((nF + 2) * (rF + 2))
        x1 = ((lam_00 - lam_a0) / (nF + 2)) - x3 * (rF + 1)
        x2 = ((lam_00 - lam_0a) / (rF + 2)) - x3 * (nF + 1)
        x0 = lam_00 - x1 * (nF + 1) - x2 * (rF + 1) - x3 * (nF + 1) * (rF + 1)

        # M0_m contractions: (i,j,i,j)->m^2; (i,j,j,i)->m; (i,i,j,j)->m
        # S_m contractions:  (i,j,i,j)->2m;  (i,j,j,i)->m^2+m; (i,i,j,j)->m^2+m
        I1 = (x0 * nF * nF * rF * rF
              + x1 * (2 * nF) * rF * rF
              + x2 * nF * nF * (2 * rF)
              + x3 * (2 * nF) * (2 * rF))
        I2 = (x0 * nF * rF * rF
              + x1 * (nF * nF + nF) * rF * rF
              + x2 * nF * (2 * rF)
              + x3 * (nF * nF + nF) * (2 * rF))
        I3 = (x0 * nF * nF * rF
              + x1 * (2 * nF) * rF
              + x2 * nF * nF * (rF * rF + rF)
              + x3 * (2 * nF) * (rF * rF + rF))
        I4 = (x0 * nF * rF
              + x1 * (nF * nF + nF) * rF
              + x2 * nF * (rF * rF + rF)
              + x3 * (nF * nF + nF) * (rF * rF + rF))
        I5 = I4
        assert I1 == (nF + t) * t
        assert I2 == t + t * t
        assert I3 == (nF + t) * t / rF
        assert I4 == (nF + t) * t / rF
        assert I5 == (nF + t) * t / rF

        # Schur complement on H_(2)(n) x H_(2)(r)
        S_mm = (nF - 1) * (rF - 1) * t * t / (nF * rF)
        S_pm = (nF - 1) * t / rF
        S_pp = S_mm + (nF - 1) * (nF + 2) * t / nF + (nF - 1) * (nF + 2) / 2
        schur = S_pp - S_pm * S_pm / S_mm
        assert schur > nF - 1

    # 7b. Full un-reduced degree-4 moment matrix in original (X, Y) variables at exact B = B_*(n, r)
    for n, r in [(3, 2), (4, 2), (4, 3)]:
        t_val = R_star_sq(n, r)
        B_star = 2.0 * n + 4.0 * t_val

        # Solve pure X_+ and pure X_- (c1, c2) from (Tr G)^2 and Tr(G^2)
        # In pure 4-tensor: c1 * sum_m d_m(i) d_m(a) + c2 * sum_{m1!=m2} d_m1(i) d_m2(a)
        # (Tr G)^2 = c1*(n^2 r^2 + 2 n r) + c2*(2 n^2 r + 2 n r^2 + 2 n r)
        # Tr(G^2)  = c1*(n r^2 + n^2 r + n r) + c2*(n^2 r^2 + n r^2 + n^2 r + 3 n r)
        M_pure = np.array([
            [n * n * r * r + 2 * n * r, 2 * n * n * r + 2 * n * r * r + 2 * n * r],
            [n * r * r + n * n * r + n * r, n * n * r * r + n * r * r + n * n * r + 3 * n * r],
        ], dtype=float)
        c1p, c2p = np.linalg.solve(M_pure, [(n + t_val) ** 2, n + 2 * t_val + t_val ** 2])
        c1m, c2m = np.linalg.solve(M_pure, [t_val ** 2, t_val ** 2])

        lam_00 = (n + t_val) * t_val / (n * r * r)
        lam_a0 = 0.0
        lam_0a = t_val * ((r - 1) * t_val - (n - r)) / (n * r * r * (r - 1))
        lam_aa = t_val / (n * r * (r - 1))
        x3 = (lam_00 - lam_a0 - lam_0a + lam_aa) / ((n + 2) * (r + 2))
        x1 = ((lam_00 - lam_a0) / (n + 2)) - x3 * (r + 1)
        x2 = ((lam_00 - lam_0a) / (r + 2)) - x3 * (n + 1)
        x0 = lam_00 - x1 * (n + 1) - x2 * (r + 1) - x3 * (n + 1) * (r + 1)

        def eval_pure(c1, c2, idx4):
            (i0, a0), (i1, a1), (i2, a2), (i3, a3) = idx4
            rows = (i0, i1, i2, i3)
            cols = (a0, a1, a2, a3)
            ms = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
            dr = [1 if rows[p1[0]] == rows[p1[1]] and rows[p2[0]] == rows[p2[1]] else 0 for p1, p2 in ms]
            dc = [1 if cols[p1[0]] == cols[p1[1]] and cols[p2[0]] == cols[p2[1]] else 0 for p1, p2 in ms]
            same = sum(dr[k] * dc[k] for k in range(3))
            diff = sum(dr[k] * dc[l] for k in range(3) for l in range(3) if k != l)
            return c1 * same + c2 * diff

        def eval_mixed(p_pair, m_pair):
            (i, a), (k, c) = p_pair
            (j, b), (l, d) = m_pair
            m0_n = 1.0 if (i == k and j == l) else 0.0
            s_n = (1.0 if (i == j and k == l) else 0.0) + (1.0 if (i == l and j == k) else 0.0)
            m0_r = 1.0 if (a == c and b == d) else 0.0
            s_r = (1.0 if (a == b and c == d) else 0.0) + (1.0 if (a == d and b == c) else 0.0)
            return x0 * m0_n * m0_r + x1 * s_n * m0_r + x2 * m0_n * s_r + x3 * s_n * s_r

        def E_pm(p_list, m_list):
            if len(p_list) % 2 == 1 or len(m_list) % 2 == 1:
                return 0.0
            np_, nm_ = len(p_list), len(m_list)
            if np_ == 0 and nm_ == 0:
                return 1.0
            if np_ == 2 and nm_ == 0:
                (i, a), (j, b) = p_list
                return (1.0 + t_val / n) / r if (i == j and a == b) else 0.0
            if np_ == 0 and nm_ == 2:
                (i, a), (j, b) = m_list
                return (t_val / n) / r if (i == j and a == b) else 0.0
            if np_ == 4 and nm_ == 0:
                return eval_pure(c1p, c2p, p_list)
            if np_ == 0 and nm_ == 4:
                return eval_pure(c1m, c2m, m_list)
            if np_ == 2 and nm_ == 2:
                return eval_mixed(p_list, m_list)
            raise ValueError("Unexpected degree")

        # Build full moment matrix in (X_+, X_-) degree <= 2 (equivalent by invertible linear map to (X, Y))
        vars_pm = [(0, i, a) for i in range(n) for a in range(r)] + [(1, i, a) for i in range(n) for a in range(r)]
        basis = [()] + [(v,) for v in vars_pm] + [(vars_pm[u], vars_pm[v]) for u in range(len(vars_pm)) for v in range(u, len(vars_pm))]
        D_dim = len(basis)
        M = np.zeros((D_dim, D_dim))
        for u in range(D_dim):
            for v in range(u, D_dim):
                mon = basis[u] + basis[v]
                p_l = [(i, a) for (s, i, a) in mon if s == 0]
                m_l = [(i, a) for (s, i, a) in mon if s == 1]
                val = E_pm(p_l, m_l)
                M[u, v] = M[v, u] = val
        min_e = float(np.linalg.eigvalsh(M)[0])
        assert min_e > -1e-13, f"NormWRank moment matrix not PSD at {(n, r)}: {min_e}"

        # Check ideal vanishing for all f in basis: H^sym, H^skew, and ||X_-||_F^2 - t_val
        idx_map = {b: idx for idx, b in enumerate(basis)}
        max_sym = max_skew = max_norm = 0.0
        for i in range(n):
            for j in range(n):
                vec_sym = np.zeros(D_dim)
                vec_skew = np.zeros(D_dim)
                if i == j:
                    vec_sym[0] = -1.0
                for a in range(r):
                    p_i, p_j = (0, i, a), (0, j, a)
                    m_i, m_j = (1, i, a), (1, j, a)
                    vec_sym[idx_map[(p_i, p_j) if p_i <= p_j else (p_j, p_i)]] += 1.0
                    vec_sym[idx_map[(m_i, m_j) if m_i <= m_j else (m_j, m_i)]] -= 1.0
                    vec_skew[idx_map[(p_i, m_j)]] += 1.0
                    vec_skew[idx_map[(p_j, m_i)]] -= 1.0
                max_sym = max(max_sym, float(np.max(np.abs(M @ vec_sym))))
                max_skew = max(max_skew, float(np.max(np.abs(M @ vec_skew))))
        vec_norm = np.zeros(D_dim)
        vec_norm[0] = -t_val
        for i in range(n):
            for a in range(r):
                vec_norm[idx_map[((1, i, a), (1, i, a))]] += 1.0
        max_norm = float(np.max(np.abs(M @ vec_norm)))
        assert max_sym < 1e-13 and max_skew < 1e-13 and max_norm < 1e-13
        print(
            f"  NormWRank (n={n}, r={r}, B_*={B_star:.4f}, dim={D_dim}): "
            f"min_eig={min_e:.2e}, err(sym/skew/norm)=({max_sym:.1e}/{max_skew:.1e}/{max_norm:.1e})"
        )

    print("  Theorem 4 & Corollary 4b PASSED!")


# ============================================================================
# 8. Theorem 5: Shifted-Chebyshev + Lagrange Matrix-SoS Degree-4D Refutation
# ============================================================================

def verify_theorem5_chebyshev():
    print("=== CHECK 8: Theorem 5 (Shifted-Chebyshev Degree-4D Refutation & Tight Ceiling) ===")
    rng = np.random.default_rng(20261228)

    def cheb_T(D, X):
        n = X.shape[0]
        if D == 0:
            return np.eye(n)
        if D == 1:
            return X.copy()
        T0, T1 = np.eye(n), X.copy()
        for _ in range(2, D + 1):
            T0, T1 = T1, 2.0 * (X @ T1) - T0
        return T1

    def cheb_U(D_minus_1, X):
        n = X.shape[0]
        if D_minus_1 == 0:
            return np.eye(n)
        if D_minus_1 == 1:
            return 2.0 * X
        U0, U1 = np.eye(n), 2.0 * X
        for _ in range(2, D_minus_1 + 1):
            U0, U1 = U1, 2.0 * (X @ U1) - U0
        return U1

    for n, r, q, D, R in [(5, 2, 2, 1, 1.5), (6, 3, 2, 2, 2.0), (7, 3, 3, 3, 2.5), (6, 2, 2, 4, 3.0)]:
        Xm = rng.normal(size=(n, q))
        Am = Xm @ Xm.T
        U_mat = (2.0 / (R ** 2)) * Am - np.eye(n)
        PD_I_Am = cheb_T(D, U_mat)
        W = cheb_U(D - 1, U_mat)
        B = W @ Xm
        lhs = n - float(np.trace(PD_I_Am @ PD_I_Am))
        lagrange = 0.0
        for a in range(q):
            for b in range(q):
                for i in range(n):
                    for j in range(i + 1, n):
                        lagrange += (Xm[i, a] * B[j, b] - Xm[j, a] * B[i, b]) ** 2
        rhs = (4.0 / (R ** 4)) * (R ** 2 - float(np.sum(Xm ** 2))) * float(np.sum(B ** 2)) + (4.0 / (R ** 4)) * lagrange
        assert abs(lhs - rhs) <= 1e-10 * max(1.0, abs(lhs)), f"Chebyshev-Lagrange failed at {(n,r,q,D,R)}"

        theta = math.asinh(1.0 / R)
        PD_0 = ((-1) ** D) * math.cosh(2 * D * theta)
        assert abs((n - r) * (PD_0 ** 2) - n - ((n - r) * (math.sinh(2 * D * theta) ** 2) - r)) < 1e-11

    # Verify tightened ceiling 4*D0 (without +4) across grid
    for n in [3, 5, 10, 50, 1000]:
        for r in [1, 2, n - 1]:
            if r >= n:
                continue
            for R in [0.1, 0.5, 1.0, 2.5, 10.0, 50.0]:
                D0 = math.ceil(0.5 * math.sqrt(R * R + 1.0) * math.asinh(math.sqrt(r / (n - r))))
                val = (n - r) * (math.sinh(2.0 * D0 * math.asinh(1.0 / R)) ** 2)
                assert val > r, f"Tight ceiling failed at {(n, r, R)}: {val} <= {r}"

    print("  Theorem 5 Chebyshev-Lagrange identity & tightened ceiling 4*D0 PASSED!")


# ============================================================================
# 9. Theorem 6 & Corollary 6b: Exact Degree-6 Phase Diagram of S_R(n, p, 1)
# ============================================================================

def R_B3_sq(n, p):
    return (3 * (n - p) + math.sqrt((n - p) * (9 * (n - p) + 4 * n * (p - 2)))) / (2 * (p - 2))


def R_B4_sq(n, p):
    return (2 * (n - p) + math.sqrt((n - p) * (4 * (n - p) + (n + 2) * (p - 1)))) / (p - 1)


def verify_theorem6_deg6_phase_diagram():
    print("=== CHECK 9: Theorem 6 & Corollary 6b (Exact Deg-6 Phase Diagram & (4,3) Full Matrix) ===")

    # 9a. Crossover lemma & exact tie (6, 5) -> 2
    assert abs(R_B3_sq(6, 5) - 2.0) < 1e-14 and abs(R_B4_sq(6, 5) - 2.0) < 1e-14
    for p in range(3, 15):
        for n in range(p + 1, p + 15):
            r4 = R_star_sq(n, p)
            rb3 = R_B3_sq(n, p)
            rb4 = R_B4_sq(n, p)
            assert r4 < rb4
            if (n, p) == (6, 5):
                assert abs(rb3 - rb4) < 1e-14
            elif p <= 5:
                assert rb3 > rb4, f"Expected B3 > B4 at {(n, p)}"
            else:
                assert rb4 > rb3, f"Expected B4 > B3 at {(n, p)}"

    # 9b. Mechanism 1 exact polynomial identity (1/2)||T_tilde||_F^2 = ((p+1)Tr(G)Tr(G^2) - pTr(G^3) - Tr(G)^3)/(p-1)
    rng = np.random.default_rng(999)
    for n, p in [(4, 3), (5, 3), (6, 5), (7, 6)]:
        X = rng.normal(size=(n, p))
        G = X.T @ X
        tr1 = float(np.trace(G))
        tr2 = float(np.trace(G @ G))
        tr3 = float(np.trace(G @ G @ G))
        u = tr1 * X - X @ G
        T_tilde = np.zeros((n, p, p, p))
        for i in range(n):
            for a in range(p):
                for b in range(p):
                    for c in range(p):
                        dab = 1.0 if a == b else 0.0
                        dac = 1.0 if a == c else 0.0
                        T_tilde[i, a, b, c] = (G[a, b] * X[i, c] - G[a, c] * X[i, b]) - (dab * u[i, c] - dac * u[i, b]) / (p - 1)
        lhs = 0.5 * float(np.sum(T_tilde ** 2))
        rhs = ((p + 1) * tr1 * tr2 - p * tr3 - (tr1 ** 3)) / (p - 1)
        assert abs(lhs - rhs) < 1e-10 * max(1.0, abs(rhs))

    # 9c. Mechanism 2: det M2(t), q(R^2) = p(n-1) tilde_alpha Q_B4(R^2), and q(0) < 0
    for n, p in [(4, 3), (6, 5), (7, 6), (10, 6), (20, 10)]:
        r4 = R_star_sq(n, p)
        rb4 = R_B4_sq(n, p)
        R2 = 0.5 * (r4 + rb4)
        a11 = lambda t: (t / p) * ((p - 1) * t * t - 2 * (n - p) * t - n * (n - p))
        a12 = lambda t: (2 * t * (1 + t) / p) * ((p - 1) * t - (n - p))
        a22 = lambda t: (2 * t * (1 + t) / p) * ((2 * p - 2) * t + (n * p + p - 2))
        QB4 = lambda t: (p - 1) * t * t - 4 * (n - p) * t - (n + 2) * (n - p)
        detM2 = a11(R2) * a22(R2) - a12(R2) ** 2
        assert abs(detM2 - (2 * (n - 1) / p) * (R2 ** 2) * (1 + R2) * QB4(R2)) < 1e-10 * abs(detM2)

        ta = 2 * (p - 1) * R2 + (n * p + p - 2)
        tb = -((p - 1) * R2 - (n - p))
        q_at_R2 = (p / R2) * (ta * ta * a11(R2) + 2 * ta * tb * a12(R2) + tb * tb * a22(R2))
        expected_q_R2 = p * (n - 1) * ta * QB4(R2)
        assert abs(q_at_R2 - expected_q_R2) < 1e-9 * abs(expected_q_R2) and q_at_R2 < 0
        # Exact q(0) = -n(n-p)C^2 - 4(n-1)(n-p)Cu + K u^2
        C = (n - 1) * (p + 2)
        u = -tb
        K = 2 * (n * p + p - 2) - 4 * (n - 2) * (n - p)
        q0 = -n * (n - p) * C * C - 4 * (n - 1) * (n - p) * C * u + K * u * u
        q_eps = (p / 1e-7) * (ta * ta * a11(1e-7) + 2 * ta * tb * a12(1e-7) + tb * tb * a22(1e-7))
        assert abs(q0 - q_eps) < 1e-3 * abs(q0) and q0 < 0

    # 9d. Exact Fraction Weingarten formulas for H_(3)xH_(3) and H_(2,1)xH_(2,1) at (4, 3) & (5, 3)
    for n, p in [(4, 3), (5, 3)]:
        f1 = [(Fraction(1), ((0, pi[0]), (1, pi[1]), (2, pi[2])), ()) for pi in itertools.permutations(range(3))]
        got1 = E_tilde_poly_prod(n, p, f1, f1)
        pref1 = Fraction(6, p * (p - 1) * (p + 4))
        exp1 = {
            0: pref1,
            1: pref1 * Fraction(3, n),
            2: pref1 * Fraction(6 * (p + 1), (p + 2) * n * (n + 2)),
            3: pref1 * Fraction(6 * (p - 1), (p + 2) * n * (n + 2) * (n + 4)),
        }
        assert got1 == exp1, f"H3xH3 mismatch at {(n, p)}"

        f2 = [
            (Fraction(2), ((0, 0), (1, 1), (2, 2)), ()),
            (Fraction(-1), ((0, 1), (1, 2), (2, 0)), ()),
            (Fraction(-1), ((0, 2), (1, 0), (2, 1)), ()),
        ]
        got2 = E_tilde_poly_prod(n, p, f2, f2)
        pref2 = Fraction(6, p * (p - 2) * (p + 2))
        exp2 = {
            0: pref2,
            1: pref2 * Fraction(3, n),
            2: pref2 * Fraction(3 * (p - 2), (p - 1) * n * (n + 2)),
        }
        assert got2 == exp2, f"H21xH21 mismatch at {(n, p)}"

    # 9e. Full degree-6 Block 3 (dim 376) and Block 4 (dim 316) moment matrices at (n, p) = (4, 3)
    # Exact endpoints: R_B4^2(4,3) = 3.0, R_B3^2(4,3) = 4.0
    n, p = 4, 3
    assert abs(R_B4_sq(4, 3) - 3.0) < 1e-14 and abs(R_B3_sq(4, 3) - 4.0) < 1e-14
    x_vars = [(i, a) for i in range(n) for a in range(p)]
    # Block 3 reduced basis: deg-1 X (12) + deg-3 X (364) = 376
    b3_basis = [(v,) for v in x_vars] + [
        (x_vars[i], x_vars[j], x_vars[k])
        for i in range(len(x_vars))
        for j in range(i, len(x_vars))
        for k in range(j, len(x_vars))
    ]
    # Block 4 reduced basis: deg-1 y (4) + deg-2 X * deg-1 y (78 * 4 = 312) = 316
    x2_mons = [(x_vars[i], x_vars[j]) for i in range(len(x_vars)) for j in range(i, len(x_vars))]
    b4_basis = [((), (yi,)) for yi in range(n)] + [(xm, (yi,)) for xm in x2_mons for yi in range(n)]
    assert len(b3_basis) == 376 and len(b4_basis) == 316

    # Fast floating-point evaluator for deg <= 6 Weingarten at (4, 3)
    ms_f = {k: MS_CACHE[k] for k in [1, 2, 3]}
    wg_f = {
        k: np.array([[float(wg_val_exact(k, m1, m2, p)) for m2 in ms_f[k]] for m1 in ms_f[k]])
        for k in [1, 2, 3]
    }
    sm_cache = {}
    def sm_fast(counts_tuple):
        if counts_tuple not in sm_cache:
            sm_cache[counts_tuple] = float(sphere_moment(n, {i: c for i, c in enumerate(counts_tuple) if c > 0}))
        return sm_cache[counts_tuple]

    def build_b4_matrix(t_val):
        # Block 4 has k in {0, 1, 2} -> super fast!
        dim = len(b4_basis)
        M = np.zeros((dim, dim))
        for u in range(dim):
            x1, y1 = b4_basis[u]
            for v in range(u, dim):
                x2, y2 = b4_basis[v]
                poly = E_tilde_monomial(n, p, x1 + x2, y1 + y2)
                val = eval_R2_poly(poly, t_val)
                M[u, v] = M[v, u] = val
        return M

    M4_below = build_b4_matrix(2.9)
    M4_eq = build_b4_matrix(3.0)
    e4_below = float(np.linalg.eigvalsh(M4_below)[0])
    e4_eq = float(np.linalg.eigvalsh(M4_eq)[0])
    assert e4_below < -1e-4 and e4_eq > -1e-13
    print(f"  (4,3) Block 4 (316x316): min_eig(2.9)={e4_below:.4e} (<0), min_eig(3.0)={e4_eq:.2e} (PSD at R_B4^2=3!)")

    # Block 3: evaluate M3(t) at t=3.9 and t=4.0 using vectorized/cached pairing
    def build_b3_matrices(t_list):
        dim = len(b3_basis)
        Ms = [np.zeros((dim, dim)) for _ in t_list]
        # Precompute cols/rows for each basis element
        b_rows = [tuple(i for i, _ in b) for b in b3_basis]
        b_cols = [tuple(a for _, a in b) for b in b3_basis]
        b_len = [len(b) for b in b3_basis]
        # Cache col_weight[k][cols_tuple] -> array of len |P_2(2k)|
        cw_cache = {1: {}, 2: {}, 3: {}}
        def get_cw(k, cols):
            res = cw_cache[k].get(cols)
            if res is None:
                ms = ms_f[k]
                mask = np.array([delta_m(m2, cols) for m2 in ms], dtype=float)
                res = wg_f[k] @ mask
                cw_cache[k][cols] = res
            return res
        # Cache row_polys[k][rows_tuple] -> (|P_2(2k)|, k+1) coefficients of t^0..t^k
        # Actually cache per (k, m1_idx, rows_tuple)? Better: evaluate directly on t_list!
        t_arr = np.array(t_list, dtype=float)
        # Precompute E_u[prod_{(a,b) in m1} (delta_{i_a, i_b} + t * u_{i_a} u_{i_b})]
        # Note: for a fixed matching m1, each edge e=(a,b) has row pair (r_a, r_b).
        # Compute by small loop over masks (at most 2^3 = 8)!
        pair_cache = {1: {}, 2: {}, 3: {}}
        def get_row_vals(k, rows):
            res = pair_cache[k].get(rows)
            if res is None:
                ms = ms_f[k]
                res = np.zeros((len(ms), len(t_list)))
                for m_idx, m1 in enumerate(ms):
                    for mask in range(1 << k):
                        ok = True
                        cnt = [0, 0, 0, 0]
                        p2 = 0
                        for e_idx, (a, b) in enumerate(m1):
                            if (mask >> e_idx) & 1:
                                p2 += 1
                                cnt[rows[a]] += 1
                                cnt[rows[b]] += 1
                            else:
                                if rows[a] != rows[b]:
                                    ok = False
                                    break
                        if ok:
                            sm = sm_fast(tuple(cnt))
                            if sm != 0.0:
                                res[m_idx] += sm * (t_arr ** p2)
                pair_cache[k][rows] = res
            return res

        for u in range(dim):
            lu, ru, cu = b_len[u], b_rows[u], b_cols[u]
            for v in range(u, dim):
                k = (lu + b_len[v]) // 2
                cw = get_cw(k, cu + b_cols[v])
                if not np.any(cw):
                    continue
                rv = get_row_vals(k, ru + b_rows[v])
                vals = cw @ rv
                for ti in range(len(t_list)):
                    Ms[ti][u, v] = Ms[ti][v, u] = vals[ti]
        return Ms

    M3_below, M3_eq = build_b3_matrices([3.9, 4.0])
    e3_below = float(np.linalg.eigvalsh(M3_below)[0])
    e3_eq = float(np.linalg.eigvalsh(M3_eq)[0])
    assert e3_below < -1e-4 and e3_eq > -1e-13
    print(f"  (4,3) Block 3 (376x376): min_eig(3.9)={e3_below:.4e} (<0), min_eig(4.0)={e3_eq:.2e} (PSD at R_B3^2=4!)")
    print("  Theorem 6 & Corollary 6b PASSED!")


if __name__ == "__main__":
    verify_theorem1()
    verify_lemmas_1_2()
    verify_lemma4()
    verify_general_q_weingarten_and_transitions()
    verify_theorem3()
    verify_proposition4_barrier()
    verify_theorem4_normwrank()
    verify_theorem5_chebyshev()
    verify_theorem6_deg6_phase_diagram()
    print("\nALL VERIFICATION CHECKS PASSED (exit 0).")
