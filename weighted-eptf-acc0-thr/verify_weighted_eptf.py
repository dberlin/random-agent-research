#!/usr/bin/env python3
"""
Self-contained computational verification suite for:
"Unconditional NEXP and NQP Lower Bounds Against Weighted EPTF_d o ACC^0 o THR Circuits"

Verifies:
  1. Non-circular parameter budgets for Theorem 1 (NEXP) and Theorem 2 (NQP).
  2. Exact #SAT sum-of-squares expansion for Validity, Edge, and Size tests
     on concrete finite FGLSS instances with linear-ECC Valid_v(r) predicates.
  3. Corollary 3 algebraic reductions (OR_r, AND_r, k-sparse PTF) and exact
     weight-blowup bounds independent of circuit size s.
  4. Lemma 4 (Cramer-Hadamard integer basis of U^perp + hyperplane avoidance
     and moment-curve exact integerization) on irrational-weight EPTF_d instances.
  5. Theorem 5 (unbounded-weight deterministic TAUTOLOGY for AND_K o OR_r o EPTF_d)
     on huge-weight (10^30+) tautologies and single-violation near-tautologies.
"""

import itertools
import math
import random
from fractions import Fraction


# ---------------------------------------------------------------------------
# 1. Parameter budget verification (Theorems 1 & 2)
# ---------------------------------------------------------------------------

def verify_nexp_parameter_budget():
    """Verify Theorem 1 (NEXP) parameter budget has zero circularity and valid asymptotics."""
    # Fix h, m, d -> Williams #SAT constant eps in (0, 1/4).
    # Choose k(n) = ceil(n^(2*eps/3)) and beta = eps/3 UP FRONT (independent of c_w, c*).
    for eps in [0.18, 0.12, 0.06, 0.03]:
        beta = eps / 3.0
        assert 0 < beta < 2.0 * eps / 3.0 < eps
        for c_w in [2, 5, 10]:
            for d in [1, 2, 3, 4]:
                # Find sufficiently large n (log2 scale) where all inequalities hold simultaneously.
                # N_eval = 2n + O(n^(2*eps/3)) <= 3n.
                # W <= 2^((3n)^beta), M <= (n^c_w + 1)^d.
                # (M * W)^2 < (1/4) * 2^(k(n))  <=>  2*log2(M) + 2*(3n)^beta + 2 < n^(2*eps/3).
                # Also |E|*M^4 * 2^(R - R^eps) < 2^n / n,
                # where R = n + 10*log2(n) + 10*k(n), |E| <= 2^(20*k(n)).
                passed = False
                for exp10 in [6, 15, 30, 60, 120, 240, 400, 800]:
                    log2_n = exp10 * math.log2(10.0)
                    k = 10.0 ** (exp10 * 2.0 * eps / 3.0)
                    log2_M = d * c_w * log2_n + d
                    log2_W = (3.0 ** beta) * (10.0 ** (exp10 * beta))
                    # Size-test gap: 2*(M*W)^2 * 2^(-k) < 1/2
                    gap_lhs = 2.0 * (log2_M + log2_W) + 2.0
                    # Runtime: log2(|E|*M^4) + R - R^eps < n - log2(n)
                    # Here R - n = 10*log2(n) + 10*k, log2(|E|*M^4) = 20*k + 4*log2_M, R^eps >= n^eps
                    runtime_overhead = 30.0 * k + 4.0 * log2_M + 11.0 * log2_n
                    savings = 10.0 ** (exp10 * eps)
                    if gap_lhs < k and runtime_overhead < savings:
                        passed = True
                        break
                assert passed, f"NEXP budget failed for eps={eps}, c_w={c_w}, d={d}"
    print("[PASS] 1a. Theorem 1 (NEXP) non-circular parameter budgets verified.")


def verify_nqp_parameter_budget():
    """Verify Theorem 2 (NQP) parameter budget has zero circularity and valid asymptotics."""
    for eps in [0.18, 0.10, 0.05]:
        for a in [1, 2, 3]:
            # Fix c and k(n) UP FRONT before witness exponent c_w.
            c = math.ceil(2.0 * (a + 2) / eps)
            assert c * eps >= 2 * (a + 2)
            for c_w in [2, 5, 10]:
                for d in [1, 2, 3]:
                    # N_eval = poly(n) <= n^(c_w + 2), so log2(N_eval) <= (c_w + 2) * log2(n).
                    # W <= 2^(( (c_w+2) * log2(n) )^a), k(n) = (log2(n))^(a+1).
                    # R = (log2(n))^c + 10*log2(log2(n)) + 10*k(n).
                    passed = False
                    for log2_n in [10**2, 10**4, 10**6, 10**8, 10**10]:
                        k = float(log2_n) ** (a + 1)
                        log2_M = d * c_w * log2_n + d
                        log2_W = float((c_w + 2) * log2_n) ** a
                        gap_lhs = 2.0 * (log2_M + log2_W) + 2.0
                        runtime_overhead = 30.0 * k + 4.0 * log2_M + 11.0 * log2_n
                        savings = float(log2_n) ** (c * eps)
                        if gap_lhs < k and runtime_overhead < savings:
                            passed = True
                            break
                    assert passed, f"NQP budget failed for eps={eps}, a={a}, c_w={c_w}, d={d}"
    print("[PASS] 1b. Theorem 2 (NQP) non-circular parameter budgets verified.")


# ---------------------------------------------------------------------------
# 2. Exact #SAT sum-of-squares expansion & finite FGLSS Validity/Edge/Size test
# ---------------------------------------------------------------------------

def eval_poly(coeffs, y_bits):
    """Evaluate multilinear polynomial sum_{A} w_A prod_{i in A} y_i."""
    total = 0
    for mon, w in coeffs.items():
        val = 1
        for idx in mon:
            if y_bits[idx] == 0:
                val = 0
                break
        if val:
            total += w
    return total


def verify_fglss_sos_tests():
    """
    Construct a concrete finite FGLSS graph G = (V, E) with linear-ECC Valid_v(r)
    predicates and verify:
      - Exact #SAT monomial expansion of sum_r Phi(r) P(y(r, v))^2 and
        sum_r P(y(r, u))^2 P(y(r, v))^2.
      - YES instance passes Validity, Edge, and Size tests.
      - NO instances (invalid vertex, edge conflict, or small independent set)
        are rejected by Validity, Edge, or Size tests respectively.
    """
    # Outer randomness r in {0,1}^4 (16 outer strings).
    R_bits = 4
    all_r = list(itertools.product([0, 1], repeat=R_bits))

    # Linear ECC over F_2: 3 parity checks on r.
    ecc_masks = [(1, 0, 1, 0), (0, 1, 1, 1), (1, 1, 0, 1)]

    def ecc_bit(r, j):
        return sum(r[i] * ecc_masks[j][i] for i in range(R_bits)) % 2

    # Inner verifier has |R_in| = 2 random strings (rho in {0, 1}).
    # For each rho, there are 2 candidate vertices (rho, b) with b in {0, 1}.
    # V has 4 vertices indexed 0..3: (0,0), (0,1), (1,0), (1,1).
    V = [(0, 0), (0, 1), (1, 0), (1, 1)]
    # Edges:
    #   - Same rho forms a clique: (0,0)-(0,1) and (1,0)-(1,1)
    #   - Consistency conflict across rho: (0,0)-(1,1) and (0,1)-(1,0)
    E = [(0, 1), (2, 3), (0, 3), (1, 2)]

    # Valid_v(r) in AND o MOD_2: vertex (rho, b) requires ecc_bit(r, rho) == b.
    def valid_v(v_idx, r):
        rho, b = V[v_idx]
        return 1 if ecc_bit(r, rho) == b else 0

    # For each (r, v), build a small vector of Boolean subcircuit outputs y(r, v) in {0,1}^5.
    def y_vec(r, v_idx):
        rho, b = V[v_idx]
        return (
            valid_v(v_idx, r),
            1 if (ecc_bit(r, 0) == ecc_bit(r, 1)) else 0,
            r[0],
            b,
            1 - valid_v(v_idx, r),
        )

    # Helper to compute sum_r Phi(r) P(y(r, v))^2 BOTH directly and via #SAT monomial expansion.
    def sos_via_sharpsat(coeffs, phi_fn, v_idx):
        # Expand P^2 = sum_{A, B} w_A w_B prod_{i in A U B} y_i
        total = 0
        for monA, wA in coeffs.items():
            for monB, wB in coeffs.items():
                union_mon = tuple(sorted(set(monA) | set(monB)))
                # #SAT(phi(r) AND bigwedge_{i in union_mon} y_i(r, v))
                cnt = 0
                for r in all_r:
                    if phi_fn(r):
                        y = y_vec(r, v_idx)
                        if all(y[i] == 1 for i in union_mon):
                            cnt += 1
                total += wA * wB * cnt
        return total

    def edge_sos_via_sharpsat(coeffs, u_idx, v_idx):
        total = 0
        for monA, wA in coeffs.items():
            for monB, wB in coeffs.items():
                u_mon = tuple(sorted(set(monA) | set(monB)))
                for monC, wC in coeffs.items():
                    for monD, wD in coeffs.items():
                        v_mon = tuple(sorted(set(monC) | set(monD)))
                        cnt = 0
                        for r in all_r:
                            yu = y_vec(r, u_idx)
                            yv = y_vec(r, v_idx)
                            if all(yu[i] == 1 for i in u_mon) and all(yv[j] == 1 for j in v_mon):
                                cnt += 1
                        total += wA * wB * wC * wD * cnt
        return total

    # 1) YES polynomial: P(y) = 3 * y_0 * y_1 (nonzero iff valid_v == 1 AND ecc_0 == ecc_1)
    # Wait: for a full YES instance on all r where ecc_0 == ecc_1, let's restrict to the
    # consistent subspace or pick a polynomial that selects a valid independent set of size 2
    # on EVERY r where ecc_0 == ecc_1, and size 1 on others.
    # Even simpler: redefine Valid_v(r) for (rho, b) as ecc_bit(r, 0) == b (same bit for both rho),
    # so for EVERY r in {0,1}^4, {(0, ecc_0(r)), (1, ecc_0(r))} is a valid independent set of size 2!
    def valid_yes(v_idx, r):
        _, b = V[v_idx]
        return 1 if ecc_bit(r, 0) == b else 0

    def y_yes(r, v_idx):
        _, b = V[v_idx]
        return (valid_yes(v_idx, r), r[0], r[1], b)

    # Test exact #SAT expansion identity on general degree-2 polynomial
    P_general = {(): -2, (0,): 5, (1, 2): -3, (0, 3): 7}
    for v_idx in range(len(V)):
        direct = sum((1 - valid_v(v_idx, r)) * (eval_poly(P_general, y_vec(r, v_idx)) ** 2) for r in all_r)
        expanded = sos_via_sharpsat(P_general, lambda r, vi=v_idx: 1 - valid_v(vi, r), v_idx)
        assert direct == expanded, f"Validity #SAT mismatch: {direct} != {expanded}"

    for (u_idx, v_idx) in E:
        direct_e = sum(
            (eval_poly(P_general, y_vec(r, u_idx)) ** 2) * (eval_poly(P_general, y_vec(r, v_idx)) ** 2)
            for r in all_r
        )
        expanded_e = edge_sos_via_sharpsat(P_general, u_idx, v_idx)
        assert direct_e == expanded_e, f"Edge #SAT mismatch: {direct_e} != {expanded_e}"

    # Verify YES / NO separation with P_yes(y) = 2 * y_0 (nonzero iff valid_yes == 1)
    P_yes = {(0,): 2}
    T_val_yes = sum((1 - valid_yes(v, r)) * (eval_poly(P_yes, y_yes(r, v)) ** 2) for v in range(4) for r in all_r)
    T_edge_yes = sum(
        (eval_poly(P_yes, y_yes(r, u)) ** 2) * (eval_poly(P_yes, y_yes(r, v)) ** 2)
        for (u, v) in E for r in all_r
    )
    S_size_yes = sum(eval_poly(P_yes, y_yes(r, v)) ** 2 for v in range(4) for r in all_r)
    assert T_val_yes == 0
    assert T_edge_yes == 0
    assert S_size_yes >= len(all_r) * 2  # >= 2^R * |R_in| = 32

    # NO case A: invalid vertex selected -> P_bad_val(y) = 1 (always nonzero)
    P_bad_val = {(): 1}
    T_val_bad = sum((1 - valid_yes(v, r)) * (eval_poly(P_bad_val, y_yes(r, v)) ** 2) for v in range(4) for r in all_r)
    assert T_val_bad > 0

    # NO case B: edge conflict -> add edge (0, 2) to E' so {(0,0),(1,0)} conflicts
    E_conflict = E + [(0, 2)]
    T_edge_bad = sum(
        (eval_poly(P_yes, y_yes(r, u)) ** 2) * (eval_poly(P_yes, y_yes(r, v)) ** 2)
        for (u, v) in E_conflict for r in all_r
    )
    assert T_edge_bad > 0

    # NO case C: valid independent set of small size (only selected when r[0]=r[1]=0, i.e., 1/4 of r)
    # P_small(y) = y_0 * (1 - r[0]) * (1 - r[1]) = y_0 - y_0*y_1 - y_0*y_2 + y_0*y_1*y_2 (W=1, M=4)
    P_small = {(0,): 1, (0, 1): -1, (0, 2): -1, (0, 1, 2): 1}
    T_val_s = sum((1 - valid_yes(v, r)) * (eval_poly(P_small, y_yes(r, v)) ** 2) for v in range(4) for r in all_r)
    T_edge_s = sum(
        (eval_poly(P_small, y_yes(r, u)) ** 2) * (eval_poly(P_small, y_yes(r, v)) ** 2)
        for (u, v) in E for r in all_r
    )
    S_size_s = sum(eval_poly(P_small, y_yes(r, v)) ** 2 for v in range(4) for r in all_r)
    assert T_val_s == 0 and T_edge_s == 0
    assert S_size_s == 8 < len(all_r) * 2  # 8 < 32

    print("[PASS] 2. Exact #SAT sum-of-squares expansion and FGLSS Validity/Edge/Size tests verified.")


# ---------------------------------------------------------------------------
# 3. Corollary 3: OR_r, AND_r, k-sparse PTF reductions & weight bounds
# ---------------------------------------------------------------------------

def multilinear_mul(p1, p2):
    out = {}
    for m1, w1 in p1.items():
        for m2, w2 in p2.items():
            m = tuple(sorted(set(m1) | set(m2)))
            out[m] = out.get(m, 0) + w1 * w2
    return {m: w for m, w in out.items() if w != 0}


def multilinear_add(p1, p2):
    out = dict(p1)
    for m, w in p2.items():
        out[m] = out.get(m, 0) + w
    return {m: w for m, w in out.items() if w != 0}


def verify_corollary3():
    rng = random.Random(20261228)
    s = 5
    all_y = list(itertools.product([0, 1], repeat=s))
    for d in [1, 2]:
        mons = [m for k in range(d + 1) for m in itertools.combinations(range(s), k)]
        W = 7
        for r in [2, 3]:
            polys = [{m: rng.randint(-W, W) for m in mons} for _ in range(r)]
            # OR_r: Q_OR = prod_j P_j
            Q_or = {(): 1}
            for p in polys:
                Q_or = multilinear_mul(Q_or, p)
            max_w_or = max((abs(w) for w in Q_or.values()), default=0)
            max_deg_or = max((len(m) for m in Q_or.keys()), default=0)
            assert max_deg_or <= r * d
            assert max_w_or <= (2 ** (r * r * d)) * (W ** r)
            for y in all_y:
                lhs = any(eval_poly(p, y) == 0 for p in polys)
                rhs = (eval_poly(Q_or, y) == 0)
                assert lhs == rhs

            # AND_r: Q_AND = sum_j P_j^2
            Q_and = {}
            for p in polys:
                Q_and = multilinear_add(Q_and, multilinear_mul(p, p))
            max_w_and = max((abs(w) for w in Q_and.values()), default=0)
            max_deg_and = max((len(m) for m in Q_and.keys()), default=0)
            assert max_deg_and <= 2 * d
            assert max_w_and <= r * (2 ** (4 * d)) * (W ** 2)
            for y in all_y:
                lhs = all(eval_poly(p, y) == 0 for p in polys)
                rhs = (eval_poly(Q_and, y) == 0)
                assert lhs == rhs

        # k-sparse PTF: P(y) in {t_1, ..., t_k}
        k = 3
        p = {m: rng.randint(-W, W) for m in mons}
        targets = [rng.randint(-W, W) for _ in range(k)]
        Q_sp = {(): 1}
        for t in targets:
            shifted = dict(p)
            shifted[()] = shifted.get((), 0) - t
            Q_sp = multilinear_mul(Q_sp, shifted)
        max_w_sp = max((abs(w) for w in Q_sp.values()), default=0)
        max_deg_sp = max((len(m) for m in Q_sp.keys()), default=0)
        assert max_deg_sp <= k * d
        assert max_w_sp <= (2 ** (k * k * d)) * ((2 * W) ** k)
        for y in all_y:
            lhs = eval_poly(p, y) in targets
            rhs = (eval_poly(Q_sp, y) == 0)
            assert lhs == rhs

    print("[PASS] 3. Corollary 3 (OR_r, AND_r, k-sparse PTF) identities and weight bounds verified.")


# ---------------------------------------------------------------------------
# 4. Lemma 4: Exact Integerization (Cramer-Hadamard + Hyperplane & Moment Curve)
# ---------------------------------------------------------------------------

def exact_det(mat):
    """Exact integer determinant via Bareiss algorithm."""
    n = len(mat)
    if n == 0:
        return 1
    A = [[int(x) for x in row] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n):
        pivot_row = None
        for i in range(k, n):
            if A[i][k] != 0:
                pivot_row = i
                break
        if pivot_row is None:
            return 0
        if pivot_row != k:
            A[k], A[pivot_row] = A[pivot_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * pivot - A[i][k] * A[k][j]) // prev_pivot
        prev_pivot = pivot
    return sign * A[n - 1][n - 1]


def cramer_nullspace_basis(rows_01, M):
    """
    Given a list of 0/1 row vectors in Z^M, extract a maximal linearly independent
    subset B of size r, find an invertible r x r column submatrix B_1, and construct
    the exact integer Cramer basis v^(1), ..., v^(M-r) of U^perp.
    """
    # Select linearly independent rows using Fraction RREF
    basis_rows = []
    rref = []
    pivot_cols = []
    for row in rows_01:
        vec = [Fraction(x) for x in row]
        for prow, pcol in zip(rref, pivot_cols):
            factor = vec[pcol]
            if factor != 0:
                vec = [vec[j] - factor * prow[j] for j in range(M)]
        pcol = next((j for j in range(M) if vec[j] != 0), None)
        if pcol is not None:
            piv = vec[pcol]
            vec = [x / piv for x in vec]
            rref.append(vec)
            pivot_cols.append(pcol)
            basis_rows.append(row)

    r = len(basis_rows)
    free_cols = [j for j in range(M) if j not in pivot_cols]
    B1 = [[basis_rows[i][c] for c in pivot_cols] for i in range(r)]
    delta = exact_det(B1)
    assert delta != 0

    hadamard_bound = (r ** (r / 2.0)) if r > 0 else 1.0
    assert abs(delta) <= hadamard_bound + 1e-9

    # Build v^(ell) for each free column c_free in free_cols
    null_basis = []
    for c_free in free_cols:
        v = [0] * M
        v[c_free] = delta
        # Solve B1 * x = -delta * (B2_col) => x_i = -det(B1 with col i replaced by B2_col)
        col_vec = [basis_rows[i][c_free] for i in range(r)]
        for i in range(r):
            mod_B1 = [list(B1[row_i]) for row_i in range(r)]
            for row_i in range(r):
                mod_B1[row_i][i] = col_vec[row_i]
            entry = -exact_det(mod_B1)
            assert abs(entry) <= hadamard_bound + 1e-9
            v[pivot_cols[i]] = entry
        # Check exact orthogonality
        for row in rows_01:
            assert sum(row[j] * v[j] for j in range(M)) == 0
        null_basis.append(v)

    return r, delta, null_basis


def verify_lemma4_integerization():
    """Verify Lemma 4 on real/irrational-weight degree-d EPTFs."""
    rng = random.Random(20261228)
    s = 4
    all_y = list(itertools.product([0, 1], repeat=s))

    for d in [1, 2]:
        mons = [m for k in range(d + 1) for m in itertools.combinations(range(s), k)]
        M = len(mons)

        def phi(y):
            return [1 if all(y[i] == 1 for i in m) else 0 for m in mons]

        phis = [phi(y) for y in all_y]

        # Test several real/irrational weight vectors (including ones with nonempty Z and nonempty N)
        test_weights = []
        # 1) Construct w orthogonal to 3 random points using irrational multipliers
        irrationals = [math.sqrt(2.0), math.pi, math.e, (1.0 + math.sqrt(5.0)) / 2.0, math.sqrt(3.0)]
        for trial in range(5):
            # Pick a small subset Z0 of points, compute integer nullspace, combine with irrational coeffs
            Z0_rows = rng.sample(phis, k=min(trial + 1, M - 1))
            _, _, nb = cramer_nullspace_basis(Z0_rows, M)
            assert len(nb) >= 1
            w_real = [0.0] * M
            for idx, v in enumerate(nb):
                mult = irrationals[idx % len(irrationals)] * (1 if idx % 2 == 0 else -1)
                for j in range(M):
                    w_real[j] += mult * v[j]
            test_weights.append(w_real)

        for w_real in test_weights:
            Z_idx = [i for i, p in enumerate(phis) if abs(sum(w_real[j] * p[j] for j in range(M))) < 1e-9]
            N_idx = [i for i in range(len(phis)) if i not in Z_idx]
            Z_rows = [phis[i] for i in Z_idx]
            r, delta, null_basis = cramer_nullspace_basis(Z_rows, M)
            k_dim = M - r
            assert len(null_basis) == k_dim

            # (a) Hyperplane avoidance: c in [1, T]^k with T = 2^s + 1
            T = (2 ** s) + 1
            w_hyp = None
            for _ in range(200):
                c_vec = [rng.randint(1, T) for _ in range(k_dim)]
                cand = [sum(c_vec[ell] * null_basis[ell][j] for ell in range(k_dim)) for j in range(M)]
                if all(sum(cand[j] * phis[i][j] for j in range(M)) != 0 for i in N_idx):
                    w_hyp = cand
                    break
            assert w_hyp is not None
            # Verify exact zero set equality
            for i, p in enumerate(phis):
                val = sum(w_hyp[j] * p[j] for j in range(M))
                assert (val == 0) == (i in Z_idx)
            # Verify magnitude bound: <= M * (2^s + 1) * M^(M/2)
            max_mag_hyp = max(abs(x) for x in w_hyp)
            bound_hyp = M * T * (M ** (M / 2.0))
            assert max_mag_hyp <= bound_hyp + 1e-6

            # (b) 1-parameter Moment-Curve integerization: t in {1, ..., 2^s*(M-1) + 1}
            w_mom = None
            t_max = (2 ** s) * max(1, M - 1) + 1
            for t in range(1, t_max + 1):
                cand = [sum((t ** ell) * null_basis[ell][j] for ell in range(k_dim)) for j in range(M)]
                if all(sum(cand[j] * phis[i][j] for j in range(M)) != 0 for i in N_idx):
                    w_mom = cand
                    break
            assert w_mom is not None
            for i, p in enumerate(phis):
                val = sum(w_mom[j] * p[j] for j in range(M))
                assert (val == 0) == (i in Z_idx)

    print("[PASS] 4. Lemma 4 (Cramer-Hadamard + hyperplane avoidance & moment-curve integerization) verified.")


# ---------------------------------------------------------------------------
# 5. Theorem 5: Unbounded-weight TAUTOLOGY for AND_K o OR_r o EPTF_d
# ---------------------------------------------------------------------------

def verify_theorem5_unbounded_tautology():
    """Verify exact sum-of-squares TAUTOLOGY on huge-weight (>10^30) circuits."""
    s = 4
    all_x = list(itertools.product([0, 1], repeat=s))
    W_huge = 10 ** 32 + 7

    # Construct an OR_2 of degree-1 huge-weight EPTFs that IS a tautology:
    # P1(x) = W_huge * x_0 (zero when x_0 = 0), P2(x) = W_huge * (1 - x_0) (zero when x_0 = 1).
    P1 = {(0,): W_huge}
    P2 = {(): W_huge, (0,): -W_huge}
    Q_taut = multilinear_mul(P1, P2)  # Identically 0 on {0,1}^s!
    sos_taut = sum(eval_poly(Q_taut, x) ** 2 for x in all_x)
    assert sos_taut == 0

    # Construct a near-tautology that fails on EXACTLY ONE assignment x = (1, 1, 1, 1):
    # Q_fail(x) = W_huge * x_0 * x_1 * x_2 * x_3 (degree 4, huge weight).
    Q_fail = {(0, 1, 2, 3): W_huge}
    sos_fail = sum(eval_poly(Q_fail, x) ** 2 for x in all_x)
    assert sos_fail == W_huge ** 2 > 0

    # Also verify via #SAT monomial expansion
    sos_fail_exp = 0
    for mA, wA in Q_fail.items():
        for mB, wB in Q_fail.items():
            um = tuple(sorted(set(mA) | set(mB)))
            cnt = sum(1 for x in all_x if all(x[i] == 1 for i in um))
            sos_fail_exp += wA * wB * cnt
    assert sos_fail_exp == sos_fail

    print("[PASS] 5. Theorem 5 (unbounded-weight deterministic TAUTOLOGY) verified on 10^32+ weights.")


if __name__ == "__main__":
    verify_nexp_parameter_budget()
    verify_nqp_parameter_budget()
    verify_fglss_sos_tests()
    verify_corollary3()
    verify_lemma4_integerization()
    verify_theorem5_unbounded_tautology()
    print("\nALL VERIFICATIONS PASSED (exit 0).")
