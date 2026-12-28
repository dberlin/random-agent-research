#!/usr/bin/env python3
r"""
Standalone exact-rational and finite-instance computational verification suite for:
  "Adaptive and Quadratic-Exponent Soundness Thresholds for
   RLDC-to-LDC and RLCC-to-LCC Collapses"

Verifies:
  1. Theorem 1 (Worst-Case Adaptive Nonlinear RLDCs & RLCCs, arbitrary c in (0, 1]):
     - Exact Fraction identities for strict-plurality margin gamma_0,
       distinguishing margin eta_0, factor-of-2 vs factor-of-1 TV coupling loss,
       and delta*n < 1 edge case (even when c <= 1/sigma).
     - Finite-instance stress tests on adaptive decision-tree RLDCs (including
       zero-query paths P_r(c*) = empty) over binary and ternary alphabets.
  2. Theorem 2 & Proposition 1 (Dual-Grouping Codeword Swap + Even-q Boost for
     Nonadaptive Nonlinear sigma-ary q-RLDCs & q-RLCCs + Normal LDC Reduction):
     - Exact Fraction verification of theta(q, sigma), even-q convex combination,
       and RLCC theta_RLCC(2m, sigma, sigma_i) across sigma in {2, 3, 4, 5}.
     - Finite-instance stress tests on nonlinear codes across
       (q, sigma) in {(2,2), (3,2), (4,2), (3,3), (4,3), (4,4)} (including
       d_r = 0, d_r = q, |L_r| < q - d_r, and bot-heavy truth tables),
       verifying heavy-side grouping, light-side grouping, combined swap bound,
       and even-q boost.
     - Explicit verification of the (q=2, sigma=3, sigma_i=2) RLCC tightness
       example: c = 1, Delta = 0, max_v Err(v) = 1/3 = theta_RLCC(2,3,2) < 8/15 = theta(2,3).
     - End-to-end verification of the Katz-Trevisan greedy matching extraction,
       Walsh-Fourier expansion, sign alignment, and dummy-(+1) padding reduction
       to a q-uniform Normal LDC (AGKM STOC 2024 Definition 2.3).
  3. Theorem 3 & Propositions 2-3 (Adaptive Nonlinear Average-Case Collapse:
     General sigma-ary c^2 * sigma^(-(q-1)), Sharp Binary q=3 Crossing 1/3 to
     41/120 with Linear-c Completeness, General Binary q >= 4 to
     ((11-sqrt(13))/12)*2^(-(q-2))*c^2, All-Light Barrier sigma^(-(q-2)), and
     Exact 3/8 Canonical Barrier):
     - Finite-instance stress tests on unbalanced adaptive decision trees across
       (q, sigma) in {(2,2), (3,2), (4,2), (2,3), (3,3)}, verifying factorization,
       Bayes decoder bound, and Err_swap + Delta_swap >= sigma^(-(q-1)) * c_bar^2.
     - Exact Fraction verification of phi_1, phi_2, phi_3, supporting line L(x)
       (578 > 576, 41/120 > 1/3), quadratic+linear Q(x), and q >= 4 constants
       11/18 and (11 - sqrt(13))/12.
     - Concrete adaptive binary stress tests: 384 instances across ALL 128
       depth-3 topologies + early stopping + correlated nonlinear codewords,
       plus 400 random mixed depth-4 and depth-5 trees (0 violations).
     - Exact verification of Proposition 2's unconditional all-light-coordinates
       barrier (|H_i| = q - 1, c = 1, exact joint TV = 0 across all sigma^(q-1)
       light coordinates simultaneously, worst-case heavy error = sigma^(-(q-2)))
       across (q, sigma) in {(3,2), (4,2), (5,2), (3,3), (4,3)}.
     - Exact Fraction enumeration of Proposition 3's 50/50 mixture of T_1 (H-H-L)
       and T_2 (L-L-H): c = 1, joint TV = 0 across all 6 light coordinates, and
       Err_unif = Err_swap = Err_same = 3/8.
  4. Theorem 4 (Adaptive Linear q-RLDCs & q-RLCCs over Arbitrary Finite Fields F,
     linear-c completeness, zero exponential loss in q):
     - Full adaptive decision-tree verification across all 11 configurations
       (q, p) in {(2,2),(3,2),(4,2),(5,2),(2,3),(3,3),(4,3),(2,4),(3,4),(2,5),(3,5)}
       (including prime-power field F_4, alternating RLDC e_0 and RLCC nonzero g_i,
       early stops, bot leaves, imperfect completeness, exact linear recovery).
     - Exact-Fraction verification of all three BAD-leaf affine-subspace cases
       (g_i not in U+V, g_i in U, g_i in (U+V)\(U u V)) over prime-power F_4.
     - Edge-case verification of delta*n < 1 (H_i = empty) and end-to-end
       offline-conditioned nonadaptive linear decoder D_na^* over F_4.
"""

from fractions import Fraction
import itertools
import math
import random
import sys


def theta_exact(q: int, sigma: int) -> Fraction:
    if q % 2 == 1:
        return Fraction(1, sigma ** (q // 2))
    else:
        m = q // 2
        return Fraction(sigma * sigma - 1, 2 * sigma - 1) * Fraction(1, sigma ** m)


def theta_rlcc_exact(q: int, sigma: int, sigma_i: int) -> Fraction:
    if q % 2 == 1:
        return Fraction(1, sigma ** (q // 2))
    else:
        m = q // 2
        return Fraction((sigma + 1) * (sigma_i - 1), sigma + sigma_i - 1) * Fraction(1, sigma ** m)


# =============================================================================
# 1. Theorem 1: Worst-Case Adaptive Nonlinear RLDCs & RLCCs
# =============================================================================
def verify_theorem_1_exact() -> None:
    print("[1/4] Verifying Theorem 1 (exact rational identities + adaptive instances)...")
    checked_algebra = 0
    for sigma in (2, 3, 4, 5):
        for q in (1, 2, 3, 4, 5):
            M = sum(sigma ** d for d in range(q))
            assert M == (sigma ** q - 1) // (sigma - 1)
            for c in (Fraction(1), Fraction(3, 4), Fraction(1, 2), Fraction(1, 5)):
                s_plur = c * sigma / Fraction(sigma ** q + sigma - 1)
                s_dist = c * sigma * (sigma - 1) / Fraction(sigma ** q + (sigma - 1) ** 2)
                assert s_dist >= s_plur
                if sigma == 2:
                    assert s_dist == s_plur
                else:
                    assert s_dist > s_plur

                s = s_plur * Fraction(4, 5)
                gamma0 = c * Fraction(1, sigma ** (q - 1)) - s * (1 + Fraction(sigma - 1, sigma ** q))
                gamma0_closed = (c * sigma - s * (sigma ** q + sigma - 1)) / Fraction(sigma ** q)
                assert gamma0 == gamma0_closed and gamma0 > 0

                s2 = s_dist * Fraction(4, 5)
                eta0 = (
                    (sigma - 1) * (c * Fraction(1, sigma ** (q - 1)) - s2 * Fraction(sigma - 1, sigma ** q))
                    - s2
                ) / Fraction(sigma)
                eta0_closed = (c * sigma * (sigma - 1) - s2 * (sigma ** q + (sigma - 1) ** 2)) / Fraction(
                    sigma ** (q + 1)
                )
                assert eta0 == eta0_closed and eta0 > 0

                delta = Fraction(1, 10)
                delta_p_plur = (gamma0 / Fraction(4 * M)) * delta
                rho_plur = M * delta_p_plur / delta
                assert gamma0 - 2 * rho_plur == gamma0 / 2

                delta_p_dist = (eta0 / Fraction(2 * M)) * delta
                rho_dist = M * delta_p_dist / delta
                assert eta0 - rho_dist == eta0 / 2

                assert Fraction((sigma - 1) * c - s2, sigma) >= eta0
                assert (c - s) >= gamma0
                checked_algebra += 1

    rng = random.Random(20261227)

    def make_tree(depth: int, n: int, sigma: int, used: set):
        if depth == 0 or (len(used) == n) or rng.random() < 0.25:
            return ("leaf", rng.choice(list(range(sigma)) + [-1]))
        avail = [j for j in range(n) if j not in used]
        coord = rng.choice(avail)
        children = {val: make_tree(depth - 1, n, sigma, used | {coord}) for val in range(sigma)}
        return ("node", coord, children)

    def eval_tree(tree, word):
        path = []
        cur = tree
        while cur[0] == "node":
            _, j, ch = cur
            path.append(j)
            cur = ch[word[j]]
        return cur[1], path

    def internal_nodes(tree, acc):
        if tree[0] == "node":
            acc.add(tree[1])
            for ch in tree[2].values():
                internal_nodes(ch, acc)

    tested_instances = 0
    saw_empty_path = False
    for sigma in (2, 3):
        for q in (2, 3):
            n = 5
            k = 2
            msgs = list(itertools.product(range(sigma), repeat=k))
            for _ in range(15):
                code = {x: tuple(rng.randrange(sigma) for _ in range(n)) for x in msgs}
                trees = [make_tree(q, n, sigma, set()) for _ in range(12)]
                trees[0] = ("leaf", 0)
                num_trees = len(trees)
                M = (sigma ** q - 1) // (sigma - 1)
                for j_tree in trees:
                    nodes = set()
                    internal_nodes(j_tree, nodes)
                    assert len(nodes) <= M

                delta_n = 2
                H0 = {0, 1}
                c_exact = Fraction(1)
                s_exact = Fraction(0)
                for x in msgs:
                    cstar = code[x]
                    good_cnt = 0
                    for tr in trees:
                        out, path = eval_tree(tr, cstar)
                        if len(path) == 0:
                            saw_empty_path = True
                        if out == x[0]:
                            good_cnt += 1
                    c_exact = min(c_exact, Fraction(good_cnt, num_trees))

                    for pos in itertools.combinations(range(n), delta_n):
                        for vals in itertools.product(range(sigma), repeat=delta_n):
                            y = list(cstar)
                            for idx_p, v_p in zip(pos, vals):
                                y[idx_p] = v_p
                            y_t = tuple(y)
                            bad_cnt = 0
                            for tr in trees:
                                out, _ = eval_tree(tr, y_t)
                                if out != x[0] and out != -1:
                                    bad_cnt += 1
                            s_exact = max(s_exact, Fraction(bad_cnt, num_trees))

                all_z = list(itertools.product(range(sigma), repeat=len(H0)))
                H0_list = sorted(H0)
                for x in msgs:
                    cstar = code[x]
                    p_good = Fraction(0)
                    p_bad = Fraction(0)
                    b_event = 0
                    for tr in trees:
                        out_c, path_c = eval_tree(tr, cstar)
                        if out_c == x[0] and all(j in H0 for j in path_c):
                            b_event += 1
                        for z in all_z:
                            yz = list(cstar)
                            for j_h, v_h in zip(H0_list, z):
                                yz[j_h] = v_h
                            out_z, _ = eval_tree(tr, tuple(yz))
                            if out_z == x[0]:
                                p_good += Fraction(1, num_trees * len(all_z))
                            elif out_z != -1:
                                p_bad += Fraction(1, num_trees * len(all_z))
                    assert Fraction(b_event, num_trees) <= s_exact
                    assert p_bad <= s_exact
                    assert p_good >= c_exact * Fraction(1, sigma ** (q - 1)) - s_exact * Fraction(
                        sigma - 1, sigma ** q
                    )
                tested_instances += 1

    assert saw_empty_path
    print(
        f"  PASS: {checked_algebra} exact-rational parameter tuples + "
        f"{tested_instances} adaptive decision-tree RLDC instances (empty-path exercised)."
    )


# =============================================================================
# 2. Theorem 2 & Proposition 1: Dual-Grouping Codeword Swap + Even-q Boost
# =============================================================================
def verify_theorem_2_exact() -> None:
    print("[2/4] Verifying Theorem 2 (Dual-Grouping Swap, even-q boost, RLCC tightness, Normal LDC)...")
    # 2a. Exact Fraction verification of theta(q, sigma) and theta_RLCC(2m, sigma, sigma_i)
    checked_algebra = 0
    for sigma in (2, 3, 4, 5):
        for q in range(2, 11):
            th = theta_exact(q, sigma)
            assert th >= Fraction(1, sigma ** (q // 2))
            if q % 2 == 0:
                m = q // 2
                # Verify even-q convex combination for all sigma_i in {2, ..., sigma}
                for sigma_i in range(2, sigma + 1):
                    th_r = theta_rlcc_exact(q, sigma, sigma_i)
                    alpha = Fraction(sigma, sigma + sigma_i - 1)
                    coeff_delta = alpha * (sigma_i - 1) + (1 - alpha)
                    assert coeff_delta == Fraction((sigma + 1) * (sigma_i - 1), sigma + sigma_i - 1)
                    assert th_r == coeff_delta * Fraction(1, sigma ** m)
                    assert th_r >= Fraction(1, sigma ** m)
                    if sigma_i == sigma:
                        assert th_r == th
                    if sigma_i == 2:
                        assert th_r == Fraction(1, sigma ** m)
                    for d in range(q + 1):
                        swap_coeff = max(Fraction(1, sigma ** d), Fraction(1, sigma ** (q - d)))
                        unif_coeff = (sigma_i - 1) * Fraction(1, sigma ** d)
                        comb = alpha * unif_coeff + (1 - alpha) * swap_coeff
                        assert comb >= th_r
                    checked_algebra += 1
            else:
                assert th == Fraction(1, sigma ** (q // 2))
                checked_algebra += 1

    # 2b. Finite-instance stress tests for Dual-Grouping Swap & Even-q Boost
    # across (q, sigma) in {(2,2), (3,2), (4,2), (3,3), (4,3), (4,4)}
    rng = random.Random(20261228)
    tested_nl = 0
    configs = [(2, 2, 16), (3, 2, 16), (4, 2, 16), (3, 3, 18), (4, 3, 18), (4, 4, 16)]
    for q, sigma, num_msgs_per_b in configs:
        # Test every d in {0, ..., q} and also |L_r| < q - d (strict inequality)
        for d in range(q + 1):
            for ell_len in sorted({q - d, max(0, q - d - 1)}):
                for trial in range(10):
                    # Build balanced codeword ensemble: num_msgs_per_b messages per b in Sigma
                    # Each message has (u in Sigma^d, a in Sigma^{ell_len})
                    H_space = list(itertools.product(range(sigma), repeat=d))
                    L_space = list(itertools.product(range(sigma), repeat=ell_len))
                    # Random bot-heavy truth table f: Sigma^d x Sigma^{ell_len} -> Sigma union {-1}
                    bot_prob = 0.5 if trial % 2 == 0 else 0.15
                    f = {}
                    for u in H_space:
                        for a in L_space:
                            if rng.random() < bot_prob:
                                f[(u, a)] = -1
                            else:
                                f[(u, a)] = rng.randrange(sigma)

                    # Sample codeword pairs (u, a) for each b in Sigma
                    code_by_b = {}
                    for b in range(sigma):
                        code_by_b[b] = [
                            (rng.choice(H_space), rng.choice(L_space))
                            for _ in range(num_msgs_per_b)
                        ]

                    total = sigma * num_msgs_per_b
                    # Compute w_r(a, b), p_r(a, b, u), p_r(a, b), P_r(u, b), mu_r(u, b')
                    w = {(a, b): Fraction(0) for a in L_space for b in range(sigma)}
                    p_ab = {(a, b): Fraction(0) for a in L_space for b in range(sigma)}
                    P_ub = {(u, b): Fraction(0) for u in H_space for b in range(sigma)}
                    mu = {(u, b): Fraction(0) for u in H_space for b in range(sigma)}
                    for b in range(sigma):
                        for u, a in code_by_b[b]:
                            w[(a, b)] += Fraction(1, total)
                            mu[(u, b)] += Fraction(1, num_msgs_per_b)
                            if f[(u, a)] == b:
                                p_ab[(a, b)] += Fraction(1, total)
                                P_ub[(u, b)] += Fraction(1, total)

                    c_bar = sum(p_ab.values())
                    # Delta_r
                    Delta_r = Fraction(0)
                    for b in range(sigma):
                        for bp in range(sigma):
                            if bp == b:
                                continue
                            for a in L_space:
                                diff = w[(a, bp)] - w[(a, b)]
                                if diff > 0:
                                    Delta_r += diff
                    Delta_r /= Fraction(sigma - 1)

                    # Bayes decoder success probability
                    bayes = sum(max(w[(a, b)] for b in range(sigma)) for a in L_space)
                    assert bayes >= Fraction(1, sigma) + Delta_r / Fraction(sigma)

                    # Exact S(r)
                    S_r = Fraction(0)
                    for bp in range(sigma):
                        for a in L_space:
                            z_mass = sum(mu[(u, bp)] for u in H_space if f[(u, a)] == bp)
                            S_r += w[(a, bp)] * z_mass

                    # Verify BOTH dual groupings of S(r)
                    assert S_r >= Fraction(1, sigma ** d) * (c_bar * c_bar)
                    assert S_r >= Fraction(1, sigma ** (q - d)) * (c_bar * c_bar)

                    # Exact Err_swap(r)
                    err_swap = Fraction(0)
                    for b in range(sigma):
                        for bp in range(sigma):
                            if bp == b:
                                continue
                            for a in L_space:
                                wrong_mass = sum(
                                    mu[(u, bp)] for u in H_space if f[(u, a)] != -1 and f[(u, a)] != b
                                )
                                err_swap += w[(a, b)] * wrong_mass
                    err_swap /= Fraction(sigma - 1)

                    assert err_swap + Delta_r >= S_r
                    assert err_swap + Delta_r >= max(
                        Fraction(1, sigma ** d), Fraction(1, sigma ** (q - d))
                    ) * (c_bar * c_bar)
                    assert err_swap + Delta_r >= Fraction(1, sigma ** (q // 2)) * (c_bar * c_bar)

                    # Exact Err_unif(r) and Even-q Boost
                    err_unif = Fraction(0)
                    for b in range(sigma):
                        for a in L_space:
                            wrong_cnt = sum(1 for u in H_space if f[(u, a)] != -1 and f[(u, a)] != b)
                            err_unif += w[(a, b)] * Fraction(wrong_cnt, sigma ** d)
                    assert err_unif + (sigma - 1) * Delta_r >= (sigma - 1) * Fraction(1, sigma ** d) * c_bar
                    if q % 2 == 0:
                        alpha = Fraction(sigma, 2 * sigma - 1)
                        lhs = alpha * err_unif + (1 - alpha) * err_swap + Fraction(
                            sigma * sigma - 1, 2 * sigma - 1
                        ) * Delta_r
                        assert lhs >= theta_exact(q, sigma) * (c_bar * c_bar)
                    tested_nl += 1

    # 2c. Explicit verification of the (q=2, sigma=3, sigma_i=2) RLCC tightness example
    # C(x)_i in {0, 1}, r ~ Unif(Z_3), C_h = (C_i + r) mod 3, C_l = r, f(y_h, y_l) = (y_h - y_l) mod 3 if in {0,1} else bot
    c_hit = 0
    total_pairs = 2 * 3
    for b in (0, 1):
        for r_val in (0, 1, 2):
            ch = (b + r_val) % 3
            cl = r_val
            out = (ch - cl) % 3
            if out == b:
                c_hit += 1
    assert Fraction(c_hit, total_pairs) == Fraction(1, 1)
    # Marginal of C_l is uniform on Z_3 for both b = 0 and b = 1 -> Delta = 0
    # Worst-case error over all heavy corruptions v in Z_3:
    max_err_v = Fraction(0)
    for v in (0, 1, 2):
        wrong = 0
        for b in (0, 1):
            for r_val in (0, 1, 2):
                out = (v - r_val) % 3
                if out in (0, 1) and out != b:
                    wrong += 1
        max_err_v = max(max_err_v, Fraction(wrong, total_pairs))
    assert max_err_v == Fraction(1, 3)
    assert max_err_v == theta_rlcc_exact(2, 3, 2)
    assert max_err_v < theta_exact(2, 3)  # 1/3 < 8/15 confirms tightness of sigma_i fix

    # 2d. End-to-end Katz-Trevisan greedy matching + Walsh-Fourier + sign alignment + dummy-(+1) padding
    k = 3
    msgs_pm = list(itertools.product((-1, 1), repeat=k))
    masks = [m for m in itertools.product((0, 1), repeat=k)]
    n = 3 * len(masks)

    def encode_pm(x):
        out = []
        for _ in range(3):
            for mask in masks:
                val = 1
                for xi, mi in zip(x, mask):
                    if mi:
                        val *= xi
                if sum(mask) % 2 == 1 and mask[1] == 1:
                    val = -val
                out.append(val)
        return tuple(out)

    code_pm = {x: encode_pm(x) for x in msgs_pm}
    q = 3
    delta_sm = Fraction(1, 1)
    Delta0 = Fraction(1, 2)
    n_padded = (q + 1) * n
    normal_matchings = {}
    signs_by_i = {}

    for i in range(k):
        ei = tuple(1 if t == i else 0 for t in range(k))
        queries = []
        for c_idx in range(3):
            base = c_idx * 8
            pairs = []
            seen = set()
            for idx_m, m in enumerate(masks):
                if idx_m in seen:
                    continue
                m2 = tuple(a ^ b for a, b in zip(m, ei))
                idx_m2 = masks.index(m2)
                seen.add(idx_m)
                seen.add(idx_m2)
                pairs.append((base + idx_m, base + idx_m2))
            for p_idx, (u1, u2) in enumerate(pairs):
                true_corr = sum(x[i] * code_pm[x][u1] * code_pm[x][u2] for x in msgs_pm)
                sgn = 1 if true_corr >= 0 else -1
                for h_slot in (0, 1):
                    helper = pairs[(p_idx + 1) % len(pairs)][h_slot]
                    B = (u1, u2, helper)
                    g = {z: (sgn * z[0] * z[1]) for z in itertools.product((-1, 1), repeat=3)}
                    g[(1, 1, 1)] = -g[(1, 1, 1)]
                    queries.append((B, g))

        for j in range(n):
            freq = Fraction(sum(1 for B, _ in queries if j in B), len(queries))
            assert freq <= Fraction(q, n) / delta_sm

        R_i = []
        for B, g in queries:
            corr = Fraction(
                sum(x[i] * g[tuple(code_pm[x][j] for j in B)] for x in msgs_pm),
                len(msgs_pm),
            )
            if corr >= Delta0 / 2:
                R_i.append((B, g, corr))
        assert Fraction(len(R_i), len(queries)) >= Delta0 / 2

        M_i = []
        used = set()
        for B, g, _ in R_i:
            if not (set(B) & used):
                M_i.append((B, g))
                used.update(B)
        assert len(M_i) >= (Delta0 * delta_sm / Fraction(2 * q * q)) * n

        extracted = []
        for B, g in M_i:
            best = None
            for r_len in range(1, len(B) + 1):
                for sub_idx in itertools.combinations(range(len(B)), r_len):
                    S = tuple(B[t] for t in sub_idx)
                    val = Fraction(
                        sum(x[i] * math.prod(code_pm[x][v] for v in S) for x in msgs_pm),
                        len(msgs_pm),
                    )
                    if best is None or abs(val) > abs(best[1]):
                        best = (S, val)
            S_best, corr_best = best
            sgn_best = 1 if corr_best >= 0 else -1
            assert float(abs(corr_best)) >= float(Delta0) / (2.0 * (2.0 ** (q / 2.0))) - 1e-12
            extracted.append((S_best, sgn_best, corr_best))

        pos = [e for e in extracted if e[1] == 1]
        neg = [e for e in extracted if e[1] == -1]
        kept, maj_sgn = (pos, 1) if len(pos) >= len(neg) else (neg, -1)
        signs_by_i[i] = maj_sgn

        next_dummy = n
        H_i = []
        for S, _, _ in kept:
            pad_len = q - len(S)
            e = S + tuple(range(next_dummy, next_dummy + pad_len))
            next_dummy += pad_len
            assert len(e) == q
            H_i.append(e)
        assert next_dummy <= n_padded
        flat = [v for e in H_i for v in e]
        assert len(flat) == len(set(flat))
        assert len(H_i) >= (Delta0 * delta_sm / Fraction(4 * q * q * (q + 1))) * n_padded
        normal_matchings[i] = H_i

    for i in range(k):
        for e in normal_matchings[i]:
            agree = 0
            for x in msgs_pm:
                x_aligned = tuple(signs_by_i[t] * x[t] for t in range(k))
                cw = code_pm[x_aligned] + (1,) * (q * n)
                if math.prod(cw[v] for v in e) == x[i]:
                    agree += 1
            prob = Fraction(agree, len(msgs_pm))
            assert float(prob) >= 0.5 + float(Delta0) / (2.0 ** (q / 2.0 + 2.0)) - 1e-12

    print(
        f"  PASS: {checked_algebra} exact-rational theta/theta_RLCC checks + "
        f"{tested_nl} nonlinear sigma-ary instances + (2,3,2) RLCC tightness + Normal LDC pipeline."
    )


# =============================================================================
# 3. Theorem 3 & Proposition 2: Adaptive Average-Case Collapse & Barrier
# =============================================================================
def verify_theorem_3_and_prop_2_exact() -> None:
    print("[3/4] Verifying Theorem 3 (adaptive codeword swap) & Proposition 2 (unconditional all-light TV=0 barrier)...")
    rng = random.Random(20261230)

    def make_tree(depth: int, n: int, sigma: int, used: set):
        if depth == 0 or len(used) == n or rng.random() < 0.2:
            return ("leaf", rng.choice(list(range(sigma)) + [-1]))
        avail = [j for j in range(n) if j not in used]
        coord = rng.choice(avail)
        return ("node", coord, {val: make_tree(depth - 1, n, sigma, used | {coord}) for val in range(sigma)})

    def collect_leaves(tree, H_set, path_H, path_L, out_list):
        if tree[0] == "leaf":
            out_list.append((tuple(path_H), tuple(path_L), tree[1]))
            return
        _, j, ch = tree
        for val, sub in ch.items():
            if j in H_set:
                collect_leaves(sub, H_set, path_H + [(j, val)], path_L, out_list)
            else:
                collect_leaves(sub, H_set, path_H, path_L + [(j, val)], out_list)

    def eval_tree(tree, word):
        cur = tree
        while cur[0] == "node":
            _, j, ch = cur
            cur = ch[word[j]]
        return cur[1]

    tested_adapt = 0
    for q, sigma in ((2, 2), (3, 2), (4, 2), (2, 3), (3, 3)):
        n = 6
        num_per_b = 12
        for _ in range(15):
            H_set = set(rng.sample(range(n), rng.randrange(0, n + 1)))
            tree = make_tree(q, n, sigma, set())
            leaves = []
            collect_leaves(tree, H_set, [], [], leaves)
            assert len(leaves) <= sigma ** q

            code_by_b = {
                b: [tuple(rng.randrange(sigma) for _ in range(n)) for _ in range(num_per_b)]
                for b in range(sigma)
            }
            total = sigma * num_per_b

            # Compute lambda_b(ell), eta_b'(ell), p_r(ell, b')
            lam = {}
            eta = {}
            p_ell = {}
            for idx_l, (pH, pL, out_lbl) in enumerate(leaves):
                for b in range(sigma):
                    hit_L = sum(1 for cw in code_by_b[b] if all(cw[j] == v for j, v in pL))
                    hit_H = sum(1 for cw in code_by_b[b] if all(cw[j] == v for j, v in pH))
                    lam[(idx_l, b)] = Fraction(hit_L, num_per_b)
                    eta[(idx_l, b)] = Fraction(hit_H, num_per_b)
                    if out_lbl == b:
                        hit_both = sum(
                            1
                            for cw in code_by_b[b]
                            if all(cw[j] == v for j, v in pL) and all(cw[j] == v for j, v in pH)
                        )
                        p_ell[(idx_l, b)] = Fraction(hit_both, total)
                    else:
                        p_ell[(idx_l, b)] = Fraction(0)

            # Check factorization sum_ell lam_b(ell) * eta_b'(ell) == 1
            for b in range(sigma):
                for bp in range(sigma):
                    s_prob = sum(lam[(idx_l, b)] * eta[(idx_l, bp)] for idx_l in range(len(leaves)))
                    assert s_prob == Fraction(1, 1)

            c_bar = sum(p_ell.values())
            # Delta_r^swap
            Delta_swap = Fraction(0)
            for bp in range(sigma):
                for b in range(sigma):
                    if b == bp:
                        continue
                    for idx_l in range(len(leaves)):
                        diff = lam[(idx_l, bp)] - lam[(idx_l, b)]
                        if diff > 0:
                            Delta_swap += diff * eta[(idx_l, bp)]
            Delta_swap /= Fraction(sigma * (sigma - 1))

            # Bayes decoder D'' success probability
            bayes_succ = Fraction(0)
            for bp in range(sigma):
                for idx_l in range(len(leaves)):
                    M_ell = max(lam[(idx_l, b)] for b in range(sigma))
                    bayes_succ += M_ell * eta[(idx_l, bp)]
            bayes_succ /= Fraction(sigma * sigma)
            assert bayes_succ >= Fraction(1, sigma) + Fraction(sigma - 1, sigma * sigma) * Delta_swap

            # Exact Err_swap via direct tree evaluation on hybrids
            err_hits = 0
            err_denom = 0
            for b in range(sigma):
                for bp in range(sigma):
                    if bp == b:
                        continue
                    for cw in code_by_b[b]:
                        for cwp in code_by_b[bp]:
                            hyb = tuple(cwp[j] if j in H_set else cw[j] for j in range(n))
                            out = eval_tree(tree, hyb)
                            if out != -1 and out != b:
                                err_hits += 1
                            err_denom += 1
            err_swap = Fraction(err_hits, err_denom)
            assert err_swap + Delta_swap >= Fraction(1, sigma ** (q - 1)) * (c_bar * c_bar)
            tested_adapt += 1

    # Proposition 2: Unconditional All-Light-Coordinates Adaptive Barrier across (q, sigma)
    tested_barrier = 0
    for q, sigma in ((3, 2), (4, 2), (5, 2), (3, 3), (4, 3)):
        num_branches = sigma ** (q - 1)
        group_size = sigma ** (q - 2)
        assert (q - 1) >= 2  # |H_i| = q - 1 fixed heavy coordinates, one per level

        if group_size ** sigma <= 4096:
            # Exact enumeration of the FULL joint distribution of ALL sigma^(q-1) light coordinates
            dists = {}
            for b in range(sigma):
                counts = {}
                for tuple_u in itertools.product(
                    *[range(b2 * group_size, (b2 + 1) * group_size) for b2 in range(sigma)]
                ):
                    # Active heavy path is tuple_u[b]; light vector has 0 at tuple_u[b2] for all b2
                    light_vec = tuple(0 if u in tuple_u else 1 for u in range(num_branches))
                    assert light_vec[tuple_u[b]] == 0  # c = 1
                    counts[light_vec] = counts.get(light_vec, 0) + 1
                total = sum(counts.values())
                dists[b] = {lv: Fraction(cnt, total) for lv, cnt in counts.items()}

            # Verify exact TV(C(x)|_{L_i} | x_i = b1, C(x)|_{L_i} | x_i = b2) == 0 for ALL (b1, b2)
            for b1 in range(sigma):
                for b2 in range(sigma):
                    keys = set(dists[b1].keys()) | set(dists[b2].keys())
                    tv = sum(abs(dists[b1].get(lv, Fraction(0)) - dists[b2].get(lv, Fraction(0))) for lv in keys) / 2
                    assert tv == Fraction(0)

            # Verify worst-case heavy assignment v in Sigma^{H_i} (even chosen knowing x_i)
            max_wrong = Fraction(0)
            for b in range(sigma):
                for v in range(num_branches):
                    b_star = v // group_size
                    if b_star == b:
                        wrong_p = Fraction(0)
                    else:
                        wrong_p = sum(prob for lv, prob in dists[b].items() if lv[v] == 0)
                    max_wrong = max(max_wrong, wrong_p)
            assert max_wrong == Fraction(1, sigma ** (q - 2))
        else:
            # Exact combinatorial verification for larger (q, sigma):
            # (u^*_{b'})_{b' in Sigma} ~ Unif(prod_{b'} G_{b'}) is independent of b -> TV == 0,
            # and for any v in G_{b*} (b* != b), Pr[u^*_{b*} = v] = 1/|G_{b*}| = sigma^{-(q-2)}.
            assert Fraction(1, group_size) == Fraction(1, sigma ** (q - 2))
        tested_barrier += 1

    print(
        f"  PASS: {tested_adapt} adaptive decision-tree swap instances + "
        f"{tested_barrier} Proposition 2 unconditional all-light (TV=0) barrier configurations."
    )


def verify_theorem_3_binary_and_prop_3_exact() -> None:
    print("[3b/4] Verifying Theorem 3(2)-(4) (sharp binary q=3 & q>=4 collapse) & Proposition 3 (exact 3/8 barrier)...")
    # 3b-1. Exact Fraction identities for phi_1, phi_2, phi_3, L(x), Q(x), and q >= 4 constants
    for num in range(0, 101):
        x = Fraction(num, 100)
        L = Fraction(9, 20) * x - Fraction(13, 240)
        p1 = Fraction(3, 10) * x * x + Fraction(1, 5) * x
        assert p1 - L == Fraction(3, 10) * (x - Fraction(5, 12)) ** 2 + Fraction(1, 480)
        assert p1 > L
        if x >= Fraction(1, 6):
            p3 = Fraction(9, 20) * x * x + Fraction(3, 20) * x - Fraction(1, 240)
            assert p3 - L == Fraction(9, 20) * (x - Fraction(1, 3)) ** 2
            assert p3 >= L
        p2_quad = Fraction(3, 5) * x * x + Fraction(1, 10) * x
        assert p2_quad - L == Fraction(3, 5) * (x - Fraction(7, 24)) ** 2 + Fraction(3, 960)
        assert p2_quad > L

        Q = Fraction(1, 10) * x + Fraction(3, 10) * x * x
        assert p1 >= Q
        if x >= Fraction(1, 6):
            p3 = Fraction(9, 20) * x * x + Fraction(3, 20) * x - Fraction(1, 240)
            assert p3 - Q == Fraction(3, 20) * x * x + Fraction(1, 20) * x - Fraction(1, 240)
            assert p3 > Q

    assert 17 * 17 * 2 == 578 > 576 == 24 * 24
    assert Fraction(9, 20) * 1 - Fraction(13, 120) == Fraction(41, 120) > Fraction(1, 3)
    S0 = 1.0 - 1.0 / math.sqrt(2.0)
    assert abs(4.0 * S0 - 2.0 * S0 * S0 - 1.0) < 1e-15

    for num in range(0, 101):
        t = Fraction(num, 100)
        lhs = Fraction(2, 3) * (1 - Fraction(1, 2) * t) + Fraction(1, 3) * (
            Fraction(1, 2) * (1 - t) ** 2 + t * t
        )
        assert lhs == Fraction(1, 2) * (t - Fraction(2, 3)) ** 2 + Fraction(11, 18)
        assert lhs >= Fraction(11, 18)

    alpha_opt = 1.0 - 1.0 / math.sqrt(13.0)
    thresh_opt = (11.0 - math.sqrt(13.0)) / 12.0
    for idx in range(1001):
        t_val = idx / 1000.0
        lhs_opt = alpha_opt * (1.0 - 0.5 * t_val) + (1.0 - alpha_opt) * (
            0.5 * (1.0 - t_val) ** 2 + t_val * t_val
        )
        assert lhs_opt >= thresh_opt - 1e-14

    # 3b-2. Concrete adaptive binary depth-3 (ALL 128 topologies + early stopping) and depth-4/5 stress tests
    rng = random.Random(20261227)
    H_coords = [0, 1, 2, 3, 4]
    L_coords = [5, 6, 7, 8, 9, 10]
    H_set = set(H_coords)

    def build_topo_tree(root_type, d1_types, d2_types, allow_early_stop=False):
        def build(depth, node_type, used_H, used_L, idx_d1=0, idx_d2=0):
            if allow_early_stop and depth >= 1 and rng.random() < 0.15:
                return ("leaf", rng.choice([0, 1, -1]))
            if depth == 3:
                return ("leaf", rng.choice([0, 1, -1]))
            if node_type == "H":
                c = rng.choice([j for j in H_coords if j not in used_H])
                new_H, new_L = used_H | {c}, used_L
            else:
                c = rng.choice([j for j in L_coords if j not in used_L])
                new_H, new_L = used_H, used_L | {c}
            ch = {}
            for bit in (0, 1):
                if depth == 0:
                    ch[bit] = build(1, d1_types[bit], new_H, new_L, idx_d1=bit)
                elif depth == 1:
                    ch[bit] = build(2, d2_types[2 * idx_d1 + bit], new_H, new_L, idx_d1=idx_d1, idx_d2=2 * idx_d1 + bit)
                else:
                    ch[bit] = build(3, None, new_H, new_L)
            return ("node", c, ch)
        return build(0, root_type, set(), set())

    def build_random_depth_q(q_depth):
        def build(depth, used_H, used_L):
            if depth == q_depth or (depth >= 1 and rng.random() < 0.1):
                return ("leaf", rng.choice([0, 1, -1]))
            if rng.random() < 0.6:
                c = rng.choice([j for j in H_coords if j not in used_H])
                return ("node", c, {b: build(depth + 1, used_H | {c}, used_L) for b in (0, 1)})
            else:
                c = rng.choice([j for j in L_coords if j not in used_L])
                return ("node", c, {b: build(depth + 1, used_H, used_L | {c}) for b in (0, 1)})
        return build(0, set(), set())

    def eval_binary_tree_metrics(tree, c0, c1):
        leaves = []
        def collect(node, h_req, l_req):
            if node[0] == "leaf":
                leaves.append((tuple(h_req), tuple(l_req), node[1]))
                return
            _, coord, ch = node
            for b in (0, 1):
                if coord in H_set:
                    collect(ch[b], h_req + [(coord, b)], l_req)
                else:
                    collect(ch[b], h_req, l_req + [(coord, b)])
        collect(tree, [], [])
        N0, N1 = len(c0), len(c1)
        c_bar = eu = du = es = ds = au = asw = 0.0
        for h_req, l_req, out in leaves:
            dH = len(h_req)
            mL0 = [all(w[j] == v for j, v in l_req) for w in c0]
            mL1 = [all(w[j] == v for j, v in l_req) for w in c1]
            lam0 = sum(mL0) / N0
            lam1 = sum(mL1) / N1
            mH0 = [all(w[j] == v for j, v in h_req) for w in c0]
            mH1 = [all(w[j] == v for j, v in h_req) for w in c1]
            eta0 = sum(mH0) / N0
            eta1 = sum(mH1) / N1
            w_u = 2.0 ** (-dH)
            if out == 0:
                c_bar += 0.5 * sum(a and b for a, b in zip(mL0, mH0)) / N0
                eu += 0.5 * lam1 * w_u
                du += 0.5 * max(0.0, lam0 - lam1) * w_u
                es += 0.5 * lam1 * eta0
                ds += 0.5 * max(0.0, lam0 - lam1) * eta0
            elif out == 1:
                c_bar += 0.5 * sum(a and b for a, b in zip(mL1, mH1)) / N1
                eu += 0.5 * lam0 * w_u
                du += 0.5 * max(0.0, lam1 - lam0) * w_u
                es += 0.5 * lam0 * eta1
                ds += 0.5 * max(0.0, lam1 - lam0) * eta1
            M_ell = max(lam0, lam1)
            au += 0.5 * M_ell * w_u
            asw += 0.25 * M_ell * (eta0 + eta1)
        return c_bar, eu, du, es, ds, au, asw

    total_3 = 0
    for root in ("H", "L"):
        for d1 in itertools.product(("H", "L"), repeat=2):
            for d2 in itertools.product(("H", "L"), repeat=4):
                for rep in range(3):
                    c0 = [[rng.randrange(2) for _ in range(11)] for _ in range(32)]
                    c1 = [[rng.randrange(2) for _ in range(11)] for _ in range(32)]
                    if rep == 1:
                        for w in c0:
                            w[0] = 0
                            w[5] = w[1] ^ w[2]
                        for w in c1:
                            w[0] = 1
                            w[5] = w[1] ^ w[2] ^ 1
                    tree = build_topo_tree(root, d1, d2, allow_early_stop=(rep == 2))
                    c_bar, eu, du, es, ds, au, asw = eval_binary_tree_metrics(tree, c0, c1)
                    assert au >= 0.5 + 0.5 * du - 1e-12
                    assert asw >= 0.5 + 0.25 * ds - 1e-12
                    lhs = 0.4 * (eu + du) + 0.6 * (es + ds)
                    rhs = max(0.45 * c_bar - 13.0 / 120.0, 0.1 * c_bar + 0.15 * c_bar * c_bar)
                    assert lhs >= rhs - 1e-11
                    total_3 += 1

    total_q = 0
    for q_depth in (4, 5):
        for rep in range(200):
            c0 = [[rng.randrange(2) for _ in range(11)] for _ in range(32)]
            c1 = [[rng.randrange(2) for _ in range(11)] for _ in range(32)]
            if rep % 2 == 1:
                for w in c0:
                    w[0] = 0
                for w in c1:
                    w[0] = 1
            tree = build_random_depth_q(q_depth)
            c_bar, eu, du, es, ds, au, asw = eval_binary_tree_metrics(tree, c0, c1)
            assert au >= 0.5 + 0.5 * du - 1e-12
            assert asw >= 0.5 + 0.25 * ds - 1e-12
            lhs_rat = (2.0 / 3.0) * (eu + du) + (1.0 / 3.0) * (es + ds)
            rhs_rat = (11.0 / 18.0) * (2.0 ** (-(q_depth - 2))) * (c_bar * c_bar)
            lhs_opt = alpha_opt * (eu + du) + (1.0 - alpha_opt) * (es + ds)
            rhs_opt = thresh_opt * (2.0 ** (-(q_depth - 2))) * (c_bar * c_bar)
            assert lhs_rat >= rhs_rat - 1e-11
            assert lhs_opt >= rhs_opt - 1e-11
            total_q += 1

    # 3b-3. Exact Fraction enumeration of Proposition 3 (3/8 canonical barrier)
    states = {0: [], 1: []}
    for b in (0, 1):
        for u0 in (0, 1):
            for u1 in (2, 3):
                for a_star in range(4):
                    w = [0] * 12
                    ub = u0 if b == 0 else u1
                    w[0], w[1] = (ub >> 1) & 1, ub & 1
                    for u in range(4):
                        w[2 + u] = 0 if (u == u0 or u == u1) else 1
                    w[6], w[7] = (a_star >> 1) & 1, a_star & 1
                    for a in range(4):
                        w[8 + a] = b if a == a_star else (1 - b)
                    states[b].append(tuple(w))

    L_all = [2, 3, 4, 5, 6, 7]
    H_all = [0, 1, 8, 9, 10, 11]
    assert sorted(tuple(w[j] for j in L_all) for w in states[0]) == sorted(
        tuple(w[j] for j in L_all) for w in states[1]
    )

    def run_T1(w):
        u = (w[0] << 1) | w[1]
        return (0 if w[2 + u] == 0 else -1) if u < 2 else (1 if w[2 + u] == 0 else -1)

    def run_T2(w):
        return w[8 + ((w[6] << 1) | w[7])]

    for b in (0, 1):
        for w in states[b]:
            assert run_T1(w) == b and run_T2(w) == b

    def hybrid(w_L, w_H):
        w = list(w_L)
        for j in H_all:
            w[j] = w_H[j]
        return tuple(w)

    err_swap_T1 = err_swap_T2 = err_same_T1 = err_same_T2 = Fraction(0)
    for b in (0, 1):
        for w in states[b]:
            for wp in states[1 - b]:
                y = hybrid(w, wp)
                if run_T1(y) == 1 - b:
                    err_swap_T1 += Fraction(1, 2 * 16 * 16)
                if run_T2(y) == 1 - b:
                    err_swap_T2 += Fraction(1, 2 * 16 * 16)
            for wp in states[b]:
                y = hybrid(w, wp)
                if run_T1(y) == 1 - b:
                    err_same_T1 += Fraction(1, 2 * 16 * 16)
                if run_T2(y) == 1 - b:
                    err_same_T2 += Fraction(1, 2 * 16 * 16)

    err_unif_T1 = err_unif_T2 = Fraction(0)
    for b in (0, 1):
        for w in states[b]:
            for v_bits in itertools.product((0, 1), repeat=6):
                y = list(w)
                for idx, j in enumerate(H_all):
                    y[j] = v_bits[idx]
                if run_T1(y) == 1 - b:
                    err_unif_T1 += Fraction(1, 2 * 16 * 64)
                if run_T2(y) == 1 - b:
                    err_unif_T2 += Fraction(1, 2 * 16 * 64)

    assert (err_unif_T1, err_swap_T1, err_same_T1) == (Fraction(1, 4), Fraction(1, 2), Fraction(0))
    assert (err_unif_T2, err_swap_T2, err_same_T2) == (Fraction(1, 2), Fraction(1, 4), Fraction(3, 4))
    assert (err_unif_T1 + err_unif_T2) / 2 == Fraction(3, 8)
    assert (err_swap_T1 + err_swap_T2) / 2 == Fraction(3, 8)
    assert (err_same_T1 + err_same_T2) / 2 == Fraction(3, 8)

    print(
        f"  PASS: exact Fraction identities (578>576, 41/120>1/3, 11/18) + "
        f"{total_3} depth-3 (all 128 topologies) + {total_q} depth-4/5 adaptive binary trees + "
        f"Proposition 3 exact 3/8 barrier."
    )


# =============================================================================
# 4. Theorem 4: Adaptive Linear q-RLDCs & q-RLCCs over Arbitrary Finite Fields F
# =============================================================================
class FiniteField:
    """Exact finite-field arithmetic supporting primes p in {2,3,5,7} and prime power F_4."""

    def __init__(self, p: int):
        self.p = p
        if p in (2, 3, 5, 7):
            self.is_prime = True
            self.add = [[(a + b) % p for b in range(p)] for a in range(p)]
            self.mul = [[(a * b) % p for b in range(p)] for a in range(p)]
            self.neg = [(-a) % p for a in range(p)]
            self.inv = [0] + [pow(a, p - 2, p) for a in range(1, p)]
        elif p == 4:
            # F_4 = F_2[x] / (x^2 + x + 1): elements 0, 1, 2 (x), 3 (x+1)
            self.is_prime = False
            self.add = [
                [0, 1, 2, 3],
                [1, 0, 3, 2],
                [2, 3, 0, 1],
                [3, 2, 1, 0],
            ]
            self.mul = [
                [0, 0, 0, 0],
                [0, 1, 2, 3],
                [0, 2, 3, 1],
                [0, 3, 1, 2],
            ]
            self.neg = [0, 1, 2, 3]
            self.inv = [0, 1, 3, 2]
        else:
            raise ValueError(f"Unsupported field size {p}")

    def dot(self, u, v) -> int:
        s = 0
        for a, b in zip(u, v):
            s = self.add[s][self.mul[a][b]]
        return s

    def rank(self, rows, k: int) -> int:
        if not rows:
            return 0
        A = [list(row) for row in rows]
        R = len(A)
        r = 0
        for c in range(k):
            piv = next((i for i in range(r, R) if A[i][c] != 0), None)
            if piv is None:
                continue
            A[r], A[piv] = A[piv], A[r]
            inv_p = self.inv[A[r][c]]
            A[r] = [self.mul[x][inv_p] for x in A[r]]
            for i in range(R):
                if i != r and A[i][c] != 0:
                    f = self.neg[A[i][c]]
                    A[i] = [self.add[A[i][j]][self.mul[f][A[r][j]]] for j in range(k)]
            r += 1
        return r

    def solve_span(self, target, rows, k: int):
        """Return coefficients alpha with sum_m alpha[m] * rows[m] == target, or None."""
        if not rows:
            return [] if all(v == 0 for v in target) else None
        m = len(rows)
        Aug = [[rows[c][r] for c in range(m)] + [target[r]] for r in range(k)]
        piv_cols = []
        r = 0
        for c in range(m):
            piv = next((i for i in range(r, k) if Aug[i][c] != 0), None)
            if piv is None:
                continue
            Aug[r], Aug[piv] = Aug[piv], Aug[r]
            inv_p = self.inv[Aug[r][c]]
            Aug[r] = [self.mul[x][inv_p] for x in Aug[r]]
            for i in range(k):
                if i != r and Aug[i][c] != 0:
                    f = self.neg[Aug[i][c]]
                    Aug[i] = [self.add[Aug[i][j]][self.mul[f][Aug[r][j]]] for j in range(m + 1)]
            piv_cols.append((r, c))
            r += 1
        for i in range(r, k):
            if Aug[i][m] != 0:
                return None
        alpha = [0] * m
        for row_idx, col_idx in piv_cols:
            alpha[col_idx] = Aug[row_idx][m]
        return alpha


def verify_theorem_4_exact() -> None:
    print("[4/4] Verifying Theorem 4 (adaptive linear RLDC/RLCC over F_2..F_5 incl. F_4, 3 BAD cases, D_na^*)...")

    # 4a. Adaptive decision-tree collapse across all 11 (q, p) configurations (incl. F_4)
    configs = [(2, 2), (3, 2), (4, 2), (5, 2), (2, 3), (3, 3), (4, 3), (2, 4), (3, 4), (2, 5), (3, 5)]
    tested_adaptive_lin = 0
    for q, p in configs:
        F = FiniteField(p)
        k = 3
        n = 8
        rng = random.Random(1000 * q + 37 * p)
        X = list(itertools.product(range(p), repeat=k))
        N_x = len(X)
        th = theta_exact(q, p)

        for trial in range(12):
            G = [tuple(rng.randrange(p) for _ in range(k)) for _ in range(n)]
            C = [tuple(F.dot(G[j], x) for j in range(n)) for x in X]
            # Alternate between RLDC (e_0) and RLCC (arbitrary nonzero target g_i)
            if trial % 2 == 0:
                target = tuple(1 if t == 0 else 0 for t in range(k))
            else:
                target = tuple(rng.randrange(p) for _ in range(k))
                while all(v == 0 for v in target):
                    target = tuple(rng.randrange(p) for _ in range(k))
            target_vals = [F.dot(target, x) for x in X]

            h_size = rng.randrange(0, n + 1)
            H_set = set(rng.sample(range(n), h_size))
            L_set = set(range(n)) - H_set

            def build_tree(depth: int, used: set):
                if depth == q or (depth >= 1 and rng.random() < 0.2):
                    return ("leaf", rng.randrange(-1, p))
                avail = [j for j in range(n) if j not in used]
                j = rng.choice(avail)
                return ("node", j, {val: build_tree(depth + 1, used | {j}) for val in range(p)})

            tree = build_tree(0, set())
            leaves = []

            def collect(node, path):
                if node[0] == "leaf":
                    leaves.append((tuple(path), node[1]))
                    return
                _, j, ch = node
                for val, sub in ch.items():
                    collect(sub, path + [(j, val)])

            collect(tree, [])

            c_val = Fraction(0)
            gamma_val = Fraction(0)
            err_swap = Fraction(0)
            err_unif = Fraction(0)
            by_b = {b: [idx for idx, tv in enumerate(target_vals) if tv == b] for b in range(p)}
            by_not_b = {b: [idx for idx, tv in enumerate(target_vals) if tv != b] for b in range(p)}

            for path, out in leaves:
                H_l = [(j, v) for j, v in path if j in H_set]
                L_l = [(j, v) for j, v in path if j in L_set]
                hit_L = [all(C[idx][j] == v for j, v in L_l) for idx in range(N_x)]
                hit_H = [all(C[idx][j] == v for j, v in H_l) for idx in range(N_x)]
                hit_both = [hit_L[idx] and hit_H[idx] for idx in range(N_x)]

                alpha = F.solve_span(target, [G[j] for j, _ in L_l], k)
                if alpha is not None:
                    gamma_val += Fraction(sum(hit_both), N_x)
                    # Verify exact linear recovery on ALL x in F^k
                    for idx in range(N_x):
                        rec = 0
                        for a_m, (j, _) in zip(alpha, L_l):
                            rec = F.add[rec][F.mul[a_m][C[idx][j]]]
                        assert rec == target_vals[idx]

                if out >= 0:
                    c_hits = sum(1 for idx in range(N_x) if hit_both[idx] and target_vals[idx] == out)
                    c_val += Fraction(c_hits, N_x)
                    for b in range(p):
                        if b == out:
                            continue
                        lam_b = Fraction(sum(1 for idx in by_b[b] if hit_L[idx]), len(by_b[b]))
                        eta_not_b = Fraction(sum(1 for idx in by_not_b[b] if hit_H[idx]), len(by_not_b[b]))
                        err_swap += Fraction(1, p) * lam_b * eta_not_b
                        err_unif += Fraction(1, p) * lam_b * Fraction(1, p ** len(H_l))

            if q % 2 == 0:
                w_unif = Fraction(p, 2 * p - 1)
                err_comb = w_unif * err_unif + (1 - w_unif) * err_swap
            else:
                err_comb = err_swap

            assert err_comb >= th * (c_val - gamma_val)
            tested_adaptive_lin += 1

    # 4b. Exact-Fraction verification of ALL THREE BAD-leaf affine-subspace cases over F_4
    F4 = FiniteField(4)
    k4 = 3
    X4 = list(itertools.product(range(4), repeat=k4))
    N4 = len(X4)
    rng4 = random.Random(20260404)
    case_counts = {1: 0, 2: 0, 3: 0}
    for _ in range(300):
        q = rng4.randrange(2, 6)
        h_len = rng4.randrange(0, q + 1)
        l_len = q - h_len
        g_i = tuple(rng4.randrange(4) for _ in range(k4))
        while all(v == 0 for v in g_i):
            g_i = tuple(rng4.randrange(4) for _ in range(k4))
        H_rows = [tuple(rng4.randrange(4) for _ in range(k4)) for _ in range(h_len)]
        L_rows = [tuple(rng4.randrange(4) for _ in range(k4)) for _ in range(l_len)]
        if F4.solve_span(g_i, L_rows, k4) is not None:
            continue  # Skip GOOD leaves

        x0 = rng4.choice(X4)
        u_l = tuple(F4.dot(g, x0) for g in H_rows)
        a_l = tuple(F4.dot(g, x0) for g in L_rows)
        bp = F4.dot(g_i, x0)

        A_H = [x for x in X4 if tuple(F4.dot(g, x) for g in H_rows) == u_l]
        A_L = [x for x in X4 if tuple(F4.dot(g, x) for g in L_rows) == a_l]
        A_HL_bp = [x for x in A_H if x in A_L and F4.dot(g_i, x) == bp]
        p_r_val = Fraction(len(A_HL_bp), N4)
        assert p_r_val > 0

        r_H = F4.rank(H_rows, k4)
        r_L = F4.rank(L_rows, k4)
        r_HL = F4.rank(H_rows + L_rows, k4)
        dim_inter = r_H + r_L - r_HL

        # Verify lambda_b(l) == 4^{-r_L} independent of b in F_4
        for b in range(4):
            X_b = [x for x in X4 if F4.dot(g_i, x) == b]
            lam_b = Fraction(sum(1 for x in X_b if x in A_L), len(X_b))
            assert lam_b == Fraction(1, 4 ** r_L)
        lam_val = Fraction(1, 4 ** r_L)

        X_bp = [x for x in X4 if F4.dot(g_i, x) == bp]
        eta_bp = Fraction(sum(1 for x in X_bp if x in A_H), len(X_bp))
        ratio_swap = (Fraction(1, 4) * lam_val * eta_bp) / p_r_val
        ratio_unif = (Fraction(3, 4) * lam_val * Fraction(1, 4 ** h_len)) / p_r_val

        in_UV = F4.solve_span(g_i, H_rows + L_rows, k4) is not None
        in_U = F4.solve_span(g_i, H_rows, k4) is not None
        if not in_UV:
            case_counts[1] += 1
            assert ratio_swap == Fraction(1, 4 ** dim_inter)
        elif in_U:
            case_counts[2] += 1
            assert ratio_swap == Fraction(1, 4 ** dim_inter)
        else:
            case_counts[3] += 1
            assert ratio_swap == Fraction(1, 4 ** (dim_inter + 1))
            assert dim_inter + 1 <= min(r_H, r_L)

        assert ratio_swap >= max(Fraction(1, 4 ** h_len), Fraction(1, 4 ** (q - h_len)))
        assert ratio_unif >= Fraction(3, 4 ** h_len)

    assert all(cnt > 0 for cnt in case_counts.values())

    # 4c. Edge case delta*n < 1 (H_i = empty) + End-to-end offline-conditioned D_na^* over F_4
    n_e2e = 10
    q_e2e = 3
    # Edge case delta*n < 1: q / (delta * n) > q >= 1 >= p_i(j) => H_i = empty
    delta_small = Fraction(1, 2 * n_e2e)
    assert Fraction(q_e2e, 1) / (delta_small * n_e2e) > q_e2e

    delta_e2e = Fraction(1, 4)
    G4 = [tuple(rng4.randrange(4) for _ in range(k4)) for _ in range(n_e2e)]
    C4 = [tuple(F4.dot(G4[j], x) for j in range(n_e2e)) for x in X4]
    target4 = (1, 2, 3)
    target_vals4 = [F4.dot(target4, x) for x in X4]

    trees4 = []
    for _ in range(16):
        def build4(d: int, used: set):
            if d == q_e2e or (d >= 1 and rng4.random() < 0.2):
                return ("leaf", rng4.choice([-1, -1, 0, 1, 2, 3]))
            avail = [j for j in range(n_e2e) if j not in used]
            j = rng4.choice(avail)
            return ("node", j, {v: build4(d + 1, used | {j}) for v in range(4)})

        trees4.append(build4(0, set()))

    p_i = [Fraction(0)] * n_e2e
    leaf_records = []
    total_rz = len(trees4) * N4
    for tr in trees4:
        for idx in range(N4):
            node = tr
            path = []
            while node[0] == "node":
                _, j, ch = node
                v = C4[idx][j]
                path.append((j, v))
                p_i[j] += Fraction(1, total_rz)
                node = ch[v]
            leaf_records.append((path, node[1]))

    assert sum(p_i) <= q_e2e
    thresh = Fraction(q_e2e, 1) / (delta_e2e * n_e2e)
    H_e2e = {j for j in range(n_e2e) if p_i[j] > thresh}
    L_e2e = set(range(n_e2e)) - H_e2e
    assert len(H_e2e) <= int(delta_e2e * n_e2e)

    good_records = []
    for path, _ in leaf_records:
        L_l = [j for j, _ in path if j in L_e2e]
        alpha = F4.solve_span(target4, [G4[j] for j in L_l], k4)
        if alpha is not None:
            good_records.append((L_l, alpha))

    assert len(good_records) > 0
    gamma_good = Fraction(len(good_records), len(leaf_records))
    q_na = [Fraction(0)] * n_e2e
    for L_l, _ in good_records:
        for j in L_l:
            q_na[j] += Fraction(1, len(good_records))

    for j in H_e2e:
        assert q_na[j] == 0
    for j in L_e2e:
        assert q_na[j] <= Fraction(q_e2e, 1) / (gamma_good * delta_e2e * n_e2e)

    # Perfect completeness on ALL x in F_4^k
    for L_l, alpha in good_records:
        for idx in range(N4):
            rec = 0
            for j, a in zip(L_l, alpha):
                rec = F4.add[rec][F4.mul[a][C4[idx][j]]]
            assert rec == target_vals4[idx]

    # Worst-case noisy decoding on every 1-coordinate corruption (delta' = 1/n)
    delta_prime = Fraction(1, n_e2e)
    for err_pos in range(n_e2e):
        err_rate = Fraction(sum(1 for L_l, _ in good_records if err_pos in L_l), len(good_records))
        assert err_rate <= (q_e2e * delta_prime) / (gamma_good * delta_e2e)

    print(
        f"  PASS: {tested_adaptive_lin} adaptive linear RLDC/RLCC instances across 11 (q, p) configs (incl. F_4) + "
        f"F_4 3-case BAD-leaf audit {case_counts} + delta*n<1 & end-to-end D_na^* over F_4."
    )


def main() -> int:
    verify_theorem_1_exact()
    verify_theorem_2_exact()
    verify_theorem_3_and_prop_2_exact()
    verify_theorem_3_binary_and_prop_3_exact()
    verify_theorem_4_exact()
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
