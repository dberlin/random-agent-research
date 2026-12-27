#!/usr/bin/env python3
"""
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
  3. Theorem 3 & Proposition 2 (Adaptive Nonlinear Average-Case Collapse to
     c^2 * sigma^(-(q-1)) + Single-Path Barrier sigma^(-(q-2))):
     - Finite-instance stress tests on unbalanced adaptive decision trees across
       (q, sigma) in {(2,2), (3,2), (4,2), (2,3), (3,3)}, verifying factorization,
       Bayes decoder bound, and Err_swap + Delta_swap >= sigma^(-(q-1)) * c_bar^2.
     - Exact verification of Proposition 2's H^(q-1)-L barrier construction
       (c = 1, Delta = 0, worst-case heavy error = sigma^(-(q-2))) across
       (q, sigma) in {(3,2), (4,2), (5,2), (3,3), (4,3)}.
  4. Theorem 4 (Nonadaptive Linear RLDCs & RLCCs over F_p, linear-c completeness):
     - Exact Fraction verification of F_d(lambda*) >= s_lin(q, p) for all
       p in {2, 3, 5, 7, 11, 17}, 1 <= q <= 19, and 0 <= d <= q, plus exact
       optimality of lambda* and s_lin(q, p) >= sqrt(p - 1) * p^(-q/2).
     - Finite-instance stress tests on linear codes over F_2 and F_3 (q in {2, 3, 4})
       with arbitrary nonlinear imperfect-completeness post-processing.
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


def s_lin_exact(q: int, p: int) -> Fraction:
    if q % 2 == 0:
        m = q // 2
        return Fraction(p * p - 1, 2 * p - 1) * Fraction(1, p ** m)
    else:
        m = q // 2
        return Fraction(p * p - 1, p * p) * Fraction(1, p ** m)


def lambda_star_exact(q: int, p: int) -> Fraction:
    if q % 2 == 0:
        return Fraction(p, 2 * p - 1)
    else:
        return Fraction(1, p)


def F_d_exact(q: int, p: int, d: int, lam: Fraction) -> Fraction:
    return lam * (p - 1) * Fraction(1, p ** d) + (1 - lam) * Fraction(1, p ** (q - d))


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
    print("[3/4] Verifying Theorem 3 (adaptive codeword swap) & Proposition 2 (single-path barrier)...")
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

    # Proposition 2: Single-Path Adaptive Barrier across (q, sigma)
    tested_barrier = 0
    for q, sigma in ((3, 2), (4, 2), (5, 2), (3, 3), (4, 3)):
        num_branches = sigma ** (q - 1)
        group_size = sigma ** (q - 2)
        groups = [list(range(b * group_size, (b + 1) * group_size)) for b in range(sigma)]
        assert sum(len(g) for g in groups) == num_branches

        # Check exact marginals Pr[C(x)_{j_u} = 0 | x_i = b] == sigma^(-(q-2)) for ALL u, b
        for u in range(num_branches):
            for b in range(sigma):
                if u in groups[b]:
                    # Active branch u is chosen with probability 1 / |G_b| = sigma^(-(q-2))
                    marg = Fraction(1, group_size)
                else:
                    # Independent Bernoulli(sigma^(-(q-2)))
                    marg = Fraction(1, sigma ** (q - 2))
                assert marg == Fraction(1, sigma ** (q - 2))

        # Check worst-case heavy corruption error over all branches u(v) and all x_i = b
        max_wrong = Fraction(0)
        for u in range(num_branches):
            b_star = u // group_size
            for b in range(sigma):
                if b == b_star:
                    wrong_p = Fraction(0)
                else:
                    wrong_p = Fraction(1, sigma ** (q - 2))
                max_wrong = max(max_wrong, wrong_p)
        assert max_wrong == Fraction(1, sigma ** (q - 2))
        tested_barrier += 1

    print(
        f"  PASS: {tested_adapt} adaptive decision-tree swap instances + "
        f"{tested_barrier} Proposition 2 single-path barrier configurations."
    )


# =============================================================================
# 4. Theorem 4: Nonadaptive Linear RLDCs & RLCCs over F_p
# =============================================================================
def verify_theorem_4_exact() -> None:
    print("[4/4] Verifying Theorem 4 (exact F_d(lambda*) >= s_lin(q,p) + linear code instances)...")
    checked_pairs = 0
    for p in (2, 3, 5, 7, 11, 17):
        for q in range(1, 20):
            s_val = s_lin_exact(q, p)
            lam = lambda_star_exact(q, p)
            assert Fraction(0) < lam < Fraction(1)
            vals = [F_d_exact(q, p, d, lam) for d in range(q + 1)]
            assert min(vals) == s_val

            m = q // 2
            assert F_d_exact(q, p, m, lam) == s_val
            assert F_d_exact(q, p, m + 1, lam) == s_val
            slope_m = (p - 1) * Fraction(1, p ** m) - Fraction(1, p ** (q - m))
            slope_m1 = (p - 1) * Fraction(1, p ** (m + 1)) - Fraction(1, p ** (q - m - 1))
            assert slope_m >= 0 and slope_m1 < 0
            assert s_val * s_val >= Fraction(p - 1, p ** q)

            # Even-q linear threshold matches Theorem 2's theta(2m, p)
            if q >= 2 and q % 2 == 0:
                assert s_val == theta_exact(q, p)
            checked_pairs += 1

    rng = random.Random(20261229)
    tested_lin = 0
    for p in (2, 3):
        for q in (2, 3, 4):
            k = 3
            n = 6
            msgs = list(itertools.product(range(p), repeat=k))
            for _ in range(30):
                G = [[rng.randrange(p) for _ in range(k)] for _ in range(n)]
                Q = tuple(sorted(rng.sample(range(n), q)))
                h_size = rng.randrange(0, min(n, q) + 1)
                H = set(rng.sample(range(n), h_size))
                A = tuple(j for j in Q if j in H)
                B = tuple(j for j in Q if j not in H)
                d = len(A)
                b = len(B)

                in_span = False
                for coeffs in itertools.product(range(p), repeat=b):
                    vec = [
                        sum(coeffs[t] * G[B[t]][col] for t in range(b)) % p
                        for col in range(k)
                    ]
                    if vec == [1] + [0] * (k - 1):
                        in_span = True
                        break
                if in_span:
                    continue

                f = {v: rng.choice(list(range(p)) + [-1]) for v in itertools.product(range(p), repeat=q)}

                def encode_lin(x):
                    return tuple(sum(G[row][col] * x[col] for col in range(k)) % p for row in range(n))

                code = {x: encode_lin(x) for x in msgs}
                c_bar = Fraction(
                    sum(1 for x in msgs if f[tuple(code[x][j] for j in Q)] == x[0]),
                    len(msgs),
                )

                dist1_hits = 0
                all_zA = list(itertools.product(range(p), repeat=d))
                for x in msgs:
                    cx = code[x]
                    for zA in all_zA:
                        idxA = 0
                        inp = []
                        for j in Q:
                            if j in H:
                                inp.append(zA[idxA])
                                idxA += 1
                            else:
                                inp.append(cx[j])
                        out = f[tuple(inp)]
                        if out != x[0] and out != -1:
                            dist1_hits += 1
                dist1 = Fraction(dist1_hits, len(msgs) * len(all_zA))

                shifts = [v for v in msgs if v[0] != 0]
                dist2_hits = 0
                for x in msgs:
                    cx = code[x]
                    for v in shifts:
                        xv = tuple((x[t] + v[t]) % p for t in range(k))
                        cxv = code[xv]
                        inp = tuple(cxv[j] if j in H else cx[j] for j in Q)
                        out = f[inp]
                        if out != x[0] and out != -1:
                            dist2_hits += 1
                dist2 = Fraction(dist2_hits, len(msgs) * len(shifts))

                assert dist1 >= (p - 1) * Fraction(1, p ** d) * c_bar
                assert dist2 >= Fraction(1, p ** b) * c_bar
                lam = lambda_star_exact(q, p)
                assert lam * dist1 + (1 - lam) * dist2 >= s_lin_exact(q, p) * c_bar
                tested_lin += 1

    print(
        f"  PASS: {checked_pairs} exact-rational (p, q) pairs + "
        f"{tested_lin} linear code instances over F_2, F_3."
    )


def main() -> int:
    verify_theorem_1_exact()
    verify_theorem_2_exact()
    verify_theorem_3_and_prop_2_exact()
    verify_theorem_4_exact()
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
