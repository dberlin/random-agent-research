#!/usr/bin/env python3
"""
Standalone exact-rational and finite-instance computational verification suite for:
  "Adaptive and Quadratic-Exponent Soundness Thresholds for
   RLDC-to-LDC and RLCC-to-LCC Collapses"

Verifies:
  1. Theorem 1 (Adaptive Nonlinear RLDCs & RLCCs, arbitrary c in (0, 1]):
     - Exact Fraction identities for strict-plurality margin gamma_0,
       distinguishing margin eta_0, factor-of-2 vs factor-of-1 TV coupling loss,
       and delta*n < 1 edge case (even when c <= 1/sigma).
     - Finite-instance stress tests on adaptive decision-tree RLDCs (including
       zero-query paths P_r(c*) = empty) over binary and ternary alphabets.
  2. Theorem 2 (Quadratic-Exponent Collapse for Nonlinear Binary Nonadaptive RLDCs):
     - Exact Fraction pointwise verification of the direct Distribution 1 bound
       w0*I1 + w1*I0 >= p0 + p1 - |w0 - w1| and Distribution 2 bound
       t(u)^2 <= 2*(w0*p1 + w1*p0).
     - Finite-instance stress tests on nonlinear binary codes (q in {2, 3, 4})
       with imperfect completeness, verifying Dist 1, Dist 2, and combined bounds.
     - End-to-end verification of the Katz-Trevisan greedy matching extraction,
       Fourier expansion, sign alignment, and dummy-(+1) padding reduction to a
       q-uniform Normal LDC (AGKM STOC 2023 Definition 2.3).
  3. Theorem 3 (Nonadaptive Linear RLDCs & RLCCs over F_p):
     - Exact Fraction verification of F_d(lambda*) >= s_lin(q, p) for all
       p in {2, 3, 5, 7, 11, 17}, 1 <= q <= 19, and 0 <= d <= q, plus exact
       optimality of lambda* and identity s_lin(q, 2) = min_d (2^-d + 2^-(q-d))/2.
     - Finite-instance stress tests on linear codes over F_2 and F_3 (q in {2, 3, 4})
       with arbitrary nonlinear imperfect-completeness post-processing.
"""

from fractions import Fraction
import itertools
import math
import random
import sys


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
# 1. Theorem 1: Adaptive Nonlinear RLDCs & RLCCs
# =============================================================================
def verify_theorem_1_exact() -> None:
    print("[1/3] Verifying Theorem 1 (exact rational identities + adaptive instances)...")
    checked_algebra = 0
    for sigma in (2, 3, 4, 5):
        for q in (1, 2, 3, 4, 5):
            M = sum(sigma ** d for d in range(q))
            assert M == (sigma ** q - 1) // (sigma - 1)
            for c in (Fraction(1), Fraction(3, 4), Fraction(1, 2), Fraction(1, 5)):
                s_plur = c * sigma / Fraction(sigma ** q + sigma - 1)
                s_dist = c * sigma * (sigma - 1) / Fraction(sigma ** q + (sigma - 1) ** 2)
                assert s_dist >= s_plur  # equality iff sigma = 2
                if sigma == 2:
                    assert s_dist == s_plur
                else:
                    assert s_dist > s_plur

                # Test a strict-plurality soundness s < s_plur
                s = s_plur * Fraction(4, 5)
                gamma0 = c * Fraction(1, sigma ** (q - 1)) - s * (1 + Fraction(sigma - 1, sigma ** q))
                gamma0_closed = (c * sigma - s * (sigma ** q + sigma - 1)) / Fraction(sigma ** q)
                assert gamma0 == gamma0_closed and gamma0 > 0

                # Test a distinguishing soundness s2 < s_dist
                s2 = s_dist * Fraction(4, 5)
                eta0 = (
                    (sigma - 1) * (c * Fraction(1, sigma ** (q - 1)) - s2 * Fraction(sigma - 1, sigma ** q))
                    - s2
                ) / Fraction(sigma)
                eta0_closed = (c * sigma * (sigma - 1) - s2 * (sigma ** q + (sigma - 1) ** 2)) / Fraction(
                    sigma ** (q + 1)
                )
                assert eta0 == eta0_closed and eta0 > 0

                # Check factor-of-2 TV coupling loss for strict plurality vs factor-of-1 for distinguishing
                delta = Fraction(1, 10)
                delta_p_plur = (gamma0 / Fraction(4 * M)) * delta
                rho_plur = M * delta_p_plur / delta
                assert gamma0 - 2 * rho_plur == gamma0 / 2

                delta_p_dist = (eta0 / Fraction(2 * M)) * delta
                rho_dist = M * delta_p_dist / delta
                assert eta0 - rho_dist == eta0 / 2

                # Check delta*n < 1 edge case (H_i = empty, y = C(x)):
                # Even when c <= 1/sigma, mapping bot -> Unif(Sigma) yields:
                #   Pr[x_i] - 1/sigma >= ((sigma - 1)*c - s2)/sigma >= eta0 > 0
                #   Pr[x_i] - max_{a!=x_i} Pr[a] >= c - s >= gamma0 > 0
                assert Fraction((sigma - 1) * c - s2, sigma) >= eta0
                assert (c - s) >= gamma0
                checked_algebra += 1

    # Finite adaptive decision-tree RLDC instance verification
    rng = random.Random(20261227)

    def make_tree(depth: int, n: int, sigma: int, used: set):
        # Allow occasional depth-0 leaves (including empty path P_r(c*) = empty)
        if depth == 0 or (len(used) == n) or rng.random() < 0.25:
            # Leaf in {0, ..., sigma-1} or -1 (bot)
            return ("leaf", rng.choice(list(range(sigma)) + [-1]))
        avail = [j for j in range(n) if j not in used]
        coord = rng.choice(avail)
        children = {}
        for val in range(sigma):
            children[val] = make_tree(depth - 1, n, sigma, used | {coord})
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
            # Random code C: Sigma^k -> Sigma^n
            msgs = list(itertools.product(range(sigma), repeat=k))
            for _ in range(15):
                code = {x: tuple(rng.randrange(sigma) for _ in range(n)) for x in msgs}
                # Build 12 adaptive trees for coordinate i = 0
                trees = [make_tree(q, n, sigma, set()) for _ in range(12)]
                # Force at least one depth-0 leaf tree to stress P_r(c*) = empty
                trees[0] = ("leaf", 0)
                num_trees = len(trees)
                M = (sigma ** q - 1) // (sigma - 1)
                for j_tree in trees:
                    nodes = set()
                    internal_nodes(j_tree, nodes)
                    assert len(nodes) <= M

                # Pick delta = 2/n so floor(delta*n) = 2
                delta_n = 2
                # Compute heavy set H_0 = {j : Pr[j in V(T_r)] >= M / delta_n}
                # Wait: M / delta_n may be > 1 for small n; also test an arbitrary H_0 of size <= delta_n
                # to exercise nontrivial H_0 (since Theorem 1's p_good/p_bad proof holds for ANY H_0 of size <= delta*n!)
                H0 = {0, 1}
                assert len(H0) <= delta_n

                # Compute exact completeness c and exact worst-case soundness s over Hamming balls of radius delta_n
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

                    # Check all y within Hamming distance <= delta_n of cstar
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

                # Verify Theorem 1's core bounds on every x in msgs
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
# 2. Theorem 2: Nonlinear Binary Nonadaptive RLDCs + Normal LDC Reduction
# =============================================================================
def verify_theorem_2_exact() -> None:
    print("[2/3] Verifying Theorem 2 (nonlinear binary RLDCs + KT/Fourier Normal LDC reduction)...")
    # 2a. Pointwise exact rational check of Dist 1 and Dist 2 inequalities
    vals = [Fraction(a, 10) for a in range(11)]
    checked_pts = 0
    for w0 in vals:
        for w1 in vals:
            for p0 in vals:
                if p0 > w0:
                    continue
                for p1 in vals:
                    if p1 > w1:
                        continue
                    for I0 in (0, 1):
                        if p0 > 0 and I0 == 0:
                            continue
                        for I1 in (0, 1):
                            if p1 > 0 and I1 == 0:
                                continue
                            # Direct Dist 1 inequality (P1 proof hygiene)
                            assert w0 * I1 + w1 * I0 >= p0 + p1 - abs(w0 - w1)
                            # Direct Dist 2 inequality
                            t = max(Fraction(0), p0 + p1 - abs(w0 - w1))
                            assert t * t <= 2 * (w0 * p1 + w1 * p0)
                            checked_pts += 1

    # Confirm the P1 counterexample to the false bound w0*N1 + w1*N0 >= 2*(w0*p1 + w1*p0)/w(u)
    w0_ce, w1_ce = Fraction(1, 10), Fraction(9, 10)
    p0_ce, p1_ce = Fraction(0), Fraction(9, 10)
    N0_ce, N1_ce = Fraction(0), Fraction(1)
    assert w0_ce * N1_ce + w1_ce * N0_ce == Fraction(1, 10)
    assert 2 * (w0_ce * p1_ce + w1_ce * p0_ce) / (w0_ce + w1_ce) == Fraction(18, 100)
    assert Fraction(1, 10) < Fraction(18, 100)  # Confirms why direct bound is essential

    # 2b. Finite-instance stress tests on nonlinear binary codes
    rng = random.Random(20261228)
    tested_nl = 0
    for q in (2, 3, 4):
        k = 4
        n = 6
        msgs = list(itertools.product((0, 1), repeat=k))
        for _ in range(40):
            code = {x: tuple(rng.randrange(2) for _ in range(n)) for x in msgs}
            # Pick a random query set Q of size q and heavy set H of size 0..q
            Q = tuple(sorted(rng.sample(range(n), q)))
            h_size = rng.randrange(0, min(n, q) + 1)
            H = set(rng.sample(range(n), h_size))
            A = tuple(j for j in Q if j in H)
            B = tuple(j for j in Q if j not in H)
            d = len(A)
            b = len(B)
            assert d + b == q
            # Random post-processing f: {0,1}^Q -> {0, 1, -1}
            f = {v: rng.choice((0, 1, -1)) for v in itertools.product((0, 1), repeat=q)}
            # Evaluate for i = 0
            # Map u -> w(u,0), w(u,1), p(u,0), p(u,1)
            w_cnt = {}
            p_cnt = {}
            N_cnt = {}  # number of w in {0,1}^A with f(u, w) == bit
            for u in itertools.product((0, 1), repeat=b):
                w_cnt[(u, 0)] = 0
                w_cnt[(u, 1)] = 0
                p_cnt[(u, 0)] = 0
                p_cnt[(u, 1)] = 0
                c0 = c1 = 0
                for zA in itertools.product((0, 1), repeat=d):
                    # Assemble input to f in order of Q
                    idxA = idxB = 0
                    inp = []
                    for j in Q:
                        if j in H:
                            inp.append(zA[idxA])
                            idxA += 1
                        else:
                            inp.append(u[idxB])
                            idxB += 1
                    out = f[tuple(inp)]
                    if out == 0:
                        c0 += 1
                    elif out == 1:
                        c1 += 1
                N_cnt[(u, 0)] = c0
                N_cnt[(u, 1)] = c1

            for x in msgs:
                cx = code[x]
                u = tuple(cx[j] for j in B)
                inp = tuple(cx[j] for j in Q)
                bit = x[0]
                w_cnt[(u, bit)] += 1
                if f[inp] == bit:
                    p_cnt[(u, bit)] += 1

            total_msgs = len(msgs)
            c_bar = Fraction(sum(p_cnt.values()), total_msgs)
            Delta = sum(
                abs(Fraction(w_cnt[(u, 0)], total_msgs) - Fraction(w_cnt[(u, 1)], total_msgs))
                for u in itertools.product((0, 1), repeat=b)
            )
            t_r = max(Fraction(0), c_bar - Delta)

            # Exact Dist 1: z ~ Unif({0,1}^A)
            dist1 = sum(
                Fraction(w_cnt[(u, 0)], total_msgs) * Fraction(N_cnt[(u, 1)], 2 ** d)
                + Fraction(w_cnt[(u, 1)], total_msgs) * Fraction(N_cnt[(u, 0)], 2 ** d)
                for u in itertools.product((0, 1), repeat=b)
            )
            # Exact Dist 2: x' ~ Unif({x' : x'_0 = 1 - x_0})
            dist2 = Fraction(0)
            half = total_msgs // 2
            for u in itertools.product((0, 1), repeat=b):
                # Lower bound from matching u on B and f(u, C(x')|_A) = 1 - x_0
                dist2 += (
                    Fraction(w_cnt[(u, 0)], total_msgs) * Fraction(p_cnt[(u, 1)], half)
                    + Fraction(w_cnt[(u, 1)], total_msgs) * Fraction(p_cnt[(u, 0)], half)
                )

            assert dist1 >= t_r * Fraction(1, 2 ** d)
            assert dist2 >= (t_r * t_r) * Fraction(1, 2 ** b)
            # Combined AM-GM check (squared to keep exact Fraction arithmetic):
            # dist1 * dist2 >= t_r^3 * 2^-q
            assert dist1 * dist2 >= (t_r ** 3) * Fraction(1, 2 ** q)
            # Combined t_r^2 check:
            assert Fraction(1, 2) * (dist1 + dist2) >= (t_r * t_r) * s_lin_exact(q, 2)
            tested_nl += 1

    # 2c. End-to-end Katz-Trevisan greedy matching + Fourier expansion + dummy-(+1) padding
    # Construct a concrete smooth average-case binary 3-LDC (Hadamard-style / Reed-Muller-like)
    # on k = 3 bits, n = 24 coordinates (3 copies of 8-bit Walsh-Hadamard encoding)
    k = 3
    msgs_pm = list(itertools.product((-1, 1), repeat=k))
    # Build n = 24 coordinates: 3 copies of all 8 linear parities over {-1, 1}^3
    masks = [m for m in itertools.product((0, 1), repeat=k)]  # 8 masks
    n = 3 * len(masks)

    def encode_pm(x):
        out = []
        for _ in range(3):
            for idx_m, mask in enumerate(masks):
                val = 1
                for xi, mi in zip(x, mask):
                    if mi:
                        val *= xi
                # Flip sign of odd-parity-index coordinates so some parities have negative sign
                if sum(mask) % 2 == 1 and mask[1] == 1:
                    val = -val
                out.append(val)
        return tuple(out)

    code_pm = {x: encode_pm(x) for x in msgs_pm}
    q = 3
    # For each i in {0, 1, 2}, build a smooth nonadaptive 3-query decoder distribution
    # using nonlinear post-processing g_r(a, b, c) = a * b (ignoring c) or majority-perturbed
    delta_sm = Fraction(1, 1)  # Pr[j in B_r] <= q / n
    Delta0 = Fraction(1, 2)
    n_padded = (q + 1) * n
    normal_matchings = {}
    signs_by_i = {}

    for i in range(k):
        # Build 24 3-tuples covering every coordinate evenly (each coordinate appears 3 times -> Pr = 3/24 = q/n)
        # Specifically, for each copy c_idx in {0,1,2}, pair mask m with m xor e_i and a third mask
        ei = tuple(1 if t == i else 0 for t in range(k))
        queries = []
        for c_idx in range(3):
            base = c_idx * 8
            # Pair masks into 4 disjoint pairs {m, m^ei}, then take 3-tuples with a helper from another pair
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
                # True sign of C(x)_{u1} * C(x)_{u2} * x_i
                true_corr = sum(x[i] * code_pm[x][u1] * code_pm[x][u2] for x in msgs_pm)
                sgn = 1 if true_corr >= 0 else -1
                for h_slot in (0, 1):
                    helper = pairs[(p_idx + 1) % len(pairs)][h_slot]
                    B = (u1, u2, helper)
                    # Nonlinear Boolean decoder on {-1, 1}^3 that correlates positively with x_i
                    # (specifically: sgn * z[0] * z[1] flipped on one of 8 inputs -> correlation 3/4 >= Delta0)
                    g = {z: (sgn * z[0] * z[1]) for z in itertools.product((-1, 1), repeat=3)}
                    g[(1, 1, 1)] = -g[(1, 1, 1)]
                    queries.append((B, g))

        # Check smoothness: Pr_r[j in B_r] <= q / (delta_sm * n)
        for j in range(n):
            freq = Fraction(sum(1 for B, _ in queries if j in B), len(queries))
            assert freq <= Fraction(q, n) / delta_sm

        # Step 1: Filter to R_i = {r : E_x[x_i * g_r(C(x)|_B)] >= Delta0 / 2}
        R_i = []
        for B, g in queries:
            corr = Fraction(
                sum(x[i] * g[tuple(code_pm[x][j] for j in B)] for x in msgs_pm),
                len(msgs_pm),
            )
            if corr >= Delta0 / 2:
                R_i.append((B, g, corr))
        assert Fraction(len(R_i), len(queries)) >= Delta0 / 2

        # Greedy matching extraction
        M_i = []
        used = set()
        for B, g, corr in R_i:
            if not (set(B) & used):
                M_i.append((B, g))
                used.update(B)
        assert len(M_i) >= (Delta0 * delta_sm / Fraction(2 * q * q)) * n

        # Step 2: Fourier expansion on each (B, g) in M_i
        extracted = []
        for B, g in M_i:
            best = None
            for r_len in range(1, len(B) + 1):
                for sub_idx in itertools.combinations(range(len(B)), r_len):
                    # Compute exact E_x[x_i * prod_{v in S} C(x)_v]
                    S = tuple(B[t] for t in sub_idx)
                    val = Fraction(
                        sum(
                            x[i] * math.prod(code_pm[x][v] for v in S)
                            for x in msgs_pm
                        ),
                        len(msgs_pm),
                    )
                    if best is None or abs(val) > abs(best[1]):
                        best = (S, val)
            S_best, corr_best = best
            sgn_best = 1 if corr_best >= 0 else -1
            # Verify Fourier bound: |corr_best| >= Delta0 / (2 * 2^(q/2))
            assert float(abs(corr_best)) >= float(Delta0) / (2.0 * (2.0 ** (q / 2.0))) - 1e-12
            extracted.append((S_best, sgn_best, corr_best))

        # Majority sign alignment
        pos = [e for e in extracted if e[1] == 1]
        neg = [e for e in extracted if e[1] == -1]
        kept, maj_sgn = (pos, 1) if len(pos) >= len(neg) else (neg, -1)
        signs_by_i[i] = maj_sgn

        # Pad each S in kept to exact size q using fresh dummy-(+1) coordinates in [n, n_padded)
        next_dummy = n
        H_i = []
        for S, _, _ in kept:
            pad_len = q - len(S)
            e = S + tuple(range(next_dummy, next_dummy + pad_len))
            next_dummy += pad_len
            assert len(e) == q
            H_i.append(e)
        assert next_dummy <= n_padded
        # Verify pairwise disjointness and matching size bound
        flat = [v for e in H_i for v in e]
        assert len(flat) == len(set(flat))
        assert len(H_i) >= (Delta0 * delta_sm / Fraction(4 * q * q * (q + 1))) * n_padded
        normal_matchings[i] = H_i

    # Verify Normal LDC correlation on the sign-aligned, dummy-padded code C_tilde
    for i in range(k):
        for e in normal_matchings[i]:
            agree = 0
            for x in msgs_pm:
                x_aligned = tuple(signs_by_i[t] * x[t] for t in range(k))
                cw = code_pm[x_aligned] + (1,) * (q * n)
                prod_val = math.prod(cw[v] for v in e)
                if prod_val == x[i]:
                    agree += 1
            prob = Fraction(agree, len(msgs_pm))
            assert float(prob) >= 0.5 + float(Delta0) / (2.0 ** (q / 2.0 + 2.0)) - 1e-12

    print(
        f"  PASS: {checked_pts} exact-rational pointwise checks + "
        f"{tested_nl} nonlinear binary instances + end-to-end Normal LDC reduction."
    )


# =============================================================================
# 3. Theorem 3: Nonadaptive Linear RLDCs & RLCCs over F_p
# =============================================================================
def verify_theorem_3_exact() -> None:
    print("[3/3] Verifying Theorem 3 (exact F_d(lambda*) >= s_lin(q,p) + linear code instances)...")
    checked_pairs = 0
    for p in (2, 3, 5, 7, 11, 17):
        for q in range(1, 20):
            s_val = s_lin_exact(q, p)
            lam = lambda_star_exact(q, p)
            assert Fraction(0) < lam < Fraction(1)
            # Check F_d(lambda*) >= s_lin(q, p) for ALL 0 <= d <= q (including d = 0 and d = q)
            vals = [F_d_exact(q, p, d, lam) for d in range(q + 1)]
            assert min(vals) == s_val

            # Check exact LP optimality: at d = floor(q/2) and d = floor(q/2) + 1,
            # the two lines F_d(lam) have opposite slopes and intersect at (lam, s_val)
            m = q // 2
            assert F_d_exact(q, p, m, lam) == s_val
            assert F_d_exact(q, p, m + 1, lam) == s_val
            slope_m = (p - 1) * Fraction(1, p ** m) - Fraction(1, p ** (q - m))
            slope_m1 = (p - 1) * Fraction(1, p ** (m + 1)) - Fraction(1, p ** (q - m - 1))
            assert slope_m >= 0 and slope_m1 < 0

            # Check lower bound s_lin(q, p) >= sqrt(p - 1) * p^(-q/2) in exact squared form
            assert s_val * s_val >= Fraction(p - 1, p ** q)

            # Check exact match with Theorem 2 at p = 2:
            if p == 2:
                expected_sym = min(
                    Fraction(1, 2) * (Fraction(1, 2 ** d) + Fraction(1, 2 ** (q - d)))
                    for d in range(q + 1)
                )
                assert s_val == expected_sym
                if q % 2 == 0:
                    assert s_val == Fraction(1, 2 ** (q // 2))
                else:
                    assert s_val == Fraction(3, 2 ** (q // 2 + 2))

            # Check comparison with arXiv:2511.02633v2 (p^(-floor(q/2)) at c = 1):
            gkmm_c1 = Fraction(1, p ** (q // 2))
            if q % 2 == 1:
                assert s_val < gkmm_c1
            elif p >= 3:
                assert s_val > gkmm_c1
            else:
                assert s_val == gkmm_c1
            checked_pairs += 1

    # Finite-instance stress tests on linear codes over F_2 and F_3 with nonlinear post-processing
    rng = random.Random(20261229)
    tested_lin = 0
    for p in (2, 3):
        for q in (2, 3, 4):
            k = 3
            n = 6
            msgs = list(itertools.product(range(p), repeat=k))
            for _ in range(30):
                # Random generator matrix G (n x k) over F_p
                G = [[rng.randrange(p) for _ in range(k)] for _ in range(n)]
                Q = tuple(sorted(rng.sample(range(n), q)))
                h_size = rng.randrange(0, min(n, q) + 1)
                H = set(rng.sample(range(n), h_size))
                A = tuple(j for j in Q if j in H)
                B = tuple(j for j in Q if j not in H)
                d = len(A)
                b = len(B)

                # Check whether e_0 in row-span(G_B) over F_p
                # Since k = 3, brute-force all linear combinations of rows in G_B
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

                # Arbitrary nonlinear post-processing f: F_p^Q -> F_p union {-1}
                f = {v: rng.choice(list(range(p)) + [-1]) for v in itertools.product(range(p), repeat=q)}

                def encode_lin(x):
                    return tuple(sum(G[row][col] * x[col] for col in range(k)) % p for row in range(n))

                code = {x: encode_lin(x) for x in msgs}
                c_bar = Fraction(
                    sum(1 for x in msgs if f[tuple(code[x][j] for j in Q)] == x[0]),
                    len(msgs),
                )

                # Distribution 1: z ~ Unif(F_p^A)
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

                # Distribution 2: v ~ Unif({v in F_p^k : v_0 != 0})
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
    verify_theorem_3_exact()
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
