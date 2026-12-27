#!/usr/bin/env python3
"""
Numerical verification script for:
"Tight Omega(n log n) Quantum Edge-Query Lower Bound for Column-Permuted Half Graphs
and Permutation Parity"

Verifies:
1. Exact transposition-weighted adversary matrix W on S_n, symmetry, bipartiteness wrt sgn(tau),
   exact row sums R_n = n*H_{n-1} - (n-1), and max_{i,j} ||W o D_{i,j}||_op < pi for n = 2..6.
2. Midpoint convexity sum sqrt(a) * sum_{m=0}^{M-1} 1/((a + m + 0.5)*sqrt(m + 0.5)) < pi
   across a in {0.5, 1.5, ..., 199.5}.
3. Harmonic lower bound R_n > n*ln(n) - n + 1 for n = 2..1000.
4. Full unitary bit-flip oracle simulation (n = 2, 3, 4) verifying |Phi_t - Phi_{t+1}| <= 2*pi*n!.
5. Unified left-swap rectangular adversary W_tilde on all injections I_{n,m} for
   (n, m) in {(2, 4), (2, 5), (3, 4), (3, 5)}: exact mean row sum formula
   (1 - (m-n)(m-n-1)/(m(m-1))) * (m*H_{m-1} - (m-1)) and max_{i,j} ||W_tilde o D_{i,j}||_op < pi.
6. Regular circular-weight rectangular adversary W_hat on I_{n,m} for
   (n, m) in {(2, 4), (2, 5), (3, 4), (3, 5)}: exact constant row sum 2*n*H_{m-1}
   and max_{i,j} ||W_hat o D_{i,j}||_op < 4*pi.
"""

import itertools
import math
import numpy as np


def permutation_parity(p):
    n = len(p)
    inv = sum(1 for a in range(n) for b in range(a + 1, n) if p[a] > p[b])
    return inv % 2


def verify_square_adversary():
    print("=== [1] Square Adversary Matrix W (n = 2..6) ===")
    for n in range(2, 7):
        perms = list(itertools.permutations(range(1, n + 1)))
        idx = {p: k for k, p in enumerate(perms)}
        N = len(perms)
        W = np.zeros((N, N), dtype=float)
        for k, p in enumerate(perms):
            pl = list(p)
            for a in range(n):
                for b in range(a + 1, n):
                    ql = pl.copy()
                    ql[a], ql[b] = ql[b], ql[a]
                    l = idx[tuple(ql)]
                    W[k, l] = 1.0 / abs(p[a] - p[b])

        assert np.allclose(W, W.T, atol=1e-14), f"W not symmetric for n={n}"
        assert np.allclose(np.diag(W), 0.0), f"W diagonal nonzero for n={n}"

        H_nm1 = sum(1.0 / d for d in range(1, n))
        expected_R = n * H_nm1 - (n - 1)
        row_sums = W.sum(axis=1)
        assert np.allclose(row_sums, expected_R, atol=1e-12), (
            f"Row sum mismatch for n={n}: {row_sums[0]} vs {expected_R}"
        )

        # Verify bipartiteness with respect to permutation parity
        par = np.array([permutation_parity(p) for p in perms])
        nz_r, nz_c = np.nonzero(W)
        assert np.all(par[nz_r] != par[nz_c]), f"W not bipartite wrt sgn for n={n}"

        # Verify ||W||_op == R_n
        w_norm = np.linalg.norm(W, 2)
        assert math.isclose(w_norm, expected_R, rel_tol=1e-10, abs_tol=1e-10), (
            f"||W||_op mismatch for n={n}: {w_norm} vs {expected_R}"
        )

        # Verify ||W o D_{i,j}||_op and Schur test ratio < pi for all (i,j)
        max_wd_norm = 0.0
        max_schur_ratio = 0.0
        for i in range(1, n + 1):
            for j in range(n):
                bits = np.array([1 if i >= p[j] else 0 for p in perms], dtype=int)
                D_ij = (bits[:, None] != bits[None, :]).astype(float)
                WD = W * D_ij
                if i == n:
                    assert np.all(WD == 0.0), f"D_{{n,j}} should be 0 for n={n}"
                    continue
                wd_norm = np.linalg.norm(WD, 2)
                max_wd_norm = max(max_wd_norm, wd_norm)
                w_vec = np.array(
                    [1.0 / math.sqrt(abs(i + 0.5 - p[j])) for p in perms],
                    dtype=float,
                )
                ratios = (WD @ w_vec) / w_vec
                max_schur_ratio = max(max_schur_ratio, float(ratios.max()))

        assert max_wd_norm <= max_schur_ratio + 1e-10, "Spectral norm exceeded Schur bound"
        assert max_schur_ratio < math.pi, f"Schur bound >= pi for n={n}"
        print(
            f"  n={n} (n!={N:3d}): R_n={expected_R:8.4f}, "
            f"max||W o D_ij||_op={max_wd_norm:.6f}, "
            f"max_Schur={max_schur_ratio:.6f} < pi={math.pi:.6f}  PASS"
        )


def verify_midpoint_convexity():
    print("\n=== [2] Midpoint Convexity Sum (a = 0.5..199.5, M = 100000) ===")
    ms = np.arange(100000, dtype=float)
    sqrt_b = np.sqrt(ms + 0.5)
    max_val = 0.0
    max_a = 0.5
    for k in range(200):
        a = k + 0.5
        s = math.sqrt(a) * float(np.sum(1.0 / ((a + ms + 0.5) * sqrt_b)))
        assert s < math.pi, f"Midpoint sum >= pi at a={a}: {s}"
        if s > max_val:
            max_val = s
            max_a = a
    print(f"  max over a in {{0.5..199.5}} = {max_val:.6f} (at a={max_a}) < pi={math.pi:.6f}  PASS")


def verify_harmonic_bound():
    print("\n=== [3] Harmonic Lower Bound R_n > n*ln(n) - n + 1 (n = 2..1000) ===")
    H = 0.0
    for n in range(2, 1001):
        H += 1.0 / (n - 1)
        R_n = n * H - (n - 1)
        lb = n * math.log(n) - n + 1.0
        assert R_n > lb, f"Failed R_n > n*ln(n) - n + 1 at n={n}"
    print("  Verified R_n > n*ln(n) - n + 1 for all n in {2, ..., 1000}  PASS")


def random_unitary(dim, rng):
    z = rng.standard_normal((dim, dim)) + 1j * rng.standard_normal((dim, dim))
    q, r = np.linalg.qr(z)
    d = np.diag(r)
    ph = d / np.abs(d)
    return q * ph[None, :]


def verify_unitary_bitflip_simulation():
    print("\n=== [4] Full Unitary Bit-Flip Oracle Simulation (n = 2, 3, 4) ===")
    rng = np.random.default_rng(20261227)
    for n, T, work_dim in [(2, 5, 2), (3, 5, 2), (4, 5, 2)]:
        perms = list(itertools.permutations(range(1, n + 1)))
        idx = {p: k for k, p in enumerate(perms)}
        N = len(perms)
        W = np.zeros((N, N), dtype=float)
        for k, p in enumerate(perms):
            pl = list(p)
            for a in range(n):
                for b in range(a + 1, n):
                    ql = pl.copy()
                    ql[a], ql[b] = ql[b], ql[a]
                    W[k, idx[tuple(ql)]] = 1.0 / abs(p[a] - p[b])

        q_dim = n * n
        total_dim = q_dim * 2 * work_dim

        oracle_maps = []
        for p in perms:
            perm_idx = np.arange(total_dim)
            for i in range(1, n + 1):
                for j in range(n):
                    if i >= p[j]:
                        base0 = ((i - 1) * n + j) * 2 * work_dim
                        base1 = base0 + work_dim
                        perm_idx[base0 : base0 + work_dim] = np.arange(base1, base1 + work_dim)
                        perm_idx[base1 : base1 + work_dim] = np.arange(base0, base0 + work_dim)
            oracle_maps.append(perm_idx)

        psi0 = rng.standard_normal(total_dim) + 1j * rng.standard_normal(total_dim)
        psi0 /= np.linalg.norm(psi0)
        states = np.tile(psi0, (N, 1))

        def potential(S):
            G = S.conj() @ S.T
            val = float(np.real(np.sum(W * G)))
            imag_part = float(np.abs(np.imag(np.sum(W * G))))
            assert imag_part < 1e-10, f"Potential not real: imag={imag_part}"
            return val

        H_nm1 = sum(1.0 / d for d in range(1, n))
        R_n = n * H_nm1 - (n - 1)
        phi_prev = potential(states)
        assert math.isclose(phi_prev, N * R_n, rel_tol=1e-10, abs_tol=1e-10)

        max_delta = 0.0
        limit = 2.0 * math.pi * N
        for _ in range(T):
            new_states = np.empty_like(states)
            for k in range(N):
                new_states[k] = states[k, oracle_maps[k]]
            U = random_unitary(total_dim, rng)
            states = new_states @ U.T
            phi_curr = potential(states)
            delta = abs(phi_prev - phi_curr)
            assert delta <= limit + 1e-9, f"Step bound violated: {delta} > {limit}"
            max_delta = max(max_delta, delta)
            phi_prev = phi_curr

        print(
            f"  n={n} (T={T}, dim={total_dim:2d}): "
            f"max|Phi_t - Phi_{{t+1}}|={max_delta:8.4f} <= 2*pi*n!={limit:8.4f}  PASS"
        )


def verify_left_swap_rectangular_adversary():
    print("\n=== [5] Unified Left-Swap Rectangular Adversary W_tilde on I_{n,m} ===")
    for n, m in [(2, 4), (2, 5), (3, 4), (3, 5)]:
        injs = list(itertools.permutations(range(1, m + 1), n))
        idx = {tau: k for k, tau in enumerate(injs)}
        N = len(injs)
        assert N == math.perm(m, n)

        Wt = np.zeros((N, N), dtype=float)
        for k, tau in enumerate(injs):
            im = set(tau)
            for u in range(1, m + 1):
                for v in range(u + 1, m + 1):
                    if (u in im) or (v in im):
                        sig = tuple(v if x == u else (u if x == v else x) for x in tau)
                        l = idx[sig]
                        assert l != k
                        assert Wt[k, l] == 0.0, "Duplicate left-swap edge detected!"
                        Wt[k, l] = 1.0 / (v - u)

        assert np.allclose(Wt, Wt.T, atol=1e-14), f"W_tilde not symmetric for ({n},{m})"
        assert np.allclose(np.diag(Wt), 0.0), f"W_tilde diagonal nonzero for ({n},{m})"

        row_sums = Wt.sum(axis=1)
        mean_row = float(row_sums.mean())
        H_mm1 = sum(1.0 / d for d in range(1, m))
        R_m = m * H_mm1 - (m - 1)
        expected_mean = (1.0 - ((m - n) * (m - n - 1)) / (m * (m - 1))) * R_m
        assert math.isclose(mean_row, expected_mean, rel_tol=1e-12, abs_tol=1e-12), (
            f"Mean row sum mismatch for ({n},{m}): {mean_row} vs {expected_mean}"
        )

        max_wd_norm = 0.0
        max_schur_ratio = 0.0
        for i in range(1, m + 1):
            for j in range(n):
                bits = np.array([1 if i >= tau[j] else 0 for tau in injs], dtype=int)
                D_ij = (bits[:, None] != bits[None, :]).astype(float)
                WD = Wt * D_ij
                if i == m:
                    assert np.all(WD == 0.0), f"D_{{m,j}} should be 0 for ({n},{m})"
                    continue
                wd_norm = np.linalg.norm(WD, 2)
                max_wd_norm = max(max_wd_norm, wd_norm)
                w_vec = np.array(
                    [1.0 / math.sqrt(abs(i + 0.5 - tau[j])) for tau in injs],
                    dtype=float,
                )
                ratios = (WD @ w_vec) / w_vec
                max_schur_ratio = max(max_schur_ratio, float(ratios.max()))

        assert max_wd_norm <= max_schur_ratio + 1e-10
        assert max_schur_ratio < math.pi, f"Schur bound >= pi for ({n},{m})"
        print(
            f"  (n={n}, m={m}, |I|={N:2d}): mean_row={mean_row:7.4f} "
            f"(range=[{row_sums.min():.4f}, {row_sums.max():.4f}]), "
            f"max||W_tilde o D_ij||_op={max_wd_norm:.6f}, "
            f"max_Schur={max_schur_ratio:.6f} < pi={math.pi:.6f}  PASS"
        )


def verify_regular_circular_rectangular_adversary():
    print("\n=== [6] Regular Circular-Weight Rectangular Adversary W_hat on I_{n,m} ===")
    for n, m in [(2, 4), (2, 5), (3, 4), (3, 5)]:
        injs = list(itertools.permutations(range(1, m + 1), n))
        idx = {tau: k for k, tau in enumerate(injs)}
        N = len(injs)

        Wh = np.zeros((N, N), dtype=float)
        for k, tau in enumerate(injs):
            for u in tau:
                for v in range(1, m + 1):
                    if v == u:
                        continue
                    sig = tuple(v if x == u else (u if x == v else x) for x in tau)
                    l = idx[sig]
                    d = abs(u - v)
                    Wh[k, l] += (1.0 / d) + (1.0 / (m - d))

        assert np.allclose(Wh, Wh.T, atol=1e-14), f"W_hat not symmetric for ({n},{m})"
        assert np.allclose(np.diag(Wh), 0.0), f"W_hat diagonal nonzero for ({n},{m})"

        row_sums = Wh.sum(axis=1)
        H_mm1 = sum(1.0 / d for d in range(1, m))
        expected_row = 2.0 * n * H_mm1
        assert np.allclose(row_sums, expected_row, atol=1e-12), (
            f"W_hat not regular for ({n},{m}): min={row_sums.min()}, max={row_sums.max()}, expected={expected_row}"
        )

        max_wd_norm = 0.0
        for i in range(1, m + 1):
            for j in range(n):
                bits = np.array([1 if i >= tau[j] else 0 for tau in injs], dtype=int)
                D_ij = (bits[:, None] != bits[None, :]).astype(float)
                WD = Wh * D_ij
                if i == m:
                    assert np.all(WD == 0.0)
                    continue
                wd_norm = np.linalg.norm(WD, 2)
                max_wd_norm = max(max_wd_norm, wd_norm)

        assert max_wd_norm < 4.0 * math.pi, f"W_hat norm >= 4*pi for ({n},{m}): {max_wd_norm}"
        print(
            f"  (n={n}, m={m}, |I|={N:2d}): exact_row={expected_row:7.4f}, "
            f"max||W_hat o D_ij||_op={max_wd_norm:.6f} < 4*pi={4*math.pi:.6f}  PASS"
        )


def main():
    verify_square_adversary()
    verify_midpoint_convexity()
    verify_harmonic_bound()
    verify_unitary_bitflip_simulation()
    verify_left_swap_rectangular_adversary()
    verify_regular_circular_rectangular_adversary()
    print("\nALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
