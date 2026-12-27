#!/usr/bin/env python3
"""
Numerical verification script for:
"Tight Omega(n log n) Quantum Edge-Query Lower Bound for Column-Permuted Half Graphs
and Permutation Parity"

Verifies:
1. Exact transposition-weighted adversary matrix W, symmetry, bipartiteness wrt sgn(tau),
   exact row sums R_n = n*H_{n-1} - (n-1), and max_{i,j} ||W o D_{i,j}||_op < pi for n = 2..6.
2. Midpoint convexity sum sqrt(a) * sum_{m=0}^{M-1} 1/((a + m + 0.5)*sqrt(m + 0.5)) < pi
   across a in {0.5, 1.5, ..., 199.5}.
3. Harmonic lower bound R_n > n*ln(n) - n + 1 for n = 2..1000.
4. Full unitary bit-flip oracle simulation (n = 2, 3, 4) verifying |Phi_t - Phi_{t+1}| <= 2*pi*n!.
5. Rectangular block adversary W_tilde for (n, L) = (2, 4) and (3, 3): exact total weight
   Phi_0 = 2*n*L^n*(H_{L-1} - 1 + 1/L), non-constant row sums, and max_{i,j} ||W_tilde o D_{i,j}||_op < pi.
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

        # Hilbert space: H_Q (n^2) x H_A (2) x H_W (work_dim)
        q_dim = n * n
        total_dim = q_dim * 2 * work_dim

        # Precompute bit-flip oracle permutation indices for each tau
        # Basis index: ((i*n + j) * 2 + b) * work_dim + w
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

        # Initial unit state |psi_0> independent of tau
        psi0 = rng.standard_normal(total_dim) + 1j * rng.standard_normal(total_dim)
        psi0 /= np.linalg.norm(psi0)
        states = np.tile(psi0, (N, 1))  # shape (N, total_dim)

        def potential(S):
            G = S.conj() @ S.T  # G[k, l] = <psi^k | psi^l>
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
            # Apply O_tau
            new_states = np.empty_like(states)
            for k in range(N):
                new_states[k] = states[k, oracle_maps[k]]
            # Apply input-independent Haar-random unitary U_{t+1}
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


def verify_rectangular_block_adversary():
    print("\n=== [5] Rectangular Block Adversary W_tilde ===")
    for n, L in [(2, 4), (3, 3)]:
        m = n * L
        blocks = [list(range(r * L + 1, (r + 1) * L + 1)) for r in range(n)]
        B = list(itertools.product(*blocks))
        NB = len(B)
        assert NB == L ** n

        Wt = np.zeros((NB, NB), dtype=float)
        for k1, t1 in enumerate(B):
            for k2, t2 in enumerate(B):
                diffs = [r for r in range(n) if t1[r] != t2[r]]
                if len(diffs) == 1:
                    r = diffs[0]
                    Wt[k1, k2] = 1.0 / abs(t1[r] - t2[r])

        assert np.allclose(Wt, Wt.T, atol=1e-14)
        row_sums = Wt.sum(axis=1)
        total_weight = float(Wt.sum())
        H_Lm1 = sum(1.0 / d for d in range(1, L))
        expected_avg = 2.0 * n * (H_Lm1 - 1.0 + 1.0 / L)
        expected_total = (L ** n) * expected_avg
        assert math.isclose(total_weight, expected_total, rel_tol=1e-12, abs_tol=1e-12), (
            f"Total weight mismatch: {total_weight} vs {expected_total}"
        )
        # Confirm row sums are non-constant (for L >= 3)
        if L >= 3:
            assert row_sums.max() > row_sums.min() + 1e-9, "Expected non-constant row sums"

        max_wd_norm = 0.0
        for i in range(1, m + 1):
            for j in range(n):
                bits = np.array([1 if i >= tau[j] else 0 for tau in B], dtype=int)
                D_ij = (bits[:, None] != bits[None, :]).astype(float)
                WD = Wt * D_ij
                wd_norm = np.linalg.norm(WD, 2)
                max_wd_norm = max(max_wd_norm, wd_norm)

        assert max_wd_norm < math.pi, f"Rectangular norm >= pi: {max_wd_norm}"
        print(
            f"  (n={n}, L={L}, |B|={NB:2d}): Phi_0={total_weight:8.4f} "
            f"(avg_row={row_sums.mean():.4f}, range=[{row_sums.min():.4f}, {row_sums.max():.4f}]), "
            f"max||W_tilde o D_ij||_op={max_wd_norm:.6f} < pi={math.pi:.6f}  PASS"
        )


def main():
    verify_square_adversary()
    verify_midpoint_convexity()
    verify_harmonic_bound()
    verify_unitary_bitflip_simulation()
    verify_rectangular_block_adversary()
    print("\nALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
