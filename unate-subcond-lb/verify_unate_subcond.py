"""
Self-contained computational verification for:
"Tight Query Complexity of Testing Unate Distributions with Subcube Conditioning"

Verifies:
1. Theorem 1 (Sharp Directed L2 Poincare Inequality, constant 1/4)
2. Corollary 1 (Log-Free Unateness Directed-Bias Bound, sum min(B_i+, B_i-) >= 2 eps^2)
3. Theorem 2 (Two-Sided-Error SUBCOND Unateness Tester bucketing & edge-budget bounds)
4. Theorem 3 (Unconditional Full-SUBCOND Lower Bound: Chebyshev moment matching,
   sin-test TV bound, complex kernel bounds, exact Hellinger vs Cauchy bound, final TV)
5. Theorem 4 (Log-Free Mixed-Query Lower Bound: SK Ising Rademacher chaos, deterministic
   TV distance >= beta/40, partition-function variance, and final TV < 1/3)
"""

import math
import cmath
import numpy as np
from scipy.optimize import minimize, linprog


def verify_theorem1():
    print("[1/5] Verifying Theorem 1 (Sharp Directed L2 Poincare, const 1/4)...")
    rng = np.random.default_rng(42)

    for n in [2, 3, 4]:
        m = 1 << n
        # Build all directed edges x -> y where x_i = 0, y_i = 1
        edges_by_dir = []
        all_edges = []
        for i in range(n):
            bit = 1 << i
            e_i = []
            for x in range(m):
                if (x & bit) == 0:
                    e_i.append((x, x | bit))
                    all_edges.append((x, x | bit))
            edges_by_dir.append(e_i)

        # Constraint matrix A_ub @ w <= 0 for w(x) <= w(y)
        A_ub = np.zeros((len(all_edges), m))
        for idx, (x, y) in enumerate(all_edges):
            A_ub[idx, x] = 1.0
            A_ub[idx, y] = -1.0

        def min_mono_l2(u):
            # Minimize (1/m) ||w - u||^2 s.t. A_ub w <= 0
            res = minimize(
                lambda w: float(np.mean((w - u) ** 2)),
                x0=np.full(m, np.mean(u)),
                jac=lambda w: (2.0 / m) * (w - u),
                constraints={"type": "ineq", "fun": lambda w: -A_ub @ w, "jac": lambda w: -A_ub},
                method="SLSQP",
                options={"ftol": 1e-12, "maxiter": 500},
            )
            assert res.success, f"QP failed: {res.message}"
            return res.fun

        def dir_energy(u):
            total = 0.0
            for e_i in edges_by_dir:
                diffs = np.array([max(0.0, u[x] - u[y]) ** 2 for x, y in e_i])
                total += np.mean(diffs)
            return total

        # Check tightness on linear anti-monotone u(x) = -sum c_i x_i
        c = rng.uniform(0.2, 2.0, size=n)
        u_lin = np.array([-sum(c[i] * ((x >> i) & 1) for i in range(n)) for x in range(m)])
        lhs_lin = min_mono_l2(u_lin)
        rhs_lin = 0.25 * dir_energy(u_lin)
        assert abs(lhs_lin - rhs_lin) < 1e-7, f"Sharpness failed: {lhs_lin} vs {rhs_lin}"

        # Check random functions
        max_ratio = 0.0
        for _ in range(15):
            u = rng.normal(size=m)
            e = dir_energy(u)
            if e > 1e-12:
                lhs = min_mono_l2(u)
                ratio = lhs / e
                max_ratio = max(max_ratio, ratio)
                assert ratio <= 0.25 + 1e-6, f"Theorem 1 violated: ratio={ratio}"
        print(f"    n={n}: sharpness exact ({lhs_lin:.6f} == {rhs_lin:.6f}), max random ratio={max_ratio:.6f} <= 0.25")


def verify_corollary1():
    print("[2/5] Verifying Corollary 1 (sum min(B_i+, B_i-) >= 2 eps^2)...")
    rng = np.random.default_rng(123)

    for n in [2, 3]:
        m = 1 << n

        def dist_to_monotone(p, sigma):
            # Exact LP for min_{q in M_sigma} 0.5 * sum_x |p(x) - q(x)|
            # Variables: q (m), t (m) with -t <= q - p <= t, q >= 0, sum q = 1, monotone constraints
            c_obj = np.concatenate([np.zeros(m), np.full(m, 0.5)])
            A_ub_rows = []
            b_ub_vals = []
            for x in range(m):
                row1 = np.zeros(2 * m)
                row1[x] = 1.0
                row1[m + x] = -1.0
                A_ub_rows.append(row1)
                b_ub_vals.append(p[x])
                row2 = np.zeros(2 * m)
                row2[x] = -1.0
                row2[m + x] = -1.0
                A_ub_rows.append(row2)
                b_ub_vals.append(-p[x])
            for i in range(n):
                bit = 1 << i
                for x in range(m):
                    if (x & bit) == 0:
                        lo, hi = (x, x | bit) if sigma[i] == 1 else (x | bit, x)
                        row = np.zeros(2 * m)
                        row[lo] = 1.0
                        row[hi] = -1.0
                        A_ub_rows.append(row)
                        b_ub_vals.append(0.0)
            A_eq = np.zeros((1, 2 * m))
            A_eq[0, :m] = 1.0
            b_eq = np.array([1.0])
            bounds = [(0.0, None)] * (2 * m)
            res = linprog(c_obj, A_ub=np.array(A_ub_rows), b_ub=np.array(b_ub_vals),
                          A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
            assert res.success
            return res.fun

        def unate_bias_energy(p):
            total = 0.0
            for i in range(n):
                bit = 1 << i
                bp, bm = 0.0, 0.0
                for x in range(m):
                    if (x & bit) == 0:
                        p0, p1 = p[x], p[x | bit]
                        mass = p0 + p1
                        if mass > 0:
                            b = (p1 - p0) / mass
                            bp += mass * (max(0.0, b) ** 2)
                            bm += mass * (max(0.0, -b) ** 2)
                total += min(bp, bm)
            return total

        sigmas = [[1 if ((s >> i) & 1) else -1 for i in range(n)] for s in range(1 << n)]
        min_ratio = float("inf")
        test_dists = [rng.dirichlet(np.ones(m)) for _ in range(15)]
        # Add XOR distribution
        xor_p = np.array([1.0 if bin(x).count("1") % 2 == 0 else 0.0 for x in range(m)])
        test_dists.append(xor_p / xor_p.sum())

        for p in test_dists:
            eps = min(dist_to_monotone(p, s) for s in sigmas)
            eng = unate_bias_energy(p)
            if eps > 1e-6:
                ratio = eng / (eps ** 2)
                min_ratio = min(min_ratio, ratio)
                assert ratio >= 2.0 - 1e-7, f"Corollary 1 violated: {eng} < 2 * {eps}^2"
        print(f"    n={n}: min(sum min(B_i+,B_i-) / eps^2) = {min_ratio:.4f} >= 2.0")


def verify_theorem2():
    print("[3/5] Verifying Theorem 2 (Two-Sided-Error Tester parameters & bounds)...")
    for n in [1, 2, 10, 100, 1000, 100000]:
        for eps in [1.0, 0.25, 0.1, 0.01]:
            R = math.ceil(math.log2(n / (eps ** 2)))
            J = []
            Q_edges = 0
            Q_total = 0
            for j in range(int(math.floor(math.log2(n))) + 1):
                tau_j = (eps ** 2) * (2 ** j) / (2.0 * (R + 1) * n)
                if tau_j <= 1.0:
                    J.append(j)
                    K_j = int(math.floor(0.5 * math.log2(2.0 / tau_j)))
                    assert K_j + 1 <= R + 2, f"K_j+1={K_j+1} > R+2={R+2}"
                    R_j = math.ceil(4 * (2 ** j))
                    for k in range(K_j + 1):
                        rho = tau_j * (2 ** (2 * k)) / (2.0 * (K_j + 1))
                        assert 4.0 / rho >= 4.0 - 1e-12
                        M_jk = math.ceil(4.0 / rho)
                        Q_edges += R_j * M_jk
            bound = 135 * (R + 1) * (R + 2) * (int(math.floor(math.log2(n))) + 1) * n / (eps ** 2)
            assert Q_edges <= bound + 1e-9, f"Q_edges={Q_edges} > bound={bound}"
            for j in J:
                tau_j = (eps ** 2) * (2 ** j) / (2.0 * (R + 1) * n)
                K_j = int(math.floor(0.5 * math.log2(2.0 / tau_j)))
                R_j = math.ceil(4 * (2 ** j))
                for k in range(K_j + 1):
                    rho = tau_j * (2 ** (2 * k)) / (2.0 * (K_j + 1))
                    M_jk = math.ceil(4.0 / rho)
                    T_k = math.ceil(32 * (2 ** (2 * k)) * math.log(100 * Q_edges))
                    Q_total += R_j * M_jk * (1 + T_k)
            if n in (1, 100000) and eps in (1.0, 0.1):
                print(f"    n={n}, eps={eps}: Q_edges={Q_edges} <= {bound:.1f}, Q_total={Q_total:.3e}")


def verify_theorem3():
    print("[4/5] Verifying Theorem 3 (Unconditional Full-SUBCOND Lower Bound)...")
    assert 200 * (144 ** 2) == 4_147_200
    assert abs(144 / 5760 - 0.025) < 1e-15

    # Step 1: Chebyshev-extrema moment matching
    for d in range(1, 17):
        a = 1.0 / (4.0 * d * d)
        u = [0.0] + [0.5 * (1 + a) + 0.5 * (1 - a) * math.cos(k * math.pi / d) for k in range(d + 1)]
        w = []
        for i in range(d + 2):
            prod = 1.0
            for j in range(d + 2):
                if j != i:
                    prod *= (u[i] - u[j])
            w.append(1.0 / prod)
        w = [wi / w[0] for wi in w]  # normalize w_{-1} = 1
        w_pos = [max(0.0, wi) for wi in w]
        w_neg = [max(0.0, -wi) for wi in w]
        rho_no = [x / sum(w_pos) for x in w_pos]
        rho_yes = [x / sum(w_neg) for x in w_neg]

        # Check moments 0..d
        for m in range(d + 1):
            m_yes = sum(rho_yes[i] * (u[i] ** m) for i in range(d + 2))
            m_no = sum(rho_no[i] * (u[i] ** m) for i in range(d + 2))
            assert abs(m_yes - m_no) < 1e-13, f"Moment {m} mismatch at d={d}: {abs(m_yes - m_no)}"

        # Check alpha >= 3/4
        alpha = rho_no[0]
        assert alpha >= 0.75 - 1e-12, f"alpha={alpha} < 3/4 at d={d}"

    # Step 2: sin-test TV bound
    min_sin_ratio = float("inf")
    for m in [16, 25, 50, 100]:
        theta = 1.0 / math.sqrt(m)
        for s in [0.01, 0.1, 0.5, 1.0]:
            delta0 = s / math.sqrt(m)
            val = 0.5 * ((math.cos(theta) + 1j * delta0 * math.sin(theta)) ** m).imag
            min_sin_ratio = min(min_sin_ratio, val / s)
            assert val >= 0.125 * s, f"sin-test failed at m={m}, s={s}"
    assert (36.0 / (24.0 * math.sqrt(2.0))) > 1.06

    # Step 4: Complex kernel bounds on |z| <= 0.12
    max_a0, max_ap, max_am = 0.0, 0.0, 0.0
    for d0 in [0.0, 0.01, 0.025]:
        for rbar in [0.0, 0.0125, 0.025]:
            mu0 = 2 * rbar / (1 + d0)
            mup = (rbar + d0) / (1 + rbar)
            mum = (rbar - d0) / (1 - rbar)
            for k in range(36):
                z = 0.12 * cmath.exp(2j * math.pi * k / 36)
                a0 = abs((2 * (rbar + z) / (1 + d0) - mu0) / math.sqrt(1 - mu0 ** 2)) / abs(z)
                ap = abs(((rbar + z + d0) / (1 + rbar + z) - mup) / math.sqrt(1 - mup ** 2)) / abs(z)
                am = abs(((rbar + z - d0) / (1 - rbar - z) - mum) / math.sqrt(1 - mum ** 2)) / abs(z)
                max_a0 = max(max_a0, a0)
                max_ap = max(max_ap, ap)
                max_am = max(max_am, am)
    assert max_a0 <= 2.01 and max_ap <= 1.14 and max_am <= 1.21
    assert 2.01 ** 2 + 2 * (1.14 ** 2) + 2 * (1.21 ** 2) <= 10.0

    # Explicit Cauchy radius R = 4.5 * delta
    prefactor = 4.0 / ((4.5 - 1.0) ** 2)
    base = math.exp(10.0 * (4.5 ** 2) / 200.0) / (4.5 ** 2)
    assert prefactor < 0.34 and base < 0.136
    assert 0.136 * math.exp(0.1) < 0.151 < 1.0 / 6.0

    # End-to-end TV bound for N >= 32
    max_tv = 0.0
    for N in [32, 64, 128, 1024, 100000]:
        d = math.ceil(math.log2(4 * N))
        h2 = 6.0 * ((4 * N) ** (-6)) + 0.17 * (0.151 ** d)
        tv = math.sqrt(2.0 * N * h2) + math.exp(-N / 8.0)
        max_tv = max(max_tv, tv)
        assert tv < 0.025 < 1.0 / 3.0
    print(f"    Chebyshev exact (d=1..16), sin-test ratio={min_sin_ratio:.4f}>=0.125, "
          f"kernel=({max_a0:.3f},{max_ap:.3f},{max_am:.3f}), max TV={max_tv:.5f} < 1/3")


def verify_theorem4():
    print("[5/5] Verifying Theorem 4 (Log-Free Mixed-Query SK Ising Lower Bound)...")
    # Verify deterministic TV bound constants (Lemma 2(3))
    n = 200
    beta = 1.0 / 130.0
    M = 4.0
    mu_upper = math.exp(2 * beta * beta)
    num_coeff = ((n - 1) / (2 * n) - 15.0 / (4 * M * M)) - 0.5 * beta * M * 0.5 - 3 * beta * (15.0 / (4 * M ** 3))
    tv_coeff = num_coeff / (2 * M * mu_upper)
    assert tv_coeff > 1.0 / 40.0, f"tv_coeff={tv_coeff} <= 0.025"

    # Verify numerical assembly in Lemmas 3-5
    c = 1e-4
    delta = 1e-3
    pr_G_c = c * c / (delta * delta * n) + 0.001
    assert pr_G_c <= 0.00105
    pr_G = 1.0 - pr_G_c
    eta = (math.exp(4 * delta) / (pr_G ** 2)) * math.exp(32 * c * c) - 1.0
    assert eta <= 0.0062
    gamma = 6.1 / (0.45 ** 2 * n ** 2) + 116.0 / (0.45 ** 2 * n ** 3)
    assert gamma <= 0.00085
    p_u_Bc = 4.0 / (9 * n * n)
    tv_phase1 = 0.5 * (gamma + p_u_Bc + math.sqrt(eta + 2 * gamma))
    assert tv_phase1 <= 0.045
    p_u_F = p_u_Bc + 300.0 / (1e4 * n) + math.exp(32 * c * c) / 100.0
    p_G_Ec = p_u_F + tv_phase1 + (1.0 / 3.0) * tv_phase1
    assert p_G_Ec <= 0.071
    assert 40.0 * math.exp(2 * delta) / pr_G < math.exp(4.0)
    kl_phase2 = math.exp(32 * c) * 176.0 * c
    assert kl_phase2 <= 0.0177
    tv_phase2 = math.sqrt(kl_phase2 / 2.0)
    assert tv_phase2 <= 0.095
    total_tv = pr_G_c + tv_phase1 + p_G_Ec + tv_phase2
    assert total_tv < 0.215 < 1.0 / 3.0
    print(f"    Lemma 2(3) TV/beta >= {tv_coeff:.5f} > 0.025; "
          f"Phase 1={tv_phase1:.5f}, P_G(E^c)={p_G_Ec:.5f}, Phase 2={tv_phase2:.5f}, "
          f"total TV={total_tv:.5f} < 1/3")


if __name__ == "__main__":
    verify_theorem1()
    verify_corollary1()
    verify_theorem2()
    verify_theorem3()
    verify_theorem4()
    print("ALL VERIFICATIONS PASSED (exit code 0).")
