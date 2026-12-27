"""
Independent verification script for:
  "Dimension-Free Truncated Fourier Entropy-Influence Inequality
   and Square-Root FEI Bounds"

Verifies:
  1. Exact analytical constants, pointwise envelope min(M'/k, z) <= F(z - c*k),
     exact concavity threshold sup F''/F' = (3*sqrt(3)/8) / sqrt(c*M'),
     and the Gibbs reference-measure Theorem 2 bounds:
       - Universal (all M >= 0): (sqrt(2/ln2 * M) + 1/ln2) * I(f)
       - Asymptotic (all M > 0): (sqrt(2/ln2 * M) + 3.20 / sqrt(M)) * I(f)
  2. Exhaustive verification over all 65,534 nonconstant n = 4 Boolean functions
     (Theorems 1, 2, 3, size-biased MGF <= 1, and granularity bounds).
  3. Structured Boolean function families (AND_k, MAJ_k, MUX_k, Tribes).
"""

import math
import numpy as np

LN2 = math.log(2.0)
E = math.e
KAPPA = 3.0 * math.sqrt(3.0) / 8.0  # exact max of (1-t)*sqrt(1-t^2)/2


def fwht(a: np.ndarray) -> np.ndarray:
    """Normalized Fast Walsh-Hadamard Transform for f : {-1,1}^n -> R."""
    h = a.astype(np.float64).copy()
    n = h.shape[0]
    step = 1
    while step < n:
        h = h.reshape(-1, 2 * step)
        u = h[:, :step].copy()
        v = h[:, step:].copy()
        h[:, :step] = u + v
        h[:, step:] = u - v
        h = h.reshape(-1)
        step *= 2
    return h / n


def popcount_table(n: int) -> np.ndarray:
    idx = np.arange(1 << n, dtype=np.int32)
    pc = np.zeros_like(idx)
    x = idx.copy()
    while np.any(x):
        pc += x & 1
        x >>= 1
    return pc


def analyze_function(vals: np.ndarray, n: int):
    """Compute exact Fourier spectrum, entropy, influences, M(f), deg, sparsity, granularity."""
    fhat = fwht(vals)
    pc = popcount_table(n)

    # Clean tiny numerical noise (exact Fourier coeffs are multiples of 2^(-n))
    scale = 1 << n
    fhat_int = np.rint(fhat * scale).astype(np.int64)
    assert np.max(np.abs(fhat - fhat_int / scale)) < 1e-11, "FWHT precision error"
    fhat = fhat_int / scale
    p = fhat * fhat

    nz = fhat_int != 0
    s = int(np.sum(nz))
    deg = int(np.max(pc[nz])) if s > 0 else 0

    # Granularity g(f): smallest g >= 0 such that 2^g * fhat(S) in Z for all S
    g = 0
    for val in fhat_int[nz]:
        v = abs(int(val))
        tz = (v & -v).bit_length() - 1
        g = max(g, max(0, n - tz))

    I_total = float(np.sum(pc * p))
    I_coords = np.zeros(n, dtype=np.float64)
    idx = np.arange(1 << n, dtype=np.int32)
    for i in range(n):
        I_coords[i] = float(np.sum(p[(idx & (1 << i)) != 0]))
    assert abs(float(np.sum(I_coords)) - I_total) < 1e-12

    p_nz = p[nz]
    H_bits = float(-np.sum(p_nz * np.log2(p_nz)))
    M_bits = float(np.max(-np.log2(p_nz))) if s > 0 else 0.0

    return {
        "fhat": fhat,
        "p": p,
        "pc": pc,
        "idx": idx,
        "nz": nz,
        "s": s,
        "deg": deg,
        "g": g,
        "I": I_total,
        "I_coords": I_coords,
        "H": H_bits,
        "M": M_bits,
    }


def thm1_bound(t: float, I: float, delta: float = 0.5) -> float:
    c_delta = ((1.0 + delta) / (1.0 - delta)) * math.log2(1.0 / delta)
    c0_delta = (2.0 / LN2) + (2.0 / ((1.0 - delta) * E * LN2))
    return (c_delta * (t - 1.0) + c0_delta) * I


def thm2_universal_bound(M: float, I: float) -> float:
    return (math.sqrt(2.0 / LN2 * M) + 1.0 / LN2) * I


def thm2_asymptotic_bound(M: float, I: float) -> float:
    if M == 0.0:
        return 0.0
    return (math.sqrt(2.0 / LN2 * M) + 3.20 / math.sqrt(M)) * I


def verify_analytic_lemmas():
    print("=== 1. Analytic Lemmas (Envelope, Concavity, Gibbs Universal & Asymptotic Bounds) ===")

    # 1a. Pointwise envelope: min(M'/k, z) <= F(z - c*k)
    max_env_viol = -1e9
    for c in [2.0, 2.05, 2.5, 4.0]:
        for Mp in [0.1, 1.0, 5.0, 50.0]:
            for k in [1, 2, 3, 5, 10, 25]:
                for z in np.linspace(0.0, 20.0, 200):
                    x = z - c * k
                    F = 0.5 * (x + math.sqrt(x * x + 4.0 * c * Mp))
                    lhs = min(Mp / k, z)
                    max_env_viol = max(max_env_viol, lhs - F)
    assert max_env_viol <= 1e-12, f"Envelope violation: {max_env_viol}"
    print(f"  [PASS] Pointwise envelope max(LHS - RHS) = {max_env_viol:.3e}")

    # 1b. Concavity: sup_x F''(x)/F'(x) = (3*sqrt(3)/8) / sqrt(c*M')
    max_ratio_err = 0.0
    for cMp in [0.5, 2.0, 10.0, 100.0]:
        xs = np.linspace(-20.0 * math.sqrt(cMp), 20.0 * math.sqrt(cMp), 40001)
        R = np.sqrt(xs * xs + 4.0 * cMp)
        Fp = 0.5 * (1.0 + xs / R)
        Fpp = 2.0 * cMp / (R ** 3)
        emp_sup = float(np.max(Fpp / Fp))
        exact_sup = KAPPA / math.sqrt(cMp)
        max_ratio_err = max(max_ratio_err, abs(emp_sup - exact_sup))
        assert emp_sup <= exact_sup + 1e-12
    print(f"  [PASS] Exact concavity threshold sup F''/F' = kappa/sqrt(cM') (max err {max_ratio_err:.3e})")

    # 1c. Gibbs Theorem 2 universal (+1/ln2) and zero-constant asymptotic (+3.20/sqrt(M)) bounds
    min_margin_univ = 1e9
    min_margin_asym = 1e9
    for M in np.concatenate([np.linspace(0.001, 10.0, 10000), np.linspace(10.0, 10000.0, 10000)]):
        Mp = M * LN2
        triv = M + 1.0 / LN2
        h = KAPPA / math.sqrt(2.0 * Mp)
        if h < 1.0:
            c = 2.0 * math.atanh(h) / h
            assert h * math.sqrt(c * Mp) >= KAPPA - 1e-12
            F_neg_c = 0.5 * (math.sqrt(c * c + 4.0 * c * Mp) - c)
            gibbs_bits = (1.0 + (1.0 + 1.0 / Mp) * F_neg_c) / LN2
        else:
            gibbs_bits = float("inf")
        best_proved = min(triv, gibbs_bits)
        univ = math.sqrt(2.0 / LN2 * M) + 1.0 / LN2
        asym = math.sqrt(2.0 / LN2 * M) + 3.20 / math.sqrt(M)
        min_margin_univ = min(min_margin_univ, univ - best_proved)
        min_margin_asym = min(min_margin_asym, asym - best_proved)
    assert min_margin_univ > 0.0, f"Universal bound failed: {min_margin_univ}"
    assert min_margin_asym > 0.0, f"Asymptotic bound failed: {min_margin_asym}"
    print(f"  [PASS] Universal bound (+1/ln2) min margin = {min_margin_univ:.5f} bits")
    print(f"  [PASS] Zero-constant asymptotic bound (+3.20/sqrt(M)) min margin = {min_margin_asym:.5f} bits")

    # 1d. Granularity crossover vs elementary (2g + 1/ln2)*I
    g_cross = next(
        g for g in range(1, 100)
        if math.sqrt(4.0 / LN2 * g) + 1.0 / LN2 < 2.0 * g + 1.0 / LN2
    )
    print(f"  [INFO] Granularity crossover vs (2g + 1/ln2)I: g >= {g_cross}")


def verify_size_biased_mgf(info: dict, h: float) -> float:
    """Compute E_{S ~ nu}[exp(u(S))] directly and assert <= 1."""
    p = info["p"]
    pc = info["pc"]
    I = info["I"]
    I_coords = info["I_coords"]
    n = len(I_coords)
    a = 2.0 * math.atanh(h)

    w = np.zeros(n, dtype=np.float64)
    for i in range(n):
        if I_coords[i] > 0:
            w[i] = -math.log(I_coords[i])

    mgf = 0.0
    for mask in range(1, len(p)):
        if p[mask] > 0:
            k = int(pc[mask])
            z = sum(w[i] for i in range(n) if (mask & (1 << i))) / k
            u = h * z - a * (k - 1)
            nu = (k * p[mask]) / I
            mgf += nu * math.exp(u)
    return mgf


def verify_exhaustive_n4():
    print("\n=== 2. Exhaustive Verification: All 65,534 Nonconstant n = 4 Boolean Functions ===")
    n = 4
    pc = popcount_table(n)
    idx = np.arange(1 << n, dtype=np.int32)
    max_ratio_t = {t: 0.0 for t in [1, 2, 3, 4]}
    max_thm2_ratio = 0.0
    max_mgf = 0.0
    checked = 0

    for tt in range(1, (1 << 16) - 1):
        vals = np.array([1.0 if ((tt >> b) & 1) else -1.0 for b in range(16)], dtype=np.float64)
        info = analyze_function(vals, n)
        I = info["I"]
        H = info["H"]
        M = info["M"]
        p = info["p"]
        nz = info["nz"]
        checked += 1

        # Granularity checks
        if info["s"] >= 2:
            assert info["g"] <= math.ceil(math.log2(info["s"])) - 1, f"GOSSW failed at tt={tt}"

        # Theorem 1 for t = 1, 2, 3, 4
        for t in [1, 2, 3, 4]:
            mask_le = nz & (pc <= t)
            H_le = float(-np.sum(p[mask_le] * np.log2(p[mask_le])))
            b = thm1_bound(t, I, 0.5)
            assert H_le <= b + 1e-11, f"Thm 1 failed at tt={tt}, t={t}"
            max_ratio_t[t] = max(max_ratio_t[t], H_le / I)

        # Theorem 2 (universal and zero-constant asymptotic)
        b2u = thm2_universal_bound(M, I)
        b2a = thm2_asymptotic_bound(M, I)
        assert H <= b2u + 1e-11, f"Thm 2 univ failed at tt={tt}"
        assert H <= b2a + 1e-11, f"Thm 2 asym failed at tt={tt}"
        if b2u > 0:
            max_thm2_ratio = max(max_thm2_ratio, H / b2u)

        # Check size-biased MGF <= 1 at h = 1/3 (delta = 1/2)
        mgf = verify_size_biased_mgf(info, 1.0 / 3.0)
        assert mgf <= 1.0 + 1e-11, f"MGF > 1 at tt={tt}: {mgf}"
        max_mgf = max(max_mgf, mgf)

        # Theorem 3 for t = 1, 2, 3
        for t in [1, 2, 3]:
            mask_gt = pc > t
            r = np.array([float(np.sum(p[mask_gt & ((idx & (1 << i)) != 0)])) for i in range(n)])
            tail_sum = sum(ri * math.log2(E / ri) for ri in r if ri > 0)
            I_gt = float(np.sum(r))
            jensen_tail = I_gt * math.log2(E * n / I_gt) if I_gt > 0 else 0.0
            b3_tight = thm1_bound(t, I, 0.5) + tail_sum
            b3_jensen = thm1_bound(t, I, 0.5) + jensen_tail
            assert H <= b3_tight + 1e-11, f"Thm 3 tight failed at tt={tt}, t={t}"
            assert b3_tight <= b3_jensen + 1e-11, f"Thm 3 Jensen failed at tt={tt}, t={t}"

    print(f"  [PASS] Checked all {checked:,} nonconstant n = 4 functions (0 violations)")
    for t in [1, 2, 3, 4]:
        print(f"    Thm 1 (t={t}): max H_<=t/I = {max_ratio_t[t]:.4f}  (bound = {thm1_bound(t, 1.0):.4f})")
    print(f"    Thm 2: max H / bound_univ = {max_thm2_ratio:.4f}")
    print(f"    Size-biased MGF (h=1/3): max E_nu[exp(u)] = {max_mgf:.6f} <= 1")


def make_and(k: int):
    vals = np.ones(1 << k, dtype=np.float64)
    vals[(1 << k) - 1] = -1.0
    return vals, k


def make_maj(k: int):
    pc = popcount_table(k)
    vals = np.where(pc > k // 2, -1.0, 1.0)
    return vals, k


def make_mux(addr_bits: int):
    n = addr_bits + (1 << addr_bits)
    idx = np.arange(1 << n, dtype=np.int32)
    addr = idx & ((1 << addr_bits) - 1)
    data = idx >> addr_bits
    out_bit = (data >> addr) & 1
    vals = np.where(out_bit == 1, -1.0, 1.0)
    return vals, n


def make_tribes(num_tribes: int, width: int):
    n = num_tribes * width
    idx = np.arange(1 << n, dtype=np.int32)
    mask_w = (1 << width) - 1
    hit = np.zeros(1 << n, dtype=bool)
    for j in range(num_tribes):
        block = (idx >> (j * width)) & mask_w
        hit |= (block == mask_w)
    vals = np.where(hit, -1.0, 1.0)
    return vals, n


def verify_structured_families():
    print("\n=== 3. Structured Boolean Function Families ===")
    families = [
        ("AND_4", *make_and(4)),
        ("AND_8", *make_and(8)),
        ("AND_12", *make_and(12)),
        ("MAJ_5", *make_maj(5)),
        ("MAJ_9", *make_maj(9)),
        ("MAJ_13", *make_maj(13)),
        ("MUX_2 (n=6)", *make_mux(2)),
        ("MUX_3 (n=11)", *make_mux(3)),
        ("Tribes(4x3)", *make_tribes(4, 3)),
    ]
    print(f"  {'Family':<13} {'I(f)':>7} {'H(f^2)':>7} {'M(f)':>6} {'Thm2_u':>8} {'Thm2_a':>8} {'Triv':>8} {'MGF(1/3)':>9}")
    for name, vals, n in families:
        info = analyze_function(vals, n)
        I, H, M = info["I"], info["H"], info["M"]
        b2u = thm2_universal_bound(M, I)
        b2a = thm2_asymptotic_bound(M, I)
        triv = (M + 1.0 / LN2) * I
        mgf = verify_size_biased_mgf(info, 1.0 / 3.0)
        assert H <= b2u + 1e-10
        assert H <= b2a + 1e-10
        assert mgf <= 1.0 + 1e-10
        for t in [1, 2, 3, 4]:
            mask_le = info["nz"] & (info["pc"] <= t)
            H_le = float(-np.sum(info["p"][mask_le] * np.log2(info["p"][mask_le])))
            assert H_le <= thm1_bound(t, I, 0.5) + 1e-10
        print(f"  {name:<13} {I:7.4f} {H:7.4f} {M:6.2f} {b2u:8.4f} {b2a:8.4f} {triv:8.4f} {mgf:9.6f}")
    print("  [PASS] All structured families verified (0 violations)")


if __name__ == "__main__":
    verify_analytic_lemmas()
    verify_exhaustive_n4()
    verify_structured_families()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")
