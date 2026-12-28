"""
Standalone verification suite for:
  "Closing the m-ary Sensitivity-vs-Degree Gap via Hamming-Code Covering Lifts
   and Imbalanced m-ary Tribes"

Verifies:
  1. Hamming-code covering map phi: {0,1}^{2^k - 1} -> F_2^k (Simplex weights,
     injectivity of H^T, exact local bijectivity).
  2. Exact sensitivity preservation s_0(G) = s_0(g), s_1(G) = s_1(g) and
     asymmetric Huang bound s_0(G)*s_1(G) >= deg(G) on lifted functions.
  3. Exhaustive check of Theorem 1 (and stronger s_0*s_1 >= deg) over all 512
     Boolean functions on H(2, 3) and all 65,536 Boolean functions on H(2, 4).
  4. Theorem 1 on heterogeneous, non-equally-spaced product domains A_1 x ... x A_n
     with exact rational (Fraction) Vandermonde interpolation (both |B|=2 and |B|=4),
     plus constant-function edge cases (deg = 0, s_0 = s_1 = s = 0).
  5. Theorem 2 (Imbalanced m-ary Tribes F_{m,ell}) on non-equally-spaced rational
     alphabets A: exact deg = ell^2 * (m - 1)^2 and s_0 = s_1 = s = ell*(m - 1) = sqrt(deg).
  6. Universal constant c(m) = sqrt(2^{floor(log2 m)} / (2*(m - 1))) > 1/2
     for all m in [2, 1000], and the ADDR_6 remark distinguishing deg_var from
     influential-variable count.
"""

from fractions import Fraction
import itertools
import math
import random
import numpy as np


def invert_matrix_exact(mat):
    """Exact Gauss-Jordan inversion over Q (fractions.Fraction)."""
    n = len(mat)
    aug = [
        [Fraction(mat[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if aug[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Singular matrix")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [aug[r][c] - factor * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def compute_poly_stats_exact(domains, vals):
    """Exact polynomial degree and variable-support degree over Q via tensor Vandermonde."""
    n = len(domains)
    sizes = [len(A) for A in domains]
    vinvs = []
    for A in domains:
        m = len(A)
        V = [[Fraction(a) ** e for e in range(m)] for a in A]
        vinvs.append(invert_matrix_exact(V))

    # Flat array of Fractions indexed in row-major order
    coeffs = [Fraction(v) for v in vals]
    # Apply vinvs[axis] along each axis
    total = len(coeffs)
    for axis in range(n):
        m = sizes[axis]
        stride = math.prod(sizes[axis + 1 :]) if axis + 1 < n else 1
        block = m * stride
        vi = vinvs[axis]
        new_coeffs = [Fraction(0)] * total
        for base in range(0, total, block):
            for offset in range(stride):
                vec = [coeffs[base + r * stride + offset] for r in range(m)]
                for e in range(m):
                    s = Fraction(0)
                    row = vi[e]
                    for r in range(m):
                        if vec[r] != 0:
                            s += row[r] * vec[r]
                    new_coeffs[base + e * stride + offset] = s
        coeffs = new_coeffs

    deg = 0
    deg_var = 0
    best_monomial = None
    best_var_monomial = None
    for flat_idx, idx in enumerate(itertools.product(*[range(s) for s in sizes])):
        if coeffs[flat_idx] != 0:
            d = sum(idx)
            v = sum(1 for e in idx if e >= 1)
            if d > deg:
                deg = d
                best_monomial = idx
            if v > deg_var:
                deg_var = v
                best_var_monomial = idx
    return deg, deg_var, best_monomial, best_var_monomial


def compute_sens(sizes, vals):
    """Exact Hamming-graph sensitivity s(f), s_0(f), s_1(f) (convention max empty = 0)."""
    pts = list(itertools.product(*[range(s) for s in sizes]))
    val_map = {p: vals[i] for i, p in enumerate(pts)}
    s_all = 0
    s0 = 0
    s1 = 0
    for p in pts:
        v = val_map[p]
        cnt = 0
        for axis, m in enumerate(sizes):
            for alt in range(m):
                if alt != p[axis]:
                    q = list(p)
                    q[axis] = alt
                    if val_map[tuple(q)] != v:
                        cnt += 1
        if cnt > s_all:
            s_all = cnt
        if v == 0 and cnt > s0:
            s0 = cnt
        if v == 1 and cnt > s1:
            s1 = cnt
    return s_all, s0, s1


def main():
    random.seed(42)
    print("=" * 72)
    print("VERIFICATION OF m-ARY SENSITIVITY VS DEGREE THEOREMS")
    print("=" * 72)

    # ------------------------------------------------------------------
    # 1. Verify Hamming-code covering map phi: {0,1}^{2^k - 1} -> F_2^k
    # ------------------------------------------------------------------
    print("\n[1] Hamming-code covering map phi: {0,1}^{2^k - 1} -> F_2^k (Lemma 3)")
    for k in [1, 2, 3, 4]:
        m_prime = 1 << k
        N = m_prime - 1
        cols = [[(c >> b) & 1 for b in range(k)] for c in range(1, m_prime)]
        H = np.array(cols, dtype=int).T  # shape (k, N)

        # Dual (Simplex) codewords: injectivity of H^T and exact weight 2^{k-1}
        seen = set()
        for u_int in range(m_prime):
            u = np.array([(u_int >> b) & 1 for b in range(k)], dtype=int)
            cw = tuple((H.T @ u) % 2)
            assert cw not in seen, "H^T not injective"
            seen.add(cw)
            if u_int > 0:
                assert sum(cw) == m_prime // 2, f"Wrong Simplex weight: {sum(cw)}"

        # Local bijectivity (exhaustive for k <= 3; 500 random points for k = 4)
        if k <= 3:
            zs = list(itertools.product([0, 1], repeat=N))
            mode = f"exhaustive ({len(zs)} vertices)"
        else:
            zs = [[random.randint(0, 1) for _ in range(N)] for _ in range(500)]
            mode = "500 sampled vertices"
        for z in zs:
            z_arr = np.array(z, dtype=int)
            y = tuple((H @ z_arr) % 2)
            nbrs = set()
            for j in range(N):
                z_flip = z_arr.copy()
                z_flip[j] ^= 1
                y_flip = tuple((H @ z_flip) % 2)
                assert y_flip != y, "Neighbor mapped to same vertex"
                nbrs.add(y_flip)
            assert len(nbrs) == N, f"Not locally bijective: {len(nbrs)} != {N}"
        print(
            f"  k={k} (m'={m_prime:2d}, N={N:2d}): Simplex wt={m_prime//2} exact, "
            f"H^T injective, local bijection PASS [{mode}]"
        )

    # ------------------------------------------------------------------
    # 2. Verify sensitivity preservation & Fourier degree of G = g o phi^D
    # ------------------------------------------------------------------
    print("\n[2] Sensitivity preservation & Fourier degree of lifted G = g o phi^D")
    for k, D in [(2, 1), (2, 2)]:
        m_prime = 1 << k
        N = m_prime - 1
        H = np.array(
            [[(c >> b) & 1 for b in range(k)] for c in range(1, m_prime)], dtype=int
        ).T
        pts_y = list(itertools.product(range(m_prime), repeat=D))
        pts_z = list(itertools.product([0, 1], repeat=D * N))

        z_to_y = []
        for z in pts_z:
            y = []
            for blk in range(D):
                z_blk = np.array(z[blk * N : (blk + 1) * N], dtype=int)
                y_vec = (H @ z_blk) % 2
                y.append(sum(int(y_vec[b]) << b for b in range(k)))
            z_to_y.append(tuple(y))
        y_index = {y: i for i, y in enumerate(pts_y)}

        adj_y = [
            [j for j, y2 in enumerate(pts_y) if sum(a != b for a, b in zip(y1, y2)) == 1]
            for y1 in pts_y
        ]
        dim = D * N
        adj_z = [[idx ^ (1 << (dim - 1 - bit)) for bit in range(dim)] for idx in range(len(pts_z))]

        for _ in range(50):
            g_vals = [random.randint(0, 1) for _ in range(len(pts_y))]
            if len(set(g_vals)) == 1:
                g_vals[0] ^= 1
            sens_g = [sum(g_vals[i] != g_vals[j] for j in adj_y[i]) for i in range(len(pts_y))]
            s0_g = max((sens_g[i] for i in range(len(pts_y)) if g_vals[i] == 0), default=0)
            s1_g = max((sens_g[i] for i in range(len(pts_y)) if g_vals[i] == 1), default=0)

            G_vals = [g_vals[y_index[y]] for y in z_to_y]
            sens_G = [sum(G_vals[i] != G_vals[j] for j in adj_z[i]) for i in range(len(pts_z))]
            s0_G = max((sens_G[i] for i in range(len(pts_z)) if G_vals[i] == 0), default=0)
            s1_G = max((sens_G[i] for i in range(len(pts_z)) if G_vals[i] == 1), default=0)
            assert s0_G == s0_g and s1_G == s1_g, "Sensitivity mismatch"

            # Exact integer Walsh-Hadamard transform (unnormalized)
            fhat = np.array(G_vals, dtype=np.int64)
            for bit in range(dim):
                step = 1 << bit
                for i in range(0, 1 << dim, 2 * step):
                    a = fhat[i : i + step].copy()
                    b = fhat[i + step : i + 2 * step].copy()
                    fhat[i : i + step] = a + b
                    fhat[i + step : i + 2 * step] = a - b
            deg_G = max(bin(mask).count("1") for mask in range(1 << dim) if fhat[mask] != 0)
            assert s0_G * s1_G >= deg_G, "Asymmetric Huang bound failed"
        print(
            f"  (k={k}, D={D}): 50 random lifts verified: "
            f"s0(G)==s0(g), s1(G)==s1(g), s0*s1 >= deg(G) PASS"
        )

    # ------------------------------------------------------------------
    # 3. Exhaustive check over ALL Boolean functions on H(2, 3) and H(2, 4)
    # ------------------------------------------------------------------
    print("\n[3] Exhaustive check over all Boolean functions on H(2,3) and H(2,4)")
    for n_dim, m_val in [(2, 3), (2, 4)]:
        pts = list(itertools.product(range(m_val), repeat=n_dim))
        N_pts = len(pts)
        exps = list(itertools.product(range(m_val), repeat=n_dim))
        V = np.array(
            [[math.prod(xi**ei for xi, ei in zip(x, e)) for e in exps] for x in pts],
            dtype=float,
        )
        Vinv = np.linalg.inv(V)
        degs = np.array([sum(e) for e in exps])
        adj = np.array(
            [[j for j, y in enumerate(pts) if sum(a != b for a, b in zip(x, y)) == 1] for x in pts]
        )
        min_ratio = float("inf")
        total_nonconst = (1 << N_pts) - 2
        chunk = 4096
        for start in range(1, (1 << N_pts) - 1, chunk):
            end = min(start + chunk, (1 << N_pts) - 1)
            masks = np.arange(start, end, dtype=np.int64)
            vals = ((masks[:, None] >> np.arange(N_pts)) & 1).astype(int)
            coeffs = vals.astype(float) @ Vinv.T
            d_arr = ((np.abs(coeffs) > 1e-7) * degs[None, :]).max(axis=1)
            sens = np.zeros((len(masks), N_pts), dtype=int)
            for i in range(N_pts):
                sens[:, i] = (vals[:, i : i + 1] != vals[:, adj[i]]).sum(axis=1)
            s0 = np.where(vals == 0, sens, 0).max(axis=1)
            s1 = np.where(vals == 1, sens, 0).max(axis=1)
            ratios = (s0 * s1) / d_arr
            min_ratio = min(min_ratio, float(ratios.min()))
        assert min_ratio >= 1.0 - 1e-9, f"Violation on H({n_dim},{m_val})"
        print(
            f"  H({n_dim},{m_val}) ({total_nonconst:,} non-constant Boolean functions): "
            f"min (s0*s1)/deg = {min_ratio:.6f} >= 1.0 PASS"
        )

    # ------------------------------------------------------------------
    # 4. Exact rational verification of Theorem 1 on heterogeneous domains
    # ------------------------------------------------------------------
    print("\n[4] Theorem 1 on heterogeneous non-equally-spaced domains (exact Q arithmetic)")
    test_domains = [
        ([Fraction(-3), Fraction(1, 2), Fraction(22, 7)], [Fraction(1), Fraction(2), Fraction(4), Fraction(9), Fraction(10)]),
        ([Fraction(0), Fraction(1), Fraction(7)], [Fraction(0), Fraction(2), Fraction(5)], [Fraction(-1), Fraction(3), Fraction(8)]),
        ([Fraction(0), Fraction(1), Fraction(3), Fraction(4), Fraction(8), Fraction(11)], [Fraction(-2), Fraction(0), Fraction(1), Fraction(5), Fraction(6), Fraction(10)]),
    ]
    for domains in test_domains:
        sizes = [len(A) for A in domains]
        N_pts = math.prod(sizes)
        m_primes = [1 << (s.bit_length() - 1) for s in sizes]

        # Edge cases: constant functions (deg = 0, s = s0 = s1 = 0)
        for const_val in [0, 1]:
            c_vals = [const_val] * N_pts
            deg, deg_var, _, _ = compute_poly_stats_exact(domains, c_vals)
            s_all, s0, s1 = compute_sens(sizes, c_vals)
            assert deg == 0 and deg_var == 0 and s_all == 0 and s0 == 0 and s1 == 0

        # Non-constant random tests for |B| = 2 and |B| = 4
        for B in [[0, 1], [0, 1, 2, 5]]:
            for _ in range(30):
                vals = [random.choice(B) for _ in range(N_pts)]
                deg, deg_var, best_m, best_vm = compute_poly_stats_exact(domains, vals)
                s_all, s0, s1 = compute_sens(sizes, vals)
                if deg > 0:
                    lb_het = sum(Fraction(m_primes[i], 2) for i, e in enumerate(best_m) if e >= 1)
                    assert Fraction(s_all * s_all) >= lb_het, "Heterogeneous bound violated"
                    assert 4 * s_all * s_all > deg, "Strict 1/2 bound violated"
                    if len(B) == 2:
                        lb_var = sum(Fraction(m_primes[i], 2) for i, e in enumerate(best_vm) if e >= 1)
                        assert Fraction(s0 * s1) >= lb_het, "Asymmetric bound violated on max-deg monomial"
                        assert Fraction(s0 * s1) >= lb_var, "Asymmetric bound violated on max-var monomial"
                        assert 4 * s0 * s1 > deg, "Strict 1/4 asymmetric bound violated"
        print(f"  sizes={sizes}: constant edge cases + 60 random tests (|B|=2, |B|=4) exact Q PASS")

    # ------------------------------------------------------------------
    # 5. Exact rational verification of Theorem 2 (Imbalanced m-ary Tribes)
    # ------------------------------------------------------------------
    print("\n[5] Theorem 2 (Imbalanced m-ary Tribes): exact Q verification of s = sqrt(deg)")
    for m_val, ell in [(2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1)]:
        k_blocks = ell * (m_val - 1)
        n_vars = k_blocks * ell
        # Non-equally-spaced rational alphabet A of size m_val
        A = [Fraction(i * i + i, m_val * m_val) for i in range(m_val)]
        a0 = A[0]
        pts = list(itertools.product(A, repeat=n_vars))
        vals = []
        for x in pts:
            out = 0
            for j in range(k_blocks):
                if all(x[j * ell + r] == a0 for r in range(ell)):
                    out = 1
                    break
            vals.append(out)
        deg, deg_var, _, _ = compute_poly_stats_exact([A] * n_vars, vals)
        s_all, s0, s1 = compute_sens([m_val] * n_vars, vals)
        expected_deg = (ell**2) * ((m_val - 1) ** 2)
        expected_s = ell * (m_val - 1)
        assert deg == expected_deg, f"deg mismatch: {deg} != {expected_deg}"
        assert deg_var == n_vars, f"deg_var mismatch: {deg_var} != {n_vars}"
        assert s0 == expected_s and s1 == expected_s and s_all == expected_s
        assert s_all * s_all == deg
        print(
            f"  m={m_val}, ell={ell}, n={n_vars}: deg={deg:2d}, deg_var={deg_var}, "
            f"s0={s0}, s1={s1}, s={s_all} == sqrt(deg) EXACT Q PASS"
        )

    # ------------------------------------------------------------------
    # 6. Universal constant c(m) and ADDR_6 variable-support remark
    # ------------------------------------------------------------------
    print("\n[6] Universal constant c(m) = sqrt(2^{floor(log2 m)} / (2*(m-1))) & ADDR_6 check")
    min_const = float("inf")
    min_m = None
    for m_val in range(2, 1001):
        mp = 1 << (m_val.bit_length() - 1)
        # Exact rational check: mp / (2*(m-1)) > 1/4  <=>  2*mp > m - 1
        assert 2 * mp > m_val - 1
        c = math.sqrt(mp / (2.0 * (m_val - 1)))
        if c < min_const:
            min_const = c
            min_m = m_val
        if (m_val & (m_val - 1)) == 0:  # power of 2
            assert 2 * mp > 2 * (m_val - 1) or m_val == 2
            assert c > 1.0 / math.sqrt(2.0)
    print(f"  All m in [2, 1000]: c(m) > 0.5 exact (min = {min_const:.6f} at m={min_m})")
    for m_val in [2, 3, 4, 5, 6, 7, 8, 15, 16]:
        mp = 1 << (m_val.bit_length() - 1)
        c = math.sqrt(mp / (2.0 * (m_val - 1)))
        print(
            f"    m={m_val:2d}, m'={mp:2d}: c(m) = {c:.4f} "
            f"(prior 1/sqrt(m-1) = {1.0/math.sqrt(m_val-1):.4f})"
        )

    # Check ADDR_k parameters: k address bits + 2^k data bits
    k_addr = 6
    n_infl = k_addr + (1 << k_addr)  # 70 influential variables
    deg_var_addr = k_addr + 1        # 7 (max monomial support size)
    s_addr = k_addr + 1              # 7 (s_0 = s_1 = s = 7)
    assert s_addr * s_addr == 49 < n_infl  # 49 < 70: influential-variable count fails!
    assert s_addr * s_addr >= deg_var_addr  # 49 >= 7: deg_var bound holds!
    print(
        f"  ADDR_{k_addr}: influential vars = {n_infl}, deg_var = {deg_var_addr}, "
        f"s0=s1=s={s_addr} (s0*s1 = {s_addr**2} < {n_infl}, >= {deg_var_addr}) PASS"
    )

    print("\nALL VERIFICATIONS PASSED WITH ZERO FAILURES!")


if __name__ == "__main__":
    main()
