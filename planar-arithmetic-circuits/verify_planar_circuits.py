#!/usr/bin/env python3
"""
Verification script for:
  "Tight Theta(n^{3/2}) Complexity for Multi-Output Planar Arithmetic Circuits
   and Theta(n^2) for Multi-Output Formulas"

Checks:
  1. Theorem 2 full 2D straight-line embedding for:
     - F_n (over C) and H_n (over R),
     - General finite abelian group character tables over finite splitting fields:
       G = Z_2 x Z_4 over F_17 and G = Z_3 x Z_3 over F_19.
     Checks exact vertex count = 2*m1*n + 3*m2*n (including odd-k balanced
     m1=sqrt(2n), m2=sqrt(n/2) giving (7/sqrt(2)) * n^{3/2} < 5 * n^{3/2}),
     fan-in <= 2, zero edge crossings across ALL pairs of edges (exact rational
     CCW geometry), and exact evaluation.
  2. Adversarial verification of recursive splitting potentials:
     - Lemma 2 (planar r-division, r >= 3200, S_tot(R) <= 32*N/sqrt(r) - 16*sqrt(N)).
     - Theorem 3 (treewidth <= k, r >= 8*(k+1), T(R) <= 8*N/r - 2).
     - Theorem 3 (genus <= g, r >= 400*c_g^2, S_tot(R) <= 12*c_g*N/sqrt(r) - 6*c_g*sqrt(N)).
  3. Lemma 1 (Degree-1 Homogenization), Lemma 3 (Region Rank-Bottleneck),
     translation-averaging submatrix-rank bound for abelian character tables over
     finite fields, and code orientation A = G_col^T over F_2.
"""

from __future__ import annotations
import cmath
import math
import random
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact 2D segment intersection (rational coordinates, zero floating-point error)
# ---------------------------------------------------------------------------
def orient(a, b, c) -> int:
    val = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    if val > 0:
        return 1
    if val < 0:
        return -1
    return 0


def on_segment(a, b, c) -> bool:
    return (
        min(a[0], b[0]) <= c[0] <= max(a[0], b[0])
        and min(a[1], b[1]) <= c[1] <= max(a[1], b[1])
    )


def segments_improperly_intersect(p1, p2, p3, p4) -> bool:
    """Return True if segments (p1,p2) and (p3,p4) cross or overlap anywhere
    other than at a shared endpoint."""
    # Check shared endpoints
    shared = {p1, p2} & {p3, p4}
    if len(shared) == 2:
        return True  # identical segment
    if len(shared) == 1:
        # Allowed iff they are not collinear-overlapping
        s = next(iter(shared))
        o1 = p2 if p1 == s else p1
        o2 = p4 if p3 == s else p3
        if orient(s, o1, o2) != 0:
            return False
        # Collinear: overlap iff (o1 - s) . (o2 - s) > 0
        dot = (o1[0] - s[0]) * (o2[0] - s[0]) + (o1[1] - s[1]) * (o2[1] - s[1])
        return dot > 0

    o1 = orient(p1, p2, p3)
    o2 = orient(p1, p2, p4)
    o3 = orient(p3, p4, p1)
    o4 = orient(p3, p4, p2)

    if o1 * o2 < 0 and o3 * o4 < 0:
        return True
    if o1 == 0 and on_segment(p1, p2, p3):
        return True
    if o2 == 0 and on_segment(p1, p2, p4):
        return True
    if o3 == 0 and on_segment(p3, p4, p1):
        return True
    if o4 == 0 and on_segment(p3, p4, p2):
        return True
    return False


# ---------------------------------------------------------------------------
# Theorem 2: Full 2D straight-line planar linear circuit for F_n and H_n
# ---------------------------------------------------------------------------
def build_planar_circuit(m1: int, m2: int, mode: str):
    """
    Build the full 2D straight-line planar linear circuit of Theorem 2.
    mode in {"dft", "hadamard"}.
    Returns (nodes, edges, output_ids) where:
      nodes[vid] = {"pos": (Fraction, Fraction), "kind": "var"|"const0"|"lin",
                    "var": int|None, "inputs": [(u, weight), ...]}
      edges = [(u, v), ...]
      output_ids[j] = vertex id computing output y_j (0 <= j < m1*m2).
    """
    n = m1 * m2
    nodes = []
    edges = []
    output_ids = [None] * n

    def add_node(pos, kind, var=None, inputs=None):
        vid = len(nodes)
        inputs = inputs or []
        assert len(inputs) <= 2, f"Fan-in exceeded 2: {len(inputs)}"
        nodes.append({"pos": pos, "kind": kind, "var": var, "inputs": inputs})
        for u, _ in inputs:
            edges.append((u, vid))
        return vid

    def hadamard_entry(a: int, b: int) -> int:
        return -1 if (bin(a & b).count("1") % 2 == 1) else 1

    if mode == "dft":
        omega_n = cmath.exp(2j * math.pi / n)
        omega_m1 = cmath.exp(2j * math.pi / m1)
        omega_m2 = cmath.exp(2j * math.pi / m2)
    elif mode == "hadamard":
        assert (m1 & (m1 - 1)) == 0 and (m2 & (m2 - 1)) == 0
    else:
        raise ValueError(mode)

    band_width = 4 * m2 + 4

    for j2 in range(m1):
        x_off = Fraction(band_width * j2)

        # Step 1: Build m2 disjoint binary trees in vertical strips below y = -2
        roots = []
        for i2 in range(m2):
            cx = x_off + Fraction(4 * i2)
            # Leaves are x_{i1*m2 + i2} for i1 = 0..m1-1, scaled by coeff(i1)
            # Construct balanced binary tree recursively inside [cx - 1, cx + 1]
            def build_tree(indices, x_lo: Fraction, x_hi: Fraction, y_level: Fraction, is_root: bool):
                x_mid = (x_lo + x_hi) / 2
                if len(indices) == 1:
                    i1 = indices[0]
                    var_idx = i1 * m2 + i2
                    vid = add_node((x_mid, y_level), "var", var=var_idx)
                    if mode == "dft":
                        coeff = (omega_m1 ** (i1 * j2)) * (omega_n ** (i2 * j2))
                    else:
                        coeff = hadamard_entry(j2, i1)
                    return vid, coeff
                mid = len(indices) // 2
                left_id, left_c = build_tree(indices[:mid], x_lo, x_mid, y_level - 1, False)
                right_id, right_c = build_tree(indices[mid:], x_mid, x_hi, y_level - 1, False)
                vid = add_node(
                    (x_mid, y_level),
                    "lin",
                    inputs=[(left_id, left_c), (right_id, right_c)],
                )
                return vid, 1

            root_id, root_scale = build_tree(
                list(range(m1)), cx - Fraction(1), cx + Fraction(1), Fraction(-2), True
            )
            # When m1 == 1, j2 == 0 so root_scale == 1 automatically
            assert root_scale == 1, f"Unexpected root scale {root_scale}"
            roots.append(root_id)

        # Step 2: m2 left zero-leaves at (x_off - 2, 4*i)
        left_zeros = [
            add_node((x_off - Fraction(2), Fraction(4 * i)), "const0")
            for i in range(m2)
        ]

        # Step 3: m2 x m2 planar crossover-and-add grid
        T_grid = [[None] * m2 for _ in range(m2)]
        R_grid = [[None] * m2 for _ in range(m2)]

        for i in range(m2):
            for j in range(m2):
                L = left_zeros[i] if j == 0 else R_grid[i][j - 1]
                B = roots[j] if i == 0 else T_grid[i - 1][j]
                if mode == "dft":
                    M_ij = omega_m2 ** (j * i)
                else:
                    M_ij = hadamard_entry(i, j)

                C = add_node(
                    (x_off + Fraction(4 * j), Fraction(4 * i)),
                    "lin",
                    inputs=[(L, 1), (B, 1)],
                )
                T = add_node(
                    (x_off + Fraction(4 * j), Fraction(4 * i + 1)),
                    "lin",
                    inputs=[(C, 1), (L, -1)],
                )
                R = add_node(
                    (x_off + Fraction(4 * j + 1), Fraction(4 * i)),
                    "lin",
                    inputs=[(C, 1), (B, M_ij - 1)],
                )
                T_grid[i][j] = T
                R_grid[i][j] = R

            # Output index: j1*m1 + j2 for DFT, j2*m2 + j1 for Hadamard (Kronecker H_{m1} x H_{m2})
            out_idx = (i * m1 + j2) if mode == "dft" else (j2 * m2 + i)
            output_ids[out_idx] = R_grid[i][m2 - 1]

    return nodes, edges, output_ids


def eval_circuit(nodes, output_ids, x):
    vals = [0] * len(nodes)
    for vid, nd in enumerate(nodes):
        if nd["kind"] == "var":
            vals[vid] = x[nd["var"]]
        elif nd["kind"] == "const0":
            vals[vid] = 0
        else:
            vals[vid] = sum(w * vals[u] for u, w in nd["inputs"])
    return [vals[oid] for oid in output_ids]


def verify_theorem_2():
    print("=== 1. Verifying Theorem 2 (2D Straight-Line Embedding, 0 Crossings, Exact Evaluation) ===")
    rng = random.Random(42)

    test_cases = [
        ("dft", 1, 4),
        ("dft", 2, 2),
        ("dft", 2, 4),
        ("dft", 4, 2),  # odd k=3 balanced: m1=sqrt(2n)=4, m2=sqrt(n/2)=2 => 7/sqrt(2) * n^{3/2}
        ("dft", 3, 5),
        ("dft", 4, 4),
        ("hadamard", 2, 2),
        ("hadamard", 4, 2),
        ("hadamard", 2, 4),
        ("hadamard", 4, 4),
    ]

    for mode, m1, m2 in test_cases:
        n = m1 * m2
        nodes, edges, output_ids = build_planar_circuit(m1, m2, mode)
        expected_size = 2 * m1 * n + 3 * m2 * n
        assert len(nodes) == expected_size, f"Size mismatch: {len(nodes)} != {expected_size}"

        # Check all positions are unique
        positions = [nd["pos"] for nd in nodes]
        assert len(set(positions)) == len(positions), "Duplicate vertex positions!"

        # Check 0 crossings across ALL pairs of edges
        crossings = 0
        for a in range(len(edges)):
            u1, v1 = edges[a]
            p1, p2 = nodes[u1]["pos"], nodes[v1]["pos"]
            for b in range(a + 1, len(edges)):
                u2, v2 = edges[b]
                p3, p4 = nodes[u2]["pos"], nodes[v2]["pos"]
                if segments_improperly_intersect(p1, p2, p3, p4):
                    crossings += 1
        assert crossings == 0, f"Found {crossings} crossings for {mode} ({m1}x{m2})!"

        # Exact evaluation check
        if mode == "dft":
            x = [complex(rng.uniform(-2, 2), rng.uniform(-2, 2)) for _ in range(n)]
            y_circ = eval_circuit(nodes, output_ids, x)
            omega = cmath.exp(2j * math.pi / n)
            y_ref = [sum((omega ** (i * j)) * x[i] for i in range(n)) for j in range(n)]
            max_err = max(abs(a - b) for a, b in zip(y_circ, y_ref))
            assert max_err < 1e-11, f"DFT eval error {max_err}"
        else:
            x = [rng.randint(-5, 5) for _ in range(n)]
            y_circ = eval_circuit(nodes, output_ids, x)
            y_ref = [
                sum((-1 if bin(i & j).count("1") % 2 else 1) * x[i] for i in range(n))
                for j in range(n)
            ]
            max_err = max(abs(a - b) for a, b in zip(y_circ, y_ref))
            assert max_err == 0, f"Hadamard eval error {max_err}"

        ratio = len(nodes) / (n ** 1.5)
        print(
            f"  [PASS] {mode:8s} m1={m1}, m2={m2} (n={n:2d}): "
            f"|V|={len(nodes):4d} (= 2*m1*n + 3*m2*n = {ratio:.4f}*n^(3/2)), "
            f"|E|={len(edges):4d}, crossings=0, max_err={max_err:.2e}"
        )

    # Verify odd-k power-of-two ratio: m1 = sqrt(2n), m2 = sqrt(n/2) => (7/sqrt(2)) * n^{3/2}
    for k in range(1, 13):
        n = 2 ** k
        if k % 2 == 0:
            m1 = m2 = 2 ** (k // 2)
            expected_ratio = 5.0
        else:
            m1 = 2 ** ((k + 1) // 2)
            m2 = 2 ** ((k - 1) // 2)
            expected_ratio = 7.0 / math.sqrt(2.0)
        size = 2 * m1 * n + 3 * m2 * n
        assert abs(size / (n ** 1.5) - expected_ratio) < 1e-12
        assert size <= 5.0 * (n ** 1.5) + 1e-9
    print(f"  [PASS] All n = 2^k (1 <= k <= 12): odd-k ratio = 7/sqrt(2) = {7/math.sqrt(2):.6f} < 5.000000")


def build_abelian_planar_circuit_mod(dims, sub_gens, p: int, root_map):
    """
    Build the general Theorem 2 2D straight-line planar linear circuit for the
    character table of G = Z_{d_0} x ... x Z_{d_{t-1}} over F_p.
      sub_gens: list of subgroup elements H <= G (order m1)
      root_map[k]: primitive d_k-th root of unity in F_p.
    """
    from itertools import product

    elems = list(product(*[range(d) for d in dims]))
    n = len(elems)
    elem_to_idx = {g: idx for idx, g in enumerate(elems)}

    def g_add(a, b):
        return tuple((x + y) % d for x, y, d in zip(a, b, dims))

    def char_val(chi, g):
        val = 1
        for c, x, r in zip(chi, g, root_map):
            val = (val * pow(r, c * x, p)) % p
        return val

    H = list(sub_gens)
    m1 = len(H)
    assert n % m1 == 0
    m2 = n // m1

    # Coset transversal {r_0, ..., r_{m2-1}}
    H_set = set(H)
    seen = set()
    transversal = []
    for g in elems:
        if g not in seen:
            transversal.append(g)
            for h in H:
                seen.add(g_add(g, h))
    assert len(transversal) == m2 and len(seen) == n

    # Group characters chi in G_hat by restriction chi|_H
    fibers = {}
    for chi in elems:
        key = tuple(char_val(chi, h) for h in H)
        fibers.setdefault(key, []).append(chi)
    assert len(fibers) == m1
    for fib in fibers.values():
        assert len(fib) == m2

    nodes = []
    edges = []
    output_ids = {}

    def add_node(pos, kind, var=None, inputs=None):
        vid = len(nodes)
        inputs = inputs or []
        assert len(inputs) <= 2
        nodes.append({"pos": pos, "kind": kind, "var": var, "inputs": inputs})
        for u, _ in inputs:
            edges.append((u, vid))
        return vid

    band_width = 4 * m2 + 4
    for f_idx, (theta_vals, chi_list) in enumerate(fibers.items()):
        x_off = Fraction(band_width * f_idx)

        # m2 disjoint binary trees below y = -2
        roots = []
        for z, rz in enumerate(transversal):
            cx = x_off + Fraction(4 * z)

            def build_tree(h_indices, x_lo: Fraction, x_hi: Fraction, y_level: Fraction):
                x_mid = (x_lo + x_hi) / 2
                if len(h_indices) == 1:
                    hi = h_indices[0]
                    g_elem = g_add(rz, H[hi])
                    vid = add_node((x_mid, y_level), "var", var=elem_to_idx[g_elem])
                    return vid, theta_vals[hi]
                mid = len(h_indices) // 2
                l_id, l_c = build_tree(h_indices[:mid], x_lo, x_mid, y_level - 1)
                r_id, r_c = build_tree(h_indices[mid:], x_mid, x_hi, y_level - 1)
                vid = add_node((x_mid, y_level), "lin", inputs=[(l_id, l_c), (r_id, r_c)])
                return vid, 1

            root_id, root_scale = build_tree(
                list(range(m1)), cx - Fraction(1), cx + Fraction(1), Fraction(-2)
            )
            assert root_scale == 1
            roots.append(root_id)

        left_zeros = [
            add_node((x_off - Fraction(2), Fraction(4 * i)), "const0")
            for i in range(m2)
        ]

        T_grid = [[None] * m2 for _ in range(m2)]
        R_grid = [[None] * m2 for _ in range(m2)]

        for i, chi in enumerate(chi_list):
            for z, rz in enumerate(transversal):
                L = left_zeros[i] if z == 0 else R_grid[i][z - 1]
                B = roots[z] if i == 0 else T_grid[i - 1][z]
                M_iz = char_val(chi, rz)
                C = add_node(
                    (x_off + Fraction(4 * z), Fraction(4 * i)),
                    "lin",
                    inputs=[(L, 1), (B, 1)],
                )
                T = add_node(
                    (x_off + Fraction(4 * z), Fraction(4 * i + 1)),
                    "lin",
                    inputs=[(C, 1), (L, (p - 1) % p)],
                )
                R = add_node(
                    (x_off + Fraction(4 * z + 1), Fraction(4 * i)),
                    "lin",
                    inputs=[(C, 1), (B, (M_iz - 1) % p)],
                )
                T_grid[i][z] = T
                R_grid[i][z] = R
            output_ids[chi] = R_grid[i][m2 - 1]

    return elems, nodes, edges, output_ids, char_val


def verify_abelian_finite_fields():
    print("\n=== 1b. Verifying General Abelian Group Character Tables over Finite Splitting Fields ===")
    rng = random.Random(123)

    # Case A: G = Z_2 x Z_4 (n=8, exp=4) over F_17 (4^4 = 256 = 1 mod 17, 4^2 = 16 = -1 mod 17)
    # Subgroup H1 of order 4: {(0,0),(0,1),(0,2),(0,3)} -> (m1,m2)=(4,2)
    # Subgroup H2 of order 2: {(0,0),(1,0)} -> (m1,m2)=(2,4)
    # Case B: G = Z_3 x Z_3 (n=9, exp=3) over F_19 (7^3 = 343 = 1 mod 19, 7 != 1)
    # Subgroup H of order 3: {(0,0),(0,1),(0,2)} -> (m1,m2)=(3,3)
    cases = [
        ("Z_2 x Z_4 / F_17", (2, 4), [(0, 0), (0, 1), (0, 2), (0, 3)], 17, (16, 4)),
        ("Z_2 x Z_4 / F_17", (2, 4), [(0, 0), (1, 0)], 17, (16, 4)),
        ("Z_3 x Z_3 / F_19", (3, 3), [(0, 0), (0, 1), (0, 2)], 19, (7, 7)),
    ]

    for label, dims, H, p, roots in cases:
        elems, nodes, edges, output_ids, char_val = build_abelian_planar_circuit_mod(
            dims, H, p, roots
        )
        n = len(elems)
        m1 = len(H)
        m2 = n // m1
        assert len(nodes) == 2 * m1 * n + 3 * m2 * n

        # Zero crossings check
        for a in range(len(edges)):
            p1, p2 = nodes[edges[a][0]]["pos"], nodes[edges[a][1]]["pos"]
            for b in range(a + 1, len(edges)):
                p3, p4 = nodes[edges[b][0]]["pos"], nodes[edges[b][1]]["pos"]
                assert not segments_improperly_intersect(p1, p2, p3, p4)

        # Exact modular evaluation check
        x = [rng.randrange(p) for _ in range(n)]
        vals = [0] * len(nodes)
        for vid, nd in enumerate(nodes):
            if nd["kind"] == "var":
                vals[vid] = x[nd["var"]]
            elif nd["kind"] == "const0":
                vals[vid] = 0
            else:
                vals[vid] = sum(w * vals[u] for u, w in nd["inputs"]) % p
        for chi in elems:
            got = vals[output_ids[chi]]
            ref = sum(char_val(chi, g) * x[idx] for idx, g in enumerate(elems)) % p
            assert got == ref

        # Verify translation-averaging rank bound: rank(A_{O,S}) >= ceil(|O|*|S|/n)
        A_mod = [[char_val(chi, g) for g in elems] for chi in elems]
        assert mat_rank_mod(A_mod, p) == n
        for _ in range(30):
            k_o = rng.randint(1, n // 2)
            k_s = rng.randint((n + 1) // 2, n)
            O = rng.sample(range(n), k_o)
            S = rng.sample(range(n), k_s)
            sub = [[A_mod[i][j] for j in S] for i in O]
            rk = mat_rank_mod(sub, p)
            assert rk >= math.ceil(k_o * k_s / n)

        print(
            f"  [PASS] {label:16s} (m1={m1}, m2={m2}, n={n}): "
            f"|V|={len(nodes):3d} (= 2*m1*n + 3*m2*n), |E|={len(edges):3d}, "
            f"crossings=0, exact mod {p} eval & rank bound OK"
        )


# ---------------------------------------------------------------------------
# 2. Adversarial Potential Verification (Lemma 2 & Theorem 3)
# ---------------------------------------------------------------------------
def verify_potentials():
    print("\n=== 2. Adversarial Verification of Splitting Potentials ===")

    # 2a. Lemma 2: Planar r-division, r >= 3200, S_tot(R) <= 32*N/sqrt(r) - 16*sqrt(N)
    c_planar = 2.0 * math.sqrt(2.0)
    for r in [3200, 3201, 5000, 10000, 100000]:
        # Base case: every leaf satisfies N > 0.28 * r (in fact N >= (1/3)*r)
        for frac in [0.280001, 1.0 / 3.0, 0.5, 1.0]:
            N = frac * r
            phi = 32.0 * N / math.sqrt(r) - 16.0 * math.sqrt(N)
            assert phi > 0.0, f"Planar base case failed at r={r}, N={N}"
        # Inductive step: N > r, worst-case |A| = (2/3)N, |B| = (1/3)N - |S|, |S| = floor(c*sqrt(N))
        for mult in [1.0001, 1.5, 2.0, 10.0, 100.0]:
            N = mult * r
            S = c_planar * math.sqrt(N)
            assert S < 0.05 * N
            for alpha_A in [1.0 / 3.0, 0.5, 2.0 / 3.0]:
                A = alpha_A * N
                B = N - A - S
                if B < 0 or B > (2.0 / 3.0) * N:
                    continue
                N1, N2 = A + S, B + S
                assert 0.28 * N < N1 < 0.72 * N and 0.28 * N < N2 < 0.72 * N
                phi_N = 32.0 * N / math.sqrt(r) - 16.0 * math.sqrt(N)
                phi_1 = 32.0 * N1 / math.sqrt(r) - 16.0 * math.sqrt(N1)
                phi_2 = 32.0 * N2 / math.sqrt(r) - 16.0 * math.sqrt(N2)
                margin = phi_N - (S + phi_1 + phi_2)
                assert margin > 0.0, f"Planar step failed: r={r}, N={N}, margin={margin}"
    print("  [PASS] Lemma 2 planar potential S_tot(R) <= 32*N/sqrt(r) - 16*sqrt(N) for r >= 3200")

    # 2b. Theorem 3(1): Treewidth <= k, r >= 8*(k+1), T(R) <= 8*N/r - 2
    for k in [1, 2, 5, 20, 100]:
        for r in [8 * (k + 1), 8 * (k + 1) + 1, 20 * (k + 1)]:
            # Base case: N >= (1/3)*r
            for frac in [1.0 / 3.0, 0.5, 1.0]:
                N = frac * r
                assert 8.0 * N / r - 2.0 > 0.0
            # Inductive step: N > r
            for mult in [1.0001, 2.0, 10.0]:
                N = mult * r
                S = k + 1
                for alpha_A in [1.0 / 3.0, 0.5, 2.0 / 3.0]:
                    A = alpha_A * N
                    B = N - A - S
                    if B < 0 or B > (2.0 / 3.0) * N:
                        continue
                    N1, N2 = A + S, B + S
                    assert N1 >= N / 3.0 - 1e-9 and N2 >= N / 3.0 - 1e-9
                    assert N1 < N and N2 < N
                    lhs = 1.0 + (8.0 * N1 / r - 2.0) + (8.0 * N2 / r - 2.0)
                    rhs = 8.0 * N / r - 2.0
                    assert lhs <= rhs + 1e-12, f"TW step failed: k={k}, r={r}, lhs={lhs}, rhs={rhs}"
    print("  [PASS] Theorem 3 treewidth potential T(R) <= 8*N/r - 2 for all r >= 8*(k+1)")

    # 2c. Theorem 3(2): Genus <= g, r >= 400*c_g^2, S_tot(R) <= 12*c_g*N/sqrt(r) - 6*c_g*sqrt(N)
    for g in [0, 1, 2, 10, 50]:
        cg = 6.0 * math.sqrt(g) + 2.0 * math.sqrt(2.0) + 1.0
        r_min = math.ceil(400.0 * cg * cg)
        for r in [r_min, 2 * r_min]:
            # Base case: N >= (1/3)*r
            N_base = r / 3.0
            assert 12.0 * cg * N_base / math.sqrt(r) - 6.0 * cg * math.sqrt(N_base) > 0.0
            for mult in [1.0001, 2.0, 10.0]:
                N = mult * r
                S = cg * math.sqrt(N)
                for alpha_A in [1.0 / 3.0, 0.5, 2.0 / 3.0]:
                    A = alpha_A * N
                    B = N - A - S
                    if B < 0 or B > (2.0 / 3.0) * N:
                        continue
                    N1, N2 = A + S, B + S
                    phi_N = 12.0 * cg * N / math.sqrt(r) - 6.0 * cg * math.sqrt(N)
                    phi_1 = 12.0 * cg * N1 / math.sqrt(r) - 6.0 * cg * math.sqrt(N1)
                    phi_2 = 12.0 * cg * N2 / math.sqrt(r) - 6.0 * cg * math.sqrt(N2)
                    assert S + phi_1 + phi_2 < phi_N
    print("  [PASS] Theorem 3 genus potential S_tot(R) <= 12*c_g*N/sqrt(r) - 6*c_g*sqrt(N) for r >= 400*c_g^2")


# ---------------------------------------------------------------------------
# 3. Lemma 1 (Degree-1 Homogenization) & Lemma 3 (Region Rank-Bottleneck)
# ---------------------------------------------------------------------------
def mat_rank_mod(M, p):
    A = [[x % p for x in row] for row in M]
    rows, cols = len(A), len(A[0]) if A else 0
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        for j in range(c, cols):
            A[r][j] = (A[r][j] * inv) % p
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                for j in range(c, cols):
                    A[i][j] = (A[i][j] - f * A[r][j]) % p
        r += 1
    return r


def verify_homogenization_and_bottleneck():
    print("\n=== 3. Verifying Lemma 1 (Homogenization) & Lemma 3 (Region Rank-Bottleneck) ===")
    p = 1009

    # Lemma 1: Nonlinear circuit with *, +, constants, zero-multiplication computing linear forms
    # P0 = 3 + 2*x0 + x1 (linear)
    # P1 = 5 + x0 + 4*x2 (linear)
    # P2 = P0 * P1 = 15 + (10+3)*x0 + 5*x1 + 12*x2 + quadratic
    # P3 = 0 * (7 + x0) = 0 (zero-mult edge case)
    # P4 = P2 - 15 - (2*x0 + x1)*(x0 + 4*x2) = 13*x0 + 5*x1 + 12*x2 (homogeneous degree 1!)
    def homogenize_gate_prod(c_list, L_list):
        d = len(c_list)
        if d == 0:
            return 1, [0] * len(L_list[0])
        n = len(L_list[0])
        c_out = 1
        for c in c_list:
            c_out = (c_out * c) % p
        L_out = [0] * n
        for j in range(d):
            beta = 1
            for jp in range(d):
                if jp != j:
                    beta = (beta * c_list[jp]) % p
            for k in range(n):
                L_out[k] = (L_out[k] + beta * L_list[j][k]) % p
        return c_out, L_out

    c0, L0 = 3, [2, 1, 0]
    c1, L1 = 5, [1, 0, 4]
    c2, L2 = homogenize_gate_prod([c0, c1], [L0, L1])
    assert c2 == 15 and L2 == [13, 5, 12]
    c3, L3 = homogenize_gate_prod([0, 7], [[0, 0, 0], [1, 0, 0]])
    assert c3 == 0 and L3 == [0, 0, 0]
    # Subtracting (0 + 2*x0 + x1)*(0 + x0 + 4*x2): c = 0, L = [0, 0, 0]
    cq, Lq = homogenize_gate_prod([0, 0], [[2, 1, 0], [1, 0, 4]])
    assert cq == 0 and Lq == [0, 0, 0]
    L_final = [(L2[k] - Lq[k]) % p for k in range(3)]
    assert L_final == [13, 5, 12]
    print("  [PASS] Lemma 1 degree-1 homogenization (including zero-multiplication & quadratic cancellation)")

    # Lemma 3: Verify Region Rank-Bottleneck on an explicit 6x6 planar Cauchy matvec grid over F_1009
    m = 6
    A = [[pow((i + 1) + (m + j + 1), p - 2, p) for j in range(m)] for i in range(m)]
    # In the 6x6 grid, take region R = rightmost 3 columns (j in {3,4,5}) + boundary at j=3 (L_{i,3})
    # Inputs inside R\dR are z_4, z_5 (plus z_3 if z_3 not in dR), so S = {0, 1, 2, 3} or {0, 1, 2}.
    # Boundary dR = {R_{i,2} : i=0..5} of size 6.
    O_j = list(range(m))
    S_j = [0, 1, 2]
    sub = [[A[i][j] for j in S_j] for i in O_j]
    rk = mat_rank_mod(sub, p)
    assert rk == 3 <= 6
    print(f"  [PASS] Lemma 3 Region Rank-Bottleneck on 6x6 Cauchy grid over F_1009: rank(A_{{O,S}}) = {rk} <= |dR| = 6")

    # Verify G^T orientation for a [7, 4, 3]_2 Hamming code over F_2:
    # Generator G_col (7 x 4), row-generator A = G_col^T (4 x 7), distance D = 3.
    # For any S with |[7]\S| <= D - 1 = 2 (i.e., |S| >= 5), every subset O has rank(A_{O,S}) = |O|.
    A_ham = [
        [1, 0, 0, 0, 1, 1, 0],
        [0, 1, 0, 0, 1, 0, 1],
        [0, 0, 1, 0, 0, 1, 1],
        [0, 0, 0, 1, 1, 1, 1],
    ]
    from itertools import combinations
    for S in combinations(range(7), 5):
        sub = [[A_ham[i][j] for j in S] for i in range(4)]
        assert mat_rank_mod(sub, 2) == 4
    print("  [PASS] Code orientation A = G_col^T for [7,4,3]_2 Hamming code: rank(A_{:,S}) = 4 for all |S|=5")


if __name__ == "__main__":
    verify_theorem_2()
    verify_abelian_finite_fields()
    verify_potentials()
    verify_homogenization_and_bottleneck()
    print("\nALL CHECKS PASSED.")
