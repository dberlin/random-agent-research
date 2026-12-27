#!/usr/bin/env python3
"""
Independent computational verification for:
  "A (5/2 - o(1))n Full-Basis Circuit Lower Bound for Binary-Encoded 3-SAT"

Checks performed:
  1. Exhaustive B2 truth-table checks:
     - (M2): all 10x10 non-degenerate B2 pairs (g1, g2) for g2(x, g1(x, u)).
     - (M3): all 32 opposite-controlling U2 pairs g1(x, u) -> g2(x, g1).
     - Subcase 5a: all 64 polarity combinations of g1(x,y), g2(x,u), g3(g1,g2).
  2. Exhaustive DAG enumeration for Subcase 5c:
     - All acyclic topologies on T U S_wire with t >= 3, s_w >= 1, t + s_w <= 5.
  3. Exact probabilistic union + Markov bound for sparse gadget h: {0,1}^u -> {0,1}
     (t = 1, u = w - 1, k = 2*ceil(log2 u) + 4, p = 1/u) with odd Hamming weight,
     4-mixedness, one-sided 3-coordinate 1-witnesses, simultaneous 3-coordinate
     0-witnesses, and 3u|S0| <= 2m across all w in [30, 200].
  4. Exact finite-parameter arithmetic check for the -12*m*ceil(log2 w) - 69*m
     lower-order bound across all integers w in [30, 200].
  5. End-to-end prefix-safe 0^{t-1}1 3-SAT embedding test (w=4, t=2, w'=2,
     2 free clauses, N=12 bits, 4096 inputs) against an exact brute-force
     3-SAT solver and exact F2 Mobius transform (ANF degree = 12).
"""

import itertools
import math
import sys


def nondeg_b2_gates():
    """Return list of (tt_int, tt_tuple, phi_weight) for all 10 non-degenerate B2 gates.
    tt_tuple is indexed by (a, b) in [(0,0), (0,1), (1,0), (1,1)].
    """
    gates = []
    for tt in range(16):
        b = tuple((tt >> i) & 1 for i in range(4))
        dep_a = (b[0], b[1]) != (b[2], b[3])
        dep_b = (b[0], b[2]) != (b[1], b[3])
        if dep_a and dep_b:
            phi = 2 if sum(b) == 2 else 1
            gates.append((tt, b, phi))
    assert len(gates) == 10
    assert sum(1 for _, _, w in gates if w == 1) == 8
    assert sum(1 for _, _, w in gates if w == 2) == 2
    return gates


def phi_cost(b):
    """Phi-cost of a 2-input truth table b = (f(0,0), f(0,1), f(1,0), f(1,1))."""
    dep_a = (b[0], b[1]) != (b[2], b[3])
    dep_b = (b[0], b[2]) != (b[1], b[3])
    if not dep_a or not dep_b:
        return 0
    return 2 if sum(b) == 2 else 1


def u2(a, b, c1, c2, c3):
    return ((a ^ c1) & (b ^ c2)) ^ c3


def check_1_gate_identities():
    gates = nondeg_b2_gates()

    # (M2): g2(x, g1(x, u)) always has phi_cost <= phi(g2) < phi(g1) + phi(g2)
    m2_fails = 0
    for _, b1, phi1 in gates:
        for _, b2, phi2 in gates:
            comp = tuple(b2[2 * x + b1[2 * x + u]] for x in (0, 1) for u in (0, 1))
            if phi_cost(comp) > phi2:
                m2_fails += 1
    assert m2_fails == 0, f"(M2) failed on {m2_fails} pairs"

    # (M3): opposite-controlling U2 gates g1(x, u) -> g2(x, g1) never depend on u
    u2_gates = [g for g in gates if g[2] == 1]

    def ctrl_x(b):
        if b[0] == b[1]:
            return 0
        if b[2] == b[3]:
            return 1
        raise ValueError("Not a U2 gate")

    m3_checked = 0
    m3_fails = 0
    for _, b1, _ in u2_gates:
        for _, b2, _ in u2_gates:
            if ctrl_x(b1) != ctrl_x(b2):
                m3_checked += 1
                comp = tuple(b2[2 * x + b1[2 * x + u]] for x in (0, 1) for u in (0, 1))
                if comp[0] != comp[1] or comp[2] != comp[3]:
                    m3_fails += 1
    assert m3_checked == 32 and m3_fails == 0, f"(M3) checked={m3_checked}, fails={m3_fails}"

    # Subcase 5a: 64 polarities of g1(x,y), g2(x,u), g3(g1,g2) with opposite ctrl for x
    # and non-controlling killed constants into g3; setting y to non-ctrl of g1 yields
    # a single U2 gate (phi_cost == 1, never XOR/XNOR).
    s5a_checked = 0
    s5a_non_u2 = 0
    for c1, c2, c3, d2, d3, e3 in itertools.product((0, 1), repeat=6):
        s5a_checked += 1
        e1 = 1 ^ c3  # g1 = c3 is non-controlling for g3
        e2 = 1 ^ d3  # g2 = d3 is non-controlling for g3
        y = 1 ^ c2   # non-controlling for g1
        tt = tuple(
            u2(u2(x, y, c1, c2, c3), u2(x, u, 1 ^ c1, d2, d3), e1, e2, e3)
            for x in (0, 1)
            for u in (0, 1)
        )
        if phi_cost(tt) != 1:
            s5a_non_u2 += 1
    assert s5a_checked == 64 and s5a_non_u2 == 0, f"Subcase 5a non-U2={s5a_non_u2}"

    print(f"[PASS] Check 1: (M2) 100/100 pairs, (M3) {m3_checked}/32 pairs, Subcase 5a {s5a_checked}/64 polarities (0 failures)")


def check_2_subcase_5c_dags():
    """Exhaustively enumerate all acyclic DAGs on T U S_wire with t >= 3, s_w >= 1,
    t + s_w <= 5 satisfying the Subcase 5c invariants:
      - T = {0 (g3), 1 (g2), 2 (g2'), 3..t-1 (extra const gates)}
      - S_wire = {t..t+s_w-1}
      - In-edges from T:
          * g3 (0): 0 parents in T (inputs are g1, w not in T)
          * g2 (1): <= 1 parent in T (one input is x not in T), cannot have g2' (2) as parent
          * g2' (2): <= 1 parent in T (one input is y not in T), cannot have g2 (1) as parent
          * extra T (3..t-1): 1 or 2 parents in T
          * S_wire (t..t+s_w-1): exactly 1 parent in T
      - Acyclic on T
      - Every node in T has out-degree >= 1 into T U S_wire
      - Escape path: there exists a directed path from g3 (0) to S_wire avoiding {g2 (1), g2' (2)}.
    """
    total_checked = 0
    valid_found = 0
    for t in (3, 4):
        for sw in range(1, 6 - t):
            # Parent choices from T for each node
            choices = []
            choices.append([()])  # 0 = g3: no parents in T
            # 1 = g2: at most 1 parent in T \ {1, 2}
            choices.append([()] + [(p,) for p in range(t) if p not in (1, 2)])
            # 2 = g2': at most 1 parent in T \ {1, 2}
            choices.append([()] + [(p,) for p in range(t) if p not in (1, 2)])
            # 3..t-1: 1 or 2 distinct parents in T \ {v}
            for v in range(3, t):
                others = [p for p in range(t) if p != v]
                c = [(p,) for p in others] + list(itertools.combinations(others, 2))
                choices.append(c)
            # S_wire: exactly 1 parent in T
            for _ in range(sw):
                choices.append([(p,) for p in range(t)])

            for parents in itertools.product(*choices):
                total_checked += 1
                # Build adjacency list on T U S_wire
                adj = [[] for _ in range(t + sw)]
                for v, ps in enumerate(parents):
                    for p in ps:
                        adj[p].append(v)

                # Check every node in T has out-degree >= 1
                if any(len(adj[u]) == 0 for u in range(t)):
                    continue

                # Check acyclicity on T (Kahn's algorithm)
                indeg = [len(parents[u]) for u in range(t)]
                q = [u for u in range(t) if indeg[u] == 0]
                vis = 0
                while q:
                    u = q.pop()
                    vis += 1
                    for nxt in adj[u]:
                        if nxt < t:
                            indeg[nxt] -= 1
                            if indeg[nxt] == 0:
                                q.append(nxt)
                if vis < t:
                    continue

                # Check escape path from g3 (0) to S_wire avoiding {1, 2}
                seen = {0}
                stack = [0]
                escaped = False
                while stack:
                    u = stack.pop()
                    for nxt in adj[u]:
                        if nxt >= t:
                            escaped = True
                            break
                        if nxt not in (1, 2) and nxt not in seen:
                            seen.add(nxt)
                            stack.append(nxt)
                    if escaped:
                        break
                if escaped:
                    valid_found += 1

    assert valid_found == 0, f"Found {valid_found} valid DAGs with t + s_w <= 5!"
    print(f"[PASS] Check 2: Subcase 5c exhaustive DAG enumeration ({total_checked} topologies checked for t+s_w<=5, 0 valid)")


def check_3_union_bound():
    reported = {}
    max_tot = 0.0
    for w in range(30, 201):
        u = w - 1
        k = 2 * math.ceil(math.log2(u)) + 4
        assert 1 <= k <= u - 5, f"Invalid k={k}, u={u} at w={w}"
        p = 1.0 / u
        num_subcubes = math.comb(u, k) * (2 ** (u - k))
        p_mix = math.comb(k, 4) * math.comb(16, 2) * ((1.0 - 2 * p * (1.0 - p)) ** (2 ** (k - 4) - 1))
        p_one1 = math.comb(k, 3) * 8 * ((1.0 - p) ** (2 ** (k - 3) - 1))
        p_sim0 = math.comb(k, 3) * math.comb(8, 2) * ((1.0 - (1.0 - p) ** 2) ** (2 ** (k - 3) - 1))
        p_face = num_subcubes * (p_mix + p_one1 + p_sim0)
        m = (1 << w) - 1
        p_markov = 3.0 * (m + 1) / (4.0 * m) + 3.0 * u / (2.0 * m)
        tot = p_face + p_markov
        assert tot < 0.76, f"Union+Markov bound failed at w={w}: tot={tot}"
        if tot > max_tot:
            max_tot = tot
        if w in (30, 40, 100):
            reported[w] = (u, k, p_face, p_markov)

    assert reported[30][2] < 1e-13
    summary = ", ".join(f"w={w} (u={u}, k={k}): p_face={pf:.2e}" for w, (u, k, pf, _) in reported.items())
    print(f"[PASS] Check 3: Sparse-gadget union+Markov < {max_tot:.6f} < 1 for all w in [30, 200]; {summary}")


def check_4_arithmetic_bound():
    max_const_ratio = 0.0
    for w in range(30, 201):
        u = w - 1
        k = 2 * math.ceil(math.log2(u)) + 4
        m = (1 << w) - 1
        S0_max = (2 * m) // (3 * u)
        assert 3 * u * S0_max <= 2 * m
        mp = m - S0_max
        n = 3 * m * (w + 1)
        N = 3 * mp * u

        # Exact Theorem 1 lower bound (times 2 to stay in exact integers):
        # 2 * |C| >= 5 * N - 12 * mp * (k + 4) - 1
        two_exact = 5 * N - 12 * mp * (k + 4) - 1
        # Claimed bound: 2 * |C| >= 5 * n - 24 * m * ceil(log2(w)) - 138 * m
        two_claimed = 5 * n - 24 * m * math.ceil(math.log2(w)) - 138 * m
        assert two_exact >= two_claimed, f"Bound failed at w={w}"

        # Track actual constant C_w = ((5*n - two_exact) / (2*m)) - 12 * ceil(log2(w))
        const_ratio = (5 * n - two_exact) / (2.0 * m) - 12.0 * math.ceil(math.log2(w))
        if const_ratio > max_const_ratio:
            max_const_ratio = const_ratio

    print(f"[PASS] Check 4: -12m*ceil(log2 w) - 69m bound verified for all w in [30, 200] (max true const={max_const_ratio:.2f}m <= 69m)")


def check_5_end_to_end_3sat():
    """End-to-end test of the prefix-safe 0^{t-1}1 3-SAT embedding using exact
    Yianni-Allahyar (arXiv:2611.30887, Def. 2.1) bit conventions:
      - w-bit little-endian variable ID (b_0, ..., b_{w-1}) representing sum b_i 2^i;
      - 1-bit sign: 0 = POSITIVE, 1 = NEGATIVE.
    Parameters: w = 4, m = 15, t = 2, w' = 2; high bits (b_2, b_3) = (1, 0)
    (high-bit prefix 01 in MSB order, so V0 = {4, 5, 6, 7}).
    h: {0,1}^2 -> {0,1} with odd Hamming weight 3: h(0)=1, h(1)=1, h(2)=1, h(3)=0.
    S0 = {4, 5, 6} (forced False via 3 unit clauses with sign bit 1 = negative).
    10 dummy clauses fixed to (+7 v +7 v +7) (sign bit 0 = positive);
    2 free clauses => N = 12 bits (4096 inputs).
    """
    w = 4
    wp = 2
    h = {0: 1, 1: 1, 2: 1, 3: 0}
    S0 = {(1 << wp) | z for z in range(1 << wp) if h[z] == 1}
    assert S0 == {4, 5, 6}

    def encode_lit_le(vid, sign_bit):
        """Encode literal as (b_0, ..., b_{w-1}, sign_bit), little-endian ID,
        sign_bit=0 positive, sign_bit=1 negative (Def. 2.1 of arXiv:2611.30887)."""
        bits_le = tuple((vid >> i) & 1 for i in range(w))
        return (bits_le, sign_bit)

    def decode_lit_le(lit):
        bits_le, sign_bit = lit
        vid = sum(b << i for i, b in enumerate(bits_le))
        return vid, sign_bit  # sign_bit == 0 -> positive, 1 -> negative

    def solve_3sat_exact(encoded_clauses, vars_present):
        decoded = []
        for cl in encoded_clauses:
            dcl = []
            for lit in cl:
                vid, sign_bit = decode_lit_le(lit)
                if vid == 0:
                    return 0  # invalid 0^w identifier
                dcl.append((vid, sign_bit))
            decoded.append(dcl)
        vlist = sorted(vars_present)
        for assign in range(1 << len(vlist)):
            val = {v: ((assign >> i) & 1) for i, v in enumerate(vlist)}
            ok = True
            for cl in decoded:
                # sign_bit == 0 (positive): satisfied by val[v] == 1
                # sign_bit == 1 (negative): satisfied by val[v] == 0
                if not any((val[v] == (1 ^ sign_bit)) for v, sign_bit in cl):
                    ok = False
                    break
            if ok:
                return 1
        return 0

    # Unit clauses forcing v in S0 to False: sign_bit = 1 (negative)
    base_clauses = [(encode_lit_le(v, 1),) * 3 for v in sorted(S0)]
    # Dummy satisfied clauses (+7 v +7 v +7): sign_bit = 0 (positive)
    base_clauses += [(encode_lit_le(7, 0),) * 3] * 10
    assert len(base_clauses) == 13  # + 2 free clauses = 15 = 2^4 - 1

    N = 12
    truth_table = [0] * (1 << N)
    mismatches = 0
    for inp in range(1 << N):
        zs = [(inp >> (2 * j)) & 0b11 for j in range(6)]
        # Low bits (b_0, b_1) = little-endian z; high bits (b_2, b_3) = (1, 0); sign = 0 (positive)
        lits = []
        for z in zs:
            bits_le = (z & 1, (z >> 1) & 1, 1, 0)
            vid = sum(b << i for i, b in enumerate(bits_le))
            assert 4 <= vid <= 7 and vid == ((1 << wp) | z)
            lits.append((bits_le, 0))
        free_clauses = [
            (lits[0], lits[1], lits[2]),
            (lits[3], lits[4], lits[5]),
        ]
        all_clauses = base_clauses + free_clauses
        sat = solve_3sat_exact(all_clauses, {4, 5, 6, 7})
        expected = int(
            (not (h[zs[0]] and h[zs[1]] and h[zs[2]]))
            and (not (h[zs[3]] and h[zs[4]] and h[zs[5]]))
        )
        if sat != expected:
            mismatches += 1
        truth_table[inp] = sat

    assert mismatches == 0, f"3-SAT mismatch count: {mismatches}"

    # Exact F2 Mobius transform (ANF)
    anf = truth_table[:]
    for bit in range(N):
        step = 1 << bit
        for mask in range(1 << N):
            if mask & step:
                anf[mask] ^= anf[mask ^ step]

    max_deg = max(bin(mask).count("1") for mask, coef in enumerate(anf) if coef)
    top_coef = anf[(1 << N) - 1]
    assert max_deg == N and top_coef == 1, f"Expected deg={N}, got {max_deg} (top={top_coef})"
    print(f"[PASS] Check 5: End-to-end 3-SAT embedding (N={N}, 4096/4096 inputs matched, 0 invalid IDs, deg_F2={max_deg}, top_coef={top_coef})")


def main():
    check_1_gate_identities()
    check_2_subcase_5c_dags()
    check_3_union_bound()
    check_4_arithmetic_bound()
    check_5_end_to_end_3sat()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
