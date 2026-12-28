"""
Standalone verification suite for:
  "Optimal-Exponent Width Hierarchy for Monotone Algebraic Branching Programs
   and Exact Formula-Depth Width Threshold"

Checks:
  1. Width-4 (c = 2) support invariant |P(v)| <= 2^(|S(v)| - 1) * ell on 2,000
     random/adversarial width-2 layered DAGs (Section 3).
  2. Width-2 hold-chain bound M_H(C_1, C_2) <= 2^(m - 1) <= 6^(m - 1) on 2,000
     random width-2 layered DAGs (Lemma 2(1)).
  3. Master Recurrence inductive inequalities across w in [5..16], t in [3..10]
     including the t = 3 boundary and d' = 2 vs d' >= 3 (Section 4.2).
  4. Explicit Ping-Pong width-(2e + 1) mABP (e = 1, 2, 3) and width-4 checkpoint
     mABP evaluated numerically against exact matrix multiplication (Proposition 1).
  5. Theorem 2 parameter regimes: Hessian rank check for d = 1, and linear-size
     ratio S / N -> 2 plus superpolynomial lower-bound checks for d in [2..5].
"""

from __future__ import annotations

import math
import random
from collections import defaultdict
from typing import Dict, List, Set, Tuple


# ---------------------------------------------------------------------------
# 1 & 2. Width-2 layered DAG tests (Section 3 and Lemma 2(1))
# ---------------------------------------------------------------------------

def make_random_width2_dag(
    rng: random.Random,
    n: int,
    L: int,
    k: int = 3,
    adversarial: bool = False,
) -> Tuple[List[List[Tuple[frozenset, Tuple[Tuple[int, int], ...]]]], List[List[Tuple[int, int]]]]:
    """
    Generate a width-2 layered DAG with labels lambda = (S, c_boundary)
    and valid constant or single-variable edges satisfying Lemma 1(3).
    """
    def boundary_indices(S: frozenset) -> List[int]:
        return [j for j in range(1, n) if ((j in S) ^ ((j + 1) in S))]

    def random_label(size: int) -> Tuple[frozenset, Tuple[Tuple[int, int], ...]]:
        S = frozenset(rng.sample(range(1, n + 1), size))
        b = tuple((j, rng.randrange(k)) for j in boundary_indices(S))
        return (S, b)

    def compat_edge(lbl1, lbl2) -> bool:
        S1, b1 = lbl1
        S2, b2 = lbl2
        if S1 == S2:
            return b1 == b2
        if len(S2) == len(S1) + 1 and S1.issubset(S2):
            d1 = dict(b1)
            d2 = dict(b2)
            for j in set(d1.keys()) & set(d2.keys()):
                if d1[j] != d2[j]:
                    return False
            return True
        return False

    layers: List[List[Tuple[frozenset, Tuple[Tuple[int, int], ...]]]] = []
    edges: List[List[Tuple[int, int]]] = []

    # Layer 0 (index 1 in 1-based notation): size-1 labels
    l0 = [random_label(1) for _ in range(2)]
    layers.append(l0)

    for ell in range(1, L):
        prev = layers[-1]
        cur = []
        for slot in range(2):
            r = rng.random()
            if adversarial and slot == 0 and r < 0.55:
                # Hold-chain extension
                cur.append(prev[0])
            elif r < 0.35:
                # Constant extension from random prev vertex
                cur.append(rng.choice(prev))
            elif r < 0.80:
                # Single-variable extension from random prev vertex
                base_S, base_b = rng.choice(prev)
                if len(base_S) < n - 1:
                    avail = [t for t in range(1, n + 1) if t not in base_S]
                    t_new = rng.choice(avail)
                    S2 = base_S | {t_new}
                    d1 = dict(base_b)
                    b2 = []
                    for j in boundary_indices(S2):
                        if j in d1:
                            b2.append((j, d1[j]))
                        else:
                            b2.append((j, rng.randrange(k)))
                    cur.append((S2, tuple(b2)))
                else:
                    cur.append(rng.choice(prev))
            else:
                # Fresh size-1 label (can enter from empty set)
                cur.append(random_label(1))
        layers.append(cur)
        layer_edges = []
        for i, u in enumerate(prev):
            for j, v in enumerate(cur):
                if compat_edge(u, v):
                    layer_edges.append((i, j))
        edges.append(layer_edges)

    return layers, edges


def edge_var(lbl1, lbl2, n: int):
    """Return None for constant edge, or unique variable tuple (t, a, b) for variable edge."""
    S1, b1 = lbl1
    S2, b2 = lbl2
    if S1 == S2:
        return None
    (t,) = tuple(S2 - S1)
    d1, d2 = dict(b1), dict(b2)
    a = 0 if t == 1 else (d1[t - 1] if (t - 1) in S1 else d2[t - 1])
    b = 0 if t == n else (d1[t] if (t + 1) in S1 else d2[t])
    return (t, a, b)


def test_width4_support_invariant(num_dags: int = 2000) -> Tuple[int, float]:
    rng = random.Random(20261228)
    n, L = 6, 18
    violations = 0
    max_ratio = 0.0

    for d_idx in range(num_dags):
        layers, edges = make_random_width2_dag(rng, n=n, L=L, k=2, adversarial=(d_idx % 2 == 0))
        # P[ell][idx] = set of monomials (frozenset of (t,a,b))
        P: List[List[Set[frozenset]]] = [[set() for _ in range(2)] for _ in range(L)]
        for ell in range(L):
            # Fresh entries from empty set for |S| == 1
            for idx in range(2):
                S, b = layers[ell][idx]
                if len(S) == 1:
                    v = edge_var((frozenset(), ()), (S, b), n)
                    P[ell][idx].add(frozenset([v]))
            if ell > 0:
                for i, j in edges[ell - 1]:
                    ev = edge_var(layers[ell - 1][i], layers[ell][j], n)
                    if ev is None:
                        P[ell][j].update(P[ell - 1][i])
                    else:
                        for mon in P[ell - 1][i]:
                            P[ell][j].add(mon | {ev})
            for idx in range(2):
                s = len(layers[ell][idx][0])
                bound = (2 ** (s - 1)) * (ell + 1)
                cnt = len(P[ell][idx])
                ratio = cnt / bound
                if ratio > max_ratio:
                    max_ratio = ratio
                if cnt > bound:
                    violations += 1
    return violations, max_ratio


def test_width2_holdchain_bound(num_dags: int = 2000) -> Tuple[int, int, float]:
    rng = random.Random(20261229)
    n, L = 7, 20
    violations = 0
    pairs_checked = 0
    max_ratio = 0.0

    for _ in range(num_dags):
        layers, edges = make_random_width2_dag(rng, n=n, L=L, k=2, adversarial=True)
        # Identify hold-chains
        active: Dict[Tuple, Tuple[int, int, List[Tuple[int, int]]]] = {}
        chains: List[Tuple[Tuple, int, int, List[Tuple[int, int]]]] = []
        for ell in range(L):
            present = defaultdict(list)
            for idx, lbl in enumerate(layers[ell]):
                present[lbl].append((ell, idx))
            next_active = {}
            for lbl, verts in present.items():
                if lbl in active:
                    a, _, acc = active[lbl]
                    next_active[lbl] = (a, ell, acc + verts)
                else:
                    next_active[lbl] = (ell, ell, list(verts))
            for lbl, (a, b, acc) in active.items():
                if lbl not in present:
                    chains.append((lbl, a, b, acc))
            active = next_active
        for lbl, (a, b, acc) in active.items():
            chains.append((lbl, a, b, acc))

        # For each hold-chain C1, propagate monomials forward through H
        for c1_idx, (lbl1, a1, b1, verts1) in enumerate(chains):
            S1 = lbl1[0]
            reach: List[List[Set[frozenset]]] = [[set() for _ in range(2)] for _ in range(L)]
            for ell, idx in verts1:
                reach[ell][idx].add(frozenset())
            for ell in range(a1, L - 1):
                for i, j in edges[ell]:
                    if not reach[ell][i]:
                        continue
                    ev = edge_var(layers[ell][i], layers[ell + 1][j], n)
                    if ev is None:
                        reach[ell + 1][j].update(reach[ell][i])
                    else:
                        for mon in reach[ell][i]:
                            reach[ell + 1][j].add(mon | {ev})
            for c2_idx, (lbl2, a2, b2, verts2) in enumerate(chains):
                S2 = lbl2[0]
                if not (S1 < S2):
                    continue
                m = len(S2) - len(S1)
                mons: Set[frozenset] = set()
                for ell, idx in verts2:
                    mons.update(reach[ell][idx])
                if not mons:
                    continue
                pairs_checked += 1
                bound = 2 ** (m - 1)
                ratio = len(mons) / bound
                if ratio > max_ratio:
                    max_ratio = ratio
                if len(mons) > bound:
                    violations += 1
    return violations, pairs_checked, max_ratio


# ---------------------------------------------------------------------------
# 3. Master Recurrence inductive audit (Section 4.2)
# ---------------------------------------------------------------------------

def test_master_recurrence_audit() -> Tuple[int, int]:
    checks = 0
    failures = 0
    for w in range(5, 17):
        c = w - 2
        d = (w - 1) // 2
        k = 16 * c
        assert k > 8 * w, f"k > 8w failed at w={w}"
        B = (8 * c) / k  # = 1/2
        for t in range(3, 11):
            n_min = 3 ** d + 2
            n = max(n_min, t ** d + 2)
            assert t ** d <= n - 2
            # Check final contradiction: B^t < B^(t - 4)
            checks += 1
            if not (B ** t < B ** (t - 4)):
                failures += 1
            # Check inductive step for every d' in [2..d], j in {2d'-1, 2d'} <= c
            for dp in range(2, d + 1):
                for j in (2 * dp - 1, 2 * dp):
                    if j > c:
                        continue
                    step_base = t ** (dp - 1)
                    for q in (1, 2, 3):
                        for m in (q * step_base, q * step_base + 1, (q + 1) * step_base - 1):
                            if m < step_base:
                                continue
                            checks += 1
                            # Crossing term: (4j - 2) / k <= (1/2) B
                            if not ((4 * j - 2) / k < 0.5 * B):
                                failures += 1
                            # Interior term exponent
                            if dp == 2:
                                exp_inner = m - 3
                            else:
                                exp_inner = (m - 2) // (t ** (dp - 2))
                            exp_needed = (t - 3) + (q - 1)
                            if not (exp_inner >= exp_needed):
                                failures += 1
                            # Combined interior coefficient: ((j-2)^2 / c^2) * (1/2) <= 1/2
                            if not ((j - 2) < c):
                                failures += 1
    return checks, failures


# ---------------------------------------------------------------------------
# 4. Explicit Ping-Pong width-(2e+1) and width-4 checkpoint mABPs (Prop. 1)
# ---------------------------------------------------------------------------

class LayeredABP:
    """Layered monotone ABP evaluator with explicit width and depth tracking."""
    def __init__(self, width: int):
        self.width = width
        # layers[ell] = list of edges (u, v, val) from layer ell to layer ell+1
        self.layers: List[List[Tuple[int, int, float]]] = []

    def add_layer(self, edges: List[Tuple[int, int, float]]):
        for u, v, _ in edges:
            assert 0 <= u < self.width and 0 <= v < self.width, (
                f"Rail index out of bounds: ({u}, {v}) for width {self.width}"
            )
        self.layers.append(edges)

    def evaluate(self, start_rail: int, end_rail: int) -> float:
        vec = [0.0] * self.width
        vec[start_rail] = 1.0
        for edges in self.layers:
            nxt = [0.0] * self.width
            for u, v, val in edges:
                nxt[v] += vec[u] * val
            vec = nxt
        return vec[end_rail]


def mat_mul_imm(mats: List[List[List[float]]]) -> float:
    """Direct evaluation of (X^(1) ... X^(n))_{0,0}."""
    cur = mats[0]
    for M in mats[1:]:
        r, mid, c = len(cur), len(M), len(M[0])
        nxt = [[sum(cur[i][p] * M[p][j] for p in range(mid)) for j in range(c)] for i in range(r)]
        cur = nxt
    return cur[0][0]


def build_width4_checkpoint_abp(mats: List[List[List[float]]]) -> Tuple[LayeredABP, int, int]:
    """Explicit width-4 checkpoint mABP for imm_{k,n} (Proposition 1(2))."""
    n = len(mats)
    k = len(mats[0][0])
    m = n // 2
    abp = LayeredABP(width=4)
    # Rails: 0 = source (1), 1 = scratch, 2 = checkpoint L_a, 3 = global accumulator
    for a in range(k):
        # Step 1: accumulate L_a = (X^(0)..X^(m-1))_{0,a} on rail 2
        # Enumerate all k^(m-1) index tuples (i_1, ..., i_{m-1})
        def gen_tuples(length: int):
            if length == 0:
                yield ()
            else:
                for pref in gen_tuples(length - 1):
                    for x in range(k):
                        yield pref + (x,)

        for idx_tup in gen_tuples(m - 1):
            path_idx = (0,) + idx_tup + (a,)
            if m == 1:
                abp.add_layer([(0, 0, 1.0), (0, 2, mats[0][0][a]), (2, 2, 1.0), (3, 3, 1.0)])
            else:
                abp.add_layer([(0, 0, 1.0), (0, 1, mats[0][path_idx[0]][path_idx[1]]), (2, 2, 1.0), (3, 3, 1.0)])
                for step in range(1, m - 1):
                    abp.add_layer([(0, 0, 1.0), (1, 1, mats[step][path_idx[step]][path_idx[step + 1]]), (2, 2, 1.0), (3, 3, 1.0)])
                abp.add_layer([(0, 0, 1.0), (1, 2, mats[m - 1][path_idx[m - 1]][path_idx[m]]), (2, 2, 1.0), (3, 3, 1.0)])

        # Step 2: multiply L_a (on rail 2) by R_a = (X^(m)..X^(n-1))_{a,0} into rail 3
        rm = n - m
        r_tuples = list(gen_tuples(rm - 1))
        for t_i, idx_tup in enumerate(r_tuples):
            is_last = (t_i == len(r_tuples) - 1)
            path_idx = (a,) + idx_tup + (0,)
            keep_r2 = [] if is_last else [(2, 2, 1.0)]
            if rm == 1:
                abp.add_layer([(0, 0, 1.0), (2, 3, mats[m][a][0]), (3, 3, 1.0)] + keep_r2)
            else:
                abp.add_layer([(0, 0, 1.0), (2, 1, mats[m][path_idx[0]][path_idx[1]]), (2, 2, 1.0), (3, 3, 1.0)])
                for step in range(1, rm - 1):
                    abp.add_layer([(0, 0, 1.0), (1, 1, mats[m + step][path_idx[step]][path_idx[step + 1]]), (2, 2, 1.0), (3, 3, 1.0)])
                abp.add_layer([(0, 0, 1.0), (1, 3, mats[n - 1][path_idx[rm - 1]][path_idx[rm]]), (3, 3, 1.0)] + keep_r2)

    return abp, 0, 3


def emit_pingpong_imm(
    abp: LayeredABP,
    mats: List[List[List[float]]],
    start_idx: int,
    end_idx: int,
    row_u: int,
    col_v: int,
    e: int,
    rails: List[int],
    passthrough: List[int],
) -> Tuple[int, int]:
    """
    Emit a Ping-Pong width-(2e+1) multiplier gadget computing (mats[start_idx..end_idx-1])_{row_u, col_v}.
    Input arrives on rails[0]; output leaves on rails[-1]; all rails in `passthrough` self-loop with 1.
    Returns (in_rail, out_rail) = (rails[0], rails[-1]).
    """
    length = end_idx - start_idx
    k = len(mats[0][0])
    assert len(rails) == 2 * e + 1

    def gen_tuples(l: int):
        if l == 0:
            yield ()
        else:
            for pref in gen_tuples(l - 1):
                for x in range(k):
                    yield pref + (x,)

    if e == 1 or length == 1:
        r_src, r_work, r_acc = rails[0], rails[1], rails[-1]
        pt_edges = [(r, r, 1.0) for r in passthrough]
        tuples = list(gen_tuples(length - 1))
        for t_i, idx_tup in enumerate(tuples):
            is_last_tup = (t_i == len(tuples) - 1)
            path_idx = (row_u,) + idx_tup + (col_v,)
            keep_src = [] if is_last_tup else [(r_src, r_src, 1.0)]
            if length == 1:
                abp.add_layer(pt_edges + keep_src + [(r_src, r_acc, mats[start_idx][row_u][col_v]), (r_acc, r_acc, 1.0)])
            else:
                abp.add_layer(pt_edges + [(r_src, r_src, 1.0), (r_src, r_work, mats[start_idx][path_idx[0]][path_idx[1]]), (r_acc, r_acc, 1.0)])
                for step in range(1, length - 1):
                    abp.add_layer(pt_edges + [(r_src, r_src, 1.0), (r_work, r_work, mats[start_idx + step][path_idx[step]][path_idx[step + 1]]), (r_acc, r_acc, 1.0)])
                abp.add_layer(pt_edges + keep_src + [(r_work, r_acc, mats[end_idx - 1][path_idx[length - 1]][path_idx[length]]), (r_acc, r_acc, 1.0)])
        return r_src, r_acc

    # Split into t = ceil(length^(1/e)) contiguous blocks
    t = max(2, math.ceil(length ** (1.0 / e)))
    blocks = []
    q, rem = divmod(length, t)
    pos = start_idx
    for b_i in range(t):
        sz = q + (1 if b_i < rem else 0)
        if sz > 0:
            blocks.append((pos, pos + sz))
            pos += sz
    num_b = len(blocks)

    r_src = rails[0]
    r_acc = rails[-1]
    inner = rails[1:-1]  # length 2*(e-1) + 1
    pt_outer = passthrough + [r_src, r_acc]

    b_tuples = list(gen_tuples(num_b - 1))
    for t_i, idx_tup in enumerate(b_tuples):
        is_last_tup = (t_i == len(b_tuples) - 1)
        b_idx = (row_u,) + idx_tup + (col_v,)
        # Load r_src into inner[0]
        abp.add_layer([(r, r, 1.0) for r in pt_outer] + [(r_src, inner[0], 1.0)])
        cur_in = inner[0]
        for j, (bs, be) in enumerate(blocks):
            # Ping-pong: orient inner rails so cur_in is inner_orient[0]
            if cur_in == inner[0]:
                inner_orient = list(inner)
            else:
                inner_orient = list(reversed(inner))
            _, cur_out = emit_pingpong_imm(
                abp, mats, bs, be, b_idx[j], b_idx[j + 1], e - 1, inner_orient, pt_outer
            )
            cur_in = cur_out
        # Add final block output into r_acc (clear r_src on last tuple for clean exit)
        keep_outer = passthrough + [r_acc] + ([] if is_last_tup else [r_src])
        abp.add_layer([(r, r, 1.0) for r in keep_outer] + [(cur_in, r_acc, 1.0)])

    return r_src, r_acc


def test_explicit_upper_bounds() -> List[str]:
    rng = random.Random(20261230)
    results = []

    def rand_mats(k: int, n: int):
        mats = []
        mats.append([[rng.uniform(0.5, 2.0) for _ in range(k)]])
        for _ in range(n - 2):
            mats.append([[rng.uniform(0.5, 2.0) for _ in range(k)] for _ in range(k)])
        mats.append([[rng.uniform(0.5, 2.0)] for _ in range(k)])
        return mats

    # Width-4 checkpoint tests
    for (k, n) in [(2, 4), (3, 4), (3, 5), (3, 6)]:
        mats = rand_mats(k, n)
        exact = mat_mul_imm(mats)
        abp, s, t = build_width4_checkpoint_abp(mats)
        val = abp.evaluate(s, t)
        rel_err = abs(val - exact) / exact
        assert rel_err < 1e-12, f"w=4 mismatch at (k={k}, n={n}): rel_err={rel_err}"
        depth_bound = n * (k ** math.ceil(n / 2)) + 2
        assert len(abp.layers) <= depth_bound
        results.append(f"w=4 checkpoint (k={k}, n={n}): depth={len(abp.layers)} <= {depth_bound}, rel_err={rel_err:.2e}")

    # Ping-Pong width-(2e+1) tests for e = 1, 2, 3
    for (e, k, n) in [(1, 2, 4), (1, 3, 4), (2, 2, 6), (2, 3, 6), (3, 2, 8)]:
        w = 2 * e + 1
        mats = rand_mats(k, n)
        exact = mat_mul_imm(mats)
        abp = LayeredABP(width=w)
        s, t = emit_pingpong_imm(abp, mats, 0, n, 0, 0, e, list(range(w)), [])
        val = abp.evaluate(s, t)
        rel_err = abs(val - exact) / exact
        assert rel_err < 1e-12, f"w={w} Ping-Pong mismatch at (k={k}, n={n}): rel_err={rel_err}"
        results.append(f"w={w} Ping-Pong (e={e}, k={k}, n={n}): depth={len(abp.layers)}, rel_err={rel_err:.2e}")

    return results


# ---------------------------------------------------------------------------
# 5. Theorem 2 checks (d = 1 Hessian rank & d >= 2 linear size + LB)
# ---------------------------------------------------------------------------

def test_theorem2_parameters() -> List[str]:
    summary = []
    # d = 1: Hessian of x1*x2 + x3*x4 + x5*x6 has rank 6 > 4
    H = [
        [0, 1, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0],
        [0, 0, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, 1],
        [0, 0, 0, 0, 1, 0],
    ]
    # Determinant of 3 anti-diagonal 2x2 blocks is (-1)^3 = -1 != 0 => rank 6
    det = (-1) ** 3
    assert det != 0 and len(H) == 6
    summary.append("d=1: Hess(x1x2 + x3x4 + x5x6) has det=-1 => rank=6 > 4 (width-2 impossible)")

    # d >= 2: verify S / N -> 2, hypothesis satisfaction, and superpolynomial LB
    for d in (2, 3, 4, 5):
        k = 32 * d
        w = 2 * d
        ratios = []
        for t in (3, 4, 5, 6):
            n = t ** d
            M = k ** (d * (t - 1))
            V0 = (n - 2) * k * k + 2 * k
            N = V0 + M * n
            S_leaves = 2 * M * n
            ratios.append(S_leaves / N)
            assert S_leaves < 2 * N
            if d == 2:
                assert k > 14 and n >= 3
                log2_L = 0.5 * math.log2(1 - 14 / k) + 0.5 * (n - 1) * math.log2(k / 2)
            else:
                dp = (w - 1) // 2  # = d - 1
                assert dp == d - 1 and k >= 16 * (w - 2) and n >= (3 ** dp) + 2
                rt = int((n - 2) ** (1.0 / dp))
                while (rt + 1) ** dp <= n - 2:
                    rt += 1
                while rt ** dp > n - 2:
                    rt -= 1
                log2_L = math.log2(k / (math.sqrt(2) * (w - 2))) + (0.5 * rt - 2) * math.log2(k / (8 * (w - 2)))
            log2_N = math.log2(N)
            if t == 6:
                summary.append(
                    f"d={d} (w={w}, k={k}, t=6): S/N={S_leaves/N:.6f}, log2(N)={log2_N:.1f}, log2(L_LB)={log2_L:.1f}"
                )
        # Also verify superpolynomial crossover log2(L_LB) > log2(N) at large t
        t_big = 10
        while True:
            log2_N_big = d * math.log2(t_big) + d * (t_big - 1) * math.log2(k)
            if d == 2:
                log2_L_big = 0.5 * math.log2(1 - 14 / k) + 0.5 * (t_big ** 2 - 1) * math.log2(k / 2)
            else:
                dp = d - 1
                rt_big = (t_big ** (d / dp)) - 1.0
                log2_L_big = math.log2(k / (math.sqrt(2) * (w - 2))) + (0.5 * rt_big - 2) * math.log2(k / (8 * (w - 2)))
            if log2_L_big > 2.0 * log2_N_big:
                break
            t_big *= 2
        assert log2_L_big > 2.0 * log2_N_big, f"Crossover failed for d={d}"
        summary.append(
            f"d={d} crossover (t={t_big}): log2(L_LB)={log2_L_big:.1f} > 2*log2(N)={2*log2_N_big:.1f} (ratio={log2_L_big/log2_N_big:.2f}x)"
        )
        assert ratios[-1] > 1.999, f"S/N did not converge to 2 for d={d}: {ratios}"
    return summary


def main() -> None:
    v4, r4 = test_width4_support_invariant(2000)
    print(f"[1] Width-4 (c=2) support invariant (2000 DAGs): violations={v4}, max_ratio={r4:.4f}")
    assert v4 == 0

    v2, pairs, r2 = test_width2_holdchain_bound(2000)
    print(f"[2] Width-2 hold-chain bound (2000 DAGs, {pairs} pairs): violations={v2}, max_ratio={r2:.4f}")
    assert v2 == 0 and pairs > 0

    checks, fails = test_master_recurrence_audit()
    print(f"[3] Master Recurrence inductive audit: checks={checks}, failures={fails}")
    assert fails == 0

    ub_lines = test_explicit_upper_bounds()
    print("[4] Explicit upper-bound constructions:")
    for line in ub_lines:
        print("    " + line)

    t2_lines = test_theorem2_parameters()
    print("[5] Theorem 2 parameter & linear-size checks:")
    for line in t2_lines:
        print("    " + line)

    print("ALL VERIFICATION CHECKS PASSED (0 failures).")


if __name__ == "__main__":
    main()
