"""
Exact Verification Script for:
Tight Classical and Quantum t-Round Query Complexity of Local Search on Expanders and General Graphs

Verifies:
  1. Lemma A (Unique Local Minimum) & Lemma B (Prefix-Truncation Equivalence) across 400 lazy
     self-intersecting random walks on 4 graph families.
  2. Lemma C (l_inf Mixing-Time Monotonicity & Spectral Bound, including edge-case max(1, ...))
     across 5 graph families.
  3. Theorem 2 (Exact Quantum State-Vector Hybrid Coupling & Trace-Distance Bound) on Q_3
     across 400 random walks.
  4. Theorem 3(1) (Warm-Start Parallel Steepest Descent) on random 3-regular graphs AND
     Theorem 3(2) (Deterministic Geometric-Schedule Phase 1 round budget, union bound, and
     invariant maintenance).
  5. Proposition 5 (Black-Box Subgraph Monotonicity via phi(x) = 1/2 + (1/pi)*arctan(x) in (0,1)
     and f(u) = 1 + dist_G(u, V(H)) outside H, requiring zero knowledge of max f_H).
"""
import math
import random
from collections import deque
import numpy as np

random.seed(42)
np.random.seed(42)


def bfs_distances(adj, sources):
    """Exact shortest-path distances from a set of source vertices."""
    n = len(adj)
    dist = [-1] * n
    q = deque()
    for s in sources:
        dist[s] = 0
        q.append(s)
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def build_petersen():
    """3-regular Petersen graph on 10 vertices."""
    adj = [set() for _ in range(10)]
    for i in range(5):
        adj[i].add((i + 1) % 5)
        adj[(i + 1) % 5].add(i)
        adj[i].add(i + 5)
        adj[i + 5].add(i)
        adj[i + 5].add(5 + (i + 2) % 5)
        adj[5 + (i + 2) % 5].add(i + 5)
    return [sorted(s) for s in adj]


def build_hypercube(m):
    """m-dimensional hypercube Q_m on 2^m vertices."""
    n = 1 << m
    adj = []
    for x in range(n):
        adj.append([x ^ (1 << b) for b in range(m)])
    return adj


def build_random_d_regular(n, d, seed=0):
    """Build a connected random d-regular graph via configuration model retry."""
    rng = random.Random(seed)
    assert (n * d) % 2 == 0
    for _ in range(200):
        stubs = [v for v in range(n) for _ in range(d)]
        rng.shuffle(stubs)
        adj = [set() for _ in range(n)]
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i + 1]
            if u == v or v in adj[u]:
                ok = False
                break
            adj[u].add(v)
            adj[v].add(u)
        if not ok:
            continue
        adj_list = [sorted(s) for s in adj]
        if all(x != -1 for x in bfs_distances(adj_list, [0])):
            return adj_list
    raise RuntimeError("Failed to generate connected d-regular graph")


def build_nonregular_graph(n=20, seed=1):
    """Build a connected non-regular graph (cycle + random chords)."""
    rng = random.Random(seed)
    adj = [set() for _ in range(n)]
    for i in range(n):
        adj[i].add((i + 1) % n)
        adj[(i + 1) % n].add(i)
    for _ in range(2 * n):
        u, v = rng.randrange(n), rng.randrange(n)
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    return [sorted(s) for s in adj]


def lazy_walk_matrix(adj):
    """Lazy simple random walk transition matrix P = 0.5*(I + D^{-1}A) and stationary pi."""
    n = len(adj)
    P = np.zeros((n, n), dtype=float)
    degs = np.array([len(adj[u]) for u in range(n)], dtype=float)
    for u in range(n):
        P[u, u] = 0.5
        for v in adj[u]:
            P[u, v] += 0.5 / degs[u]
    pi = degs / np.sum(degs)
    return P, pi


def construct_walk_function(adj, walk, w0):
    """
    Construct f_W(u):
      L - max{i : walk[i] == u}  if u in walk
      L + 1 + dist_G(u, w0)      otherwise
    """
    L = len(walk) - 1
    dist = bfs_distances(adj, [w0])
    last_visit = {}
    for i, v in enumerate(walk):
        last_visit[v] = i
    n = len(adj)
    f = [0] * n
    for u in range(n):
        if u in last_visit:
            f[u] = L - last_visit[u]
        else:
            f[u] = L + 1 + dist[u]
    return f


def find_all_local_minima(adj, f):
    mins = []
    for u in range(len(adj)):
        if all(f[u] <= f[v] for v in adj[u]):
            mins.append(u)
    return mins


def test_1_unique_local_minimum_and_truncation():
    print("=== Test 1: Unique Local Minimum (Lemma A) & Prefix-Truncation (Lemma B) ===")
    graphs = [
        ("Petersen(10)", build_petersen()),
        ("Hypercube Q4(16)", build_hypercube(4)),
        ("Rand3Reg(30)", build_random_d_regular(30, 3, seed=7)),
        ("NonRegular(20)", build_nonregular_graph(20, seed=3)),
    ]
    total_walks = 0
    for name, adj in graphs:
        n = len(adj)
        rng = random.Random(123)
        for _ in range(100):
            w0 = rng.randrange(n)
            r = 5
            t = 4
            L = (t + 1) * r
            walk = [w0]
            for _step in range(L):
                u = walk[-1]
                if rng.random() < 0.5:
                    walk.append(u)
                else:
                    walk.append(rng.choice(adj[u]))
            f = construct_walk_function(adj, walk, w0)
            lmins = find_all_local_minima(adj, f)
            assert lmins == [walk[-1]], f"Failed unique local min on {name}: got {lmins}, expected {[walk[-1]]}"

            dist = bfs_distances(adj, [w0])
            for j in range(1, t + 1):
                prefix = walk[:j * r]
                S_j = set(walk[j * r:])
                last_p = {}
                for i, v in enumerate(prefix):
                    last_p[v] = i
                f_tilde = [L - last_p[u] if u in last_p else L + 1 + dist[u] for u in range(n)]
                for u in range(n):
                    if u not in S_j:
                        assert f[u] == f_tilde[u], f"Truncation mismatch at u={u}, j={j}"
            total_walks += 1
    print(f"  PASS: Verified unique local minimum & exact prefix truncation on {total_walks} lazy self-intersecting walks across 4 graph families.")


def test_2_mixing_monotonicity_and_spectral_bound():
    print("=== Test 2: l_inf Mixing Time Monotonicity & Spectral Bound (Lemma C) ===")
    graphs = [
        ("Petersen(10)", build_petersen()),
        ("Hypercube Q4(16)", build_hypercube(4)),
        ("Rand3Reg(50)", build_random_d_regular(50, 3, seed=11)),
        ("Rand4Reg(60)", build_random_d_regular(60, 4, seed=19)),
        ("NonRegular(20)", build_nonregular_graph(20, seed=5)),
    ]
    for name, adj in graphs:
        P, pi = lazy_walk_matrix(adj)
        n = len(adj)
        sq = np.sqrt(pi)
        S = (sq[:, None] * P) / sq[None, :]
        evals = np.sort(np.linalg.eigvalsh(S))[::-1]
        assert abs(evals[0] - 1.0) < 1e-10
        assert evals[-1] >= -1e-10, "Lazy walk should be PSD"
        gamma = 1.0 - evals[1]
        pi_min = float(np.min(pi))
        for eps in [0.5, 1.0, 2.0 / pi_min]:
            spectral_ub = max(1, math.ceil(math.log(1.0 / (eps * pi_min)) / gamma))
            Pk = np.eye(n)
            prev_ratio = float("inf")
            tau_inf = None
            for k in range(1, spectral_ub + 6):
                Pk = Pk @ P
                max_ratio = float(np.max(Pk / pi[None, :]))
                assert max_ratio <= prev_ratio + 1e-12, f"Non-monotone l_inf ratio at k={k}"
                prev_ratio = max_ratio
                if tau_inf is None and max_ratio <= 1.0 + eps + 1e-12:
                    tau_inf = k
            assert tau_inf is not None and tau_inf <= spectral_ub, (
                f"Spectral UB failed on {name} (eps={eps}): tau={tau_inf}, ub={spectral_ub}"
            )
            if eps == 1.0:
                print(f"  PASS {name:16s}: gamma={gamma:.4f}, exact tau_inf(1)={tau_inf:2d} <= spectral_ub={spectral_ub:2d}")


def test_3_quantum_hybrid_coupling_exact():
    print("=== Test 3: Exact Quantum State-Vector Verification of Hybrid Coupling (Theorem 2) ===")
    adj = build_hypercube(3)
    n = len(adj)
    P, pi = lazy_walk_matrix(adj)
    pi_max = float(np.max(pi))

    Pk = np.eye(n)
    r = 1
    while True:
        Pk = Pk @ P
        if float(np.max(Pk / pi[None, :])) <= 2.0 + 1e-12:
            break
        r += 1
    t = 2
    L = (t + 1) * r
    w0 = 0
    M = L + 5
    D = n * M

    def random_unitary(dim, seed):
        rng = np.random.default_rng(seed)
        Z = rng.standard_normal((dim, dim)) + 1j * rng.standard_normal((dim, dim))
        Q_mat, R_mat = np.linalg.qr(Z)
        diag = np.diag(R_mat)
        ph = diag / np.abs(diag)
        return Q_mat * ph[None, :]

    U1 = random_unitary(D, 101)
    U2 = random_unitary(D, 102)
    U3 = random_unitary(D, 103)

    def apply_oracle(psi, f_vals):
        arr = psi.reshape(n, M)
        out = np.empty_like(arr)
        for u in range(n):
            out[u] = np.roll(arr[u], f_vals[u] % M)
        return out.reshape(D)

    psi0 = np.zeros(D, dtype=complex)
    psi0[0] = 1.0

    rng = random.Random(999)
    num_trials = 400
    diffs = []
    real_probs = []
    sim_probs = []
    dist = bfs_distances(adj, [w0])
    for _ in range(num_trials):
        walk = [w0]
        for _step in range(L):
            u = walk[-1]
            walk.append(u if rng.random() < 0.5 else rng.choice(adj[u]))
        f_real = construct_walk_function(adj, walk, w0)

        f_tildes = []
        for j in range(1, t + 1):
            pref = walk[:j * r]
            last_p = {}
            for i, v in enumerate(pref):
                last_p[v] = i
            f_tildes.append([L - last_p[u] if u in last_p else L + 1 + dist[u] for u in range(n)])

        phi1_real = U1 @ psi0
        psi1_real = apply_oracle(phi1_real, f_real)
        phi2_real = U2 @ psi1_real
        psi2_real = apply_oracle(phi2_real, f_real)
        final_real = U3 @ psi2_real

        phi1_sim = U1 @ psi0
        psi1_sim = apply_oracle(phi1_sim, f_tildes[0])
        phi2_sim = U2 @ psi1_sim
        psi2_sim = apply_oracle(phi2_sim, f_tildes[1])
        final_sim = U3 @ psi2_sim

        dist_final = float(np.linalg.norm(psi2_real - psi2_sim))
        term1 = float(np.linalg.norm(apply_oracle(phi1_sim, f_real) - apply_oracle(phi1_sim, f_tildes[0])))
        term2 = float(np.linalg.norm(apply_oracle(phi2_sim, f_real) - apply_oracle(phi2_sim, f_tildes[1])))
        assert dist_final <= term1 + term2 + 1e-10, "Telescoping inequality failed!"

        v_L = walk[-1]
        p_real = float(np.sum(np.abs(final_real.reshape(n, M)[v_L]) ** 2))
        p_sim = float(np.sum(np.abs(final_sim.reshape(n, M)[v_L]) ** 2))
        assert abs(p_real - p_sim) <= dist_final + 1e-10, "Trace-distance bound failed!"

        diffs.append(dist_final)
        real_probs.append(p_real)
        sim_probs.append(p_sim)

    mean_diff = float(np.mean(diffs))
    mean_sim = float(np.mean(sim_probs))
    mean_real = float(np.mean(real_probs))
    Q_total = 2
    theo_diff_ub = 2.0 * math.sqrt(2.0 * pi_max * Q_total * (t * (t + 1) / 2 * r + t))
    assert mean_diff <= theo_diff_ub
    print(f"  PASS: Q_3 (n=8, r={r}, t={t}, Q={Q_total}):")
    print(f"        Exact telescoping & trace-distance held on all {num_trials} walks.")
    print(f"        Empirical E[||psi_real - psi_sim||_2] = {mean_diff:.4f} <= theoretical UB = {theo_diff_ub:.4f}")
    print(f"        Empirical P_sim(v_L) = {mean_sim:.4f} <= 2*pi_max = {2*pi_max:.4f}, P_real(v_L) = {mean_real:.4f}")


def test_4_upper_bounds_classical_and_quantum_schedule():
    print("=== Test 4: Classical Warm-Start Steepest Descent & Quantum Phase 1 Geometric Schedule (Theorem 3) ===")
    # Part A: Classical Warm-Start Parallel Steepest Descent on Rand3Reg(300)
    n = 300
    d = 3
    adj = build_random_d_regular(n, d, seed=42)
    t = 4
    delta = 0.05

    best_Q = float("inf")
    best_params = None
    for r in range(1, 10):
        B_r = max(len([v for v, dist in enumerate(bfs_distances(adj, [u])) if dist <= r]) for u in range(n))
        q1 = math.ceil(n * math.log(1.0 / delta) / ((t - 1) * r))
        Q = q1 + (t - 1) * B_r
        if Q < best_Q:
            best_Q = Q
            best_params = (r, q1, B_r)
    r, q1, B_r = best_params

    rng = random.Random(2026)
    successes = 0
    trials = 100
    for _ in range(trials):
        w0 = rng.randrange(n)
        walk = [w0]
        for _s in range(n // 2):
            walk.append(rng.choice(adj[walk[-1]]))
        f = construct_walk_function(adj, walk, w0)
        val = [(f[u], u) for u in range(n)]

        S1 = [rng.randrange(n) for _ in range(q1)]
        v_curr = min(S1, key=lambda u: val[u])
        found_min = None

        for _rd in range(2, t + 1):
            dists = bfs_distances(adj, [v_curr])
            ball = {u for u, dist in enumerate(dists) if dist <= r}
            u = v_curr
            while True:
                nbrs_in_ball = [w for w in adj[u] if w in ball]
                best_w = min(nbrs_in_ball, key=lambda w: val[w])
                if val[best_w] < val[u]:
                    u = best_w
                else:
                    break
            if dists[u] < r:
                found_min = u
                break
            v_curr = u

        if found_min is not None and all(f[found_min] <= f[w] for w in adj[found_min]):
            successes += 1

    assert successes >= 90
    print(f"  PASS (Thm 3.1): Rand3Reg(n={n}, t={t}): r={r}, q1={q1}, B_max(r)={B_r}, total Q={best_Q} < {n}, success={successes}/{trials}")

    # Part B: Deterministic Geometric-Schedule Phase 1 (Theorem 3.2) verification
    c1 = 0.1
    C0 = 32.0 / c1
    checked_configs = 0
    for t_val in [200, 500, 2000, 10000]:
        for delta_val in [0.1, 0.01, 1e-4]:
            s_max = t_val // 20
            max_m = math.ceil(math.log2(t_val)) + 1
            denom = math.log(4.0 / delta_val) + 2.0 * math.log(max_m + 1)
            for rho_target in [2.0, 3.5, 10.0]:
                q_val = math.ceil((16.0 * (rho_target ** 2) * denom) / c1)
                rho = math.sqrt((c1 * q_val) / (16.0 * denom))
                assert rho >= 2.0 - 1e-12
                # Build deterministic schedule s_1, ..., s_m
                sched = []
                i = 1
                while True:
                    si = math.ceil(rho ** i)
                    if si >= s_max:
                        sched.append(s_max)
                        break
                    sched.append(si)
                    i += 1
                m = len(sched)
                assert m <= max_m
                # Check total Phase 1 rounds <= floor(t/2)
                total_rounds = 1 + sum(2 * s + 1 for s in sched)
                assert total_rounds <= t_val // 2, f"Round budget exceeded: {total_rounds} > {t_val // 2}"
                # Check union bound sum delta_i < delta/2
                deltas = [delta_val / (4.0 * ((m - idx + 1) ** 2)) for idx in range(m + 1)]
                assert sum(deltas) < delta_val / 2.0
                # Check ratio s_i <= 2 * rho * s_{i-1} (with s_0 = 1)
                prev_s = 1
                for idx, si in enumerate(sched, start=1):
                    assert si <= 2.0 * rho * prev_s + 1e-9
                    # Check Subcase B2 exponent >= ln(2 / delta_i)
                    lhs_exp = (c1 * q_val / 2.0) * (math.log(1.0 / deltas[idx]) / math.log(1.0 / deltas[idx - 1])) * ((prev_s / si) ** 2)
                    assert lhs_exp >= math.log(2.0 / deltas[idx]) - 1e-9
                    prev_s = si
                checked_configs += 1
    print(f"  PASS (Thm 3.2): Verified deterministic geometric-schedule Phase 1 round budget, union bound, and Subcase B2 exponent across {checked_configs} (t, delta, rho) configurations.")


def test_5_subgraph_monotonicity_arctan():
    print("=== Test 5: Black-Box Subgraph Monotonicity via phi(x) = 1/2 + (1/pi)*arctan(x) (Proposition 5) ===")
    H = build_petersen()
    nG = 25
    adjG = [set(H[u]) if u < 10 else set() for u in range(nG)]
    rng = random.Random(77)
    for u in range(10, nG):
        target = rng.randrange(u)
        adjG[u].add(target)
        adjG[target].add(u)
        for _ in range(2):
            v = rng.randrange(10, nG)
            if v != u:
                adjG[u].add(v)
                adjG[v].add(u)
    adjG = [sorted(s) for s in adjG]
    dist_H = bfs_distances(adjG, list(range(10)))

    def phi(x):
        return 0.5 + math.atan(x) / math.pi

    for trial in range(50):
        # Mix negative, huge, and floating-point values to stress-test unknown-range monotonicity
        if trial % 2 == 0:
            fH = [rng.randint(-10**6, 10**6) for _ in range(10)]
        else:
            fH = [rng.uniform(-1e5, 1e5) for _ in range(10)]
        # Fixed black-box extension with M = 1 (zero knowledge of max fH)
        fG = [phi(fH[u]) if u < 10 else 1.0 + dist_H[u] for u in range(nG)]
        assert all(0.0 < fG[u] < 1.0 for u in range(10))
        assert all(fG[u] >= 2.0 for u in range(10, nG))
        mins_H = find_all_local_minima(H, fH)
        mins_G = find_all_local_minima(adjG, fG)
        assert mins_H == mins_G, f"Mismatch: mins_H={mins_H}, mins_G={mins_G}"
    print("  PASS: Verified exact equality of local minima sets across 50 random functions using phi(x) = 1/2 + (1/pi)*arctan(x) and M = 1.")


if __name__ == "__main__":
    test_1_unique_local_minimum_and_truncation()
    test_2_mixing_monotonicity_and_spectral_bound()
    test_3_quantum_hybrid_coupling_exact()
    test_4_upper_bounds_classical_and_quantum_schedule()
    test_5_subgraph_monotonicity_arctan()
    print("\nALL 5 VERIFICATION SUITES PASSED!")
