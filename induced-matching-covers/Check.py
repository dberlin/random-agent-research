"""Finite checks for the paper on induced matchings of average size n/4 (Paper.typ).

Standard library only. Run with `python Check.py` (a few seconds).

1. The hypercube Q_d (2 <= d <= 8) with its 2d classes, and Q_d with two antipodal classes
   (d = 2, 4, 6, 8): every class is an induced matching of size n/4 and the classes partition
   the edges.
2. The paired-colour construction of Section 6 for (q, d) = (5,1), (6,1), (7,1), (9,2): built
   from the definitions, then checked edge by edge (simple graph, every colour a matching
   covering exactly the vertices whose label contains it, every colour induced); the counts
   v, t, r and the formulas of Section 6.
3. On bipartite instances (hypercubes, double covers of the antipodal examples, random
   bipartite graphs with greedy induced matching partitions): the code lemma (exactly one
   (1,0) coordinate per edge, 2 - x_e differing coordinates, x_e <= 1), the node inequality at
   random vertex sets, the split lemma at random vertex sets with random edge subsets, and the
   complete induction of Sections 3-4 run as an algorithm: for every offset and every band the
   recursion of the proof is executed, each claimed good coordinate or cut is found, and the
   bound sum P <= pot_C(N) is checked at every node. Potentials and the split condition use
   exact fractions; the entropy terms use floating point with tolerance 1e-9.
4. The trade-off of Proposition 6 for the construction of Section 6, on a grid of y.

Nothing here is part of a proof.
"""

import itertools
import math
import random
import sys
from fractions import Fraction

sys.setrecursionlimit(100000)
TOL = 1e-9
failures = []


def check(cond, msg):
    if not cond:
        failures.append(msg)
        print("FAIL:", msg)


# ---------------------------------------------------------------------------
# generic verification of an induced matching partition
# ---------------------------------------------------------------------------

def verify_partition(n, edges):
    """edges: list of (a, b, colour) on vertices 0..n-1. Returns (t, sizes)."""
    seen = set()
    for a, b, _ in edges:
        check(a != b, "loop")
        key = (min(a, b), max(a, b))
        check(key not in seen, "repeated edge %s" % (key,))
        seen.add(key)
    colours = sorted(set(c for _, _, c in edges))
    cover = {c: set() for c in colours}
    sizes = {c: 0 for c in colours}
    for a, b, c in edges:
        check(a not in cover[c] and b not in cover[c], "colour %s not a matching" % (c,))
        cover[c].add(a)
        cover[c].add(b)
        sizes[c] += 1
    # inducedness: an edge between two vertices covered by c has colour c
    for a, b, c2 in edges:
        for c in colours:
            if c != c2 and a in cover[c] and b in cover[c]:
                check(False, "colour %s not induced" % (c,))
    return len(colours), sizes


def hypercube(d):
    """Q_d with the 2d classes: direction i and parity of the other bits."""
    edges = []
    for x in range(1 << d):
        for i in range(d):
            if not (x >> i) & 1:
                y = x | (1 << i)
                par = bin(x & ~(1 << i)).count("1") & 1
                edges.append((x, y, 2 * i + par))
    return 1 << d, edges


def hypercube_antipodal(d):
    """Q_d (d even) plus the antipodal edges, split by the parity of the weight."""
    n, edges = hypercube(d)
    full = (1 << d) - 1
    for x in range(n):
        y = x ^ full
        if x < y:
            edges.append((x, y, 2 * d + (bin(x).count("1") & 1)))
    return n, edges


print("1. Hypercube examples")
for d in range(2, 9):
    n, edges = hypercube(d)
    t, sizes = verify_partition(n, edges)
    check(t == 2 * d and all(4 * s == n for s in sizes.values()), "Q_%d" % d)
    print("   Q_%d: n = %d, t = %d = 2 log2 n, every class of size n/4 = %d" % (d, n, t, n // 4))
for d in (2, 4, 6, 8):
    n, edges = hypercube_antipodal(d)
    t, sizes = verify_partition(n, edges)
    check(t == 2 * d + 2 and all(4 * s == n for s in sizes.values()), "Q_%d + antipodal" % d)
    print("   Q_%d + antipodal: n = %d, t = %d = 2 log2 n + 2, every class of size n/4" % (d, n, t))


# ---------------------------------------------------------------------------
# the paired-colour construction
# ---------------------------------------------------------------------------

def pair_construction(q, d):
    """Vertices (label, copy); one perfect pairing of the vertices containing each colour."""
    assert q > 4 * d and d >= 1
    A, B = q - 2 * d, q - 4 * d
    T = 2 * q
    FULL = (1 << T) - 1
    PM = [3 << (2 * k) for k in range(q)]

    def state(U, k):
        x = (U >> (2 * k)) & 3
        return "E" if x == 0 else ("D" if x == 3 else "S")

    classes = {"H": [], "Ld": [], "L1": []}
    for st in itertools.product(range(4), repeat=q):
        nd, ne = st.count(3), st.count(0)
        U = 0
        for k, x in enumerate(st):
            U |= x << (2 * k)
        if nd == d + 1 and ne == d:
            classes["H"].append(U)
        elif nd == d and ne == d:
            classes["Ld"].append(U)
        elif nd == d + 1 and ne == d + 1:
            classes["L1"].append(U)
    copies = {"H": B, "Ld": A, "L1": B}
    vid = {}
    label = []
    for cl in ("H", "Ld", "L1"):
        for U in classes[cl]:
            for c in range(copies[cl]):
                vid[(U, c)] = len(label)
                label.append(U)
    edges = []
    for i in range(T):
        p = i // 2
        bi = 1 << i
        outside = FULL ^ PM[p]
        # step 1: H vertices containing i, matched to U^c + {i} with the same copy index
        for U in classes["H"]:
            if U & bi:
                W = (FULL ^ U) | bi
                for c in range(B):
                    edges.append((vid[(U, c)], vid[(W, c)], i))
        # step 2: L_{d+1} single at P: complement outside P
        for U in classes["L1"]:
            if U & bi and state(U, p) == "S":
                W = (U & PM[p]) | ((FULL ^ U) & outside)
                if U < W:
                    for c in range(B):
                        edges.append((vid[(U, c)], vid[(W, c)], i))
        # step 3: L_d double at P, copy indexed by a singleton pair J outside P
        for U in classes["Ld"]:
            if U & bi and state(U, p) == "D":
                singles = [k for k in range(q) if k != p and state(U, k) == "S"]
                for c, J in enumerate(singles):
                    jbit = U & PM[J]
                    V = ((FULL ^ U) | bi) & ~PM[J]
                    empties = [k for k in range(q) if k != p and state(V, k) == "E"]
                    slot = 2 * empties.index(J) + (0 if jbit == 1 << (2 * J) else 1)
                    edges.append((vid[(U, c)], vid[(V, B + slot)], i))
    return len(label), label, edges, len(classes["H"]), len(classes["Ld"]), len(classes["L1"])


expected = {(5, 1): (660, 10, 171), (6, 1): (3600, 12, 940), (7, 1): (16800, 14, 4380),
            (9, 2): (154560, 18, 39200)}
print("2. Paired-colour construction")
for q, d in ((5, 1), (6, 1), (7, 1), (9, 2)):
    v, label, edges, H0, L0, L1 = pair_construction(q, d)
    t, sizes = verify_partition(v, edges)
    # every colour covers exactly the vertices whose label contains it
    cov = {}
    for a, b, c in edges:
        cov.setdefault(c, set()).update((a, b))
    for c in range(2 * q):
        check(cov[c] == {x for x in range(v) if (label[x] >> c) & 1}, "cover of colour %d" % c)
    r = sizes[0]
    A, B = q - 2 * d, q - 4 * d
    check(len(set(sizes.values())) == 1, "equal sizes")
    check(t == 2 * q, "t = 2q")
    check(L0 == math.comb(q, 2 * d) * math.comb(2 * d, d) * 2 ** (q - 2 * d), "L0 formula")
    check(Fraction(H0, L0) == Fraction(q - 2 * d, 2 * (d + 1)), "H0/L0")
    check(Fraction(L1, H0) == Fraction(q - 2 * d - 1, 2 * (d + 1)), "L1/H0")
    check(v == B * H0 + A * L0 + B * L1, "v")
    check(2 * t * r == q * v + B * H0, "2tr = qv + BH0")
    check((v, t, r) == expected[(q, d)], "expected counts")
    print("   q = %d, d = %d: v = %d, t = %d, r = %d, 4r - v = %d, t/log2 v = %.3f"
          % (q, d, v, t, r, 4 * r - v, t / math.log2(v)))


# ---------------------------------------------------------------------------
# bipartite instances and the proof run as an algorithm
# ---------------------------------------------------------------------------

def pf(x):
    return {1: Fraction(6, 7), 0: Fraction(1, 2), -1: Fraction(2, 7)}.get(x, Fraction(0))


def Hn(a, b):
    def xl(z):
        return z * math.log(z) if z > 0 else 0.0
    return xl(a + b) - xl(a) - xl(b)


def pot(C, n):
    return (n * math.log(n) if n > 0 else 0.0) / (4 * math.log(2)) + float(C) * n


class Instance:
    """Bipartite graph: left vertices 0..nl-1, right vertices nl..nl+nr-1."""

    def __init__(self, nl, nr, edges, t):
        self.nl, self.nr, self.t = nl, nr, t
        self.edges = edges  # (u, w, colour) with u < nl <= w
        covered = [0] * (nl + nr)
        for u, w, c in edges:
            covered[u] |= 1 << c
            covered[w] |= 1 << c
        full = (1 << t) - 1
        self.code = [covered[y] if y < nl else full ^ covered[y] for y in range(nl + nr)]
        self.K = [bin(cd).count("1") for cd in self.code]
        self.x = [self.K[u] - self.K[w] for u, w, _ in edges]

    def bit(self, y, c):
        return (self.code[y] >> c) & 1


def check_codes(inst):
    for k, (u, w, c) in enumerate(inst.edges):
        ten = [cc for cc in range(inst.t) if inst.bit(u, cc) == 1 and inst.bit(w, cc) == 0]
        check(ten == [c], "one (1,0) coordinate")
        nsplit = sum(1 for cc in range(inst.t) if inst.bit(u, cc) != inst.bit(w, cc))
        check(nsplit == 2 - inst.x[k], "nsplit = 2 - x")
        check(inst.x[k] <= 1, "x <= 1")


def node_data(inst, S, F, c):
    l1 = sum(1 for y in S if y < inst.nl and inst.bit(y, c))
    l0 = sum(1 for y in S if y < inst.nl and not inst.bit(y, c))
    r1 = sum(1 for y in S if y >= inst.nl and inst.bit(y, c))
    r0 = sum(1 for y in S if y >= inst.nl and not inst.bit(y, c))
    m = sum(1 for k in F if inst.bit(inst.edges[k][0], c) and not inst.bit(inst.edges[k][1], c))
    return l1, l0, r1, r0, m


def cond_holds(inst, S, F, P):
    N = len(S)
    a = sum(1 for y in S if y < inst.nl)
    KL = sum(inst.K[y] for y in S if y < inst.nl)
    KS = sum(inst.K[y] for y in S)
    slack = sum(1 - (2 - inst.x[k]) * P[k] for k in F)
    return N * KL - a * KS <= N * slack


def good_coord(inst, S, F, P):
    for c in range(inst.t):
        A = sum(1 for y in S if inst.bit(y, c))
        B = len(S) - A
        if A == 0 or B == 0:
            continue
        sp = sum(P[k] for k in F if inst.bit(inst.edges[k][0], c) != inst.bit(inst.edges[k][1], c))
        if float(sp) <= Hn(A, B) / (4 * math.log(2)) + TOL:
            return c
    return None


def restrict(inst, F, Sset):
    return [k for k in F if inst.edges[k][0] in Sset and inst.edges[k][1] in Sset]


stats = {"nodes": 0, "coord": 0, "Kcut": 0, "discard": 0}


def run_level0(inst, S, F, P):
    stats["nodes"] += 1
    total = sum(P[k] for k in F)
    if F:
        Ks = {inst.K[y] for y in S}
        if len(Ks) == 1:
            check(cond_holds(inst, S, F, P), "level0 condition")
            c = good_coord(inst, S, F, P)
            check(c is not None, "level0 good coordinate")
            stats["coord"] += 1
            S1 = {y for y in S if inst.bit(y, c)}
            S0 = set(S) - S1
            run_level0(inst, S1, restrict(inst, F, S1), P)
            run_level0(inst, S0, restrict(inst, F, S0), P)
        else:
            k0 = inst.K[next(iter(S))]
            S1 = {y for y in S if inst.K[y] == k0}
            S0 = set(S) - S1
            cross = [k for k in F if (inst.edges[k][0] in S1) != (inst.edges[k][1] in S1)]
            check(not cross, "K-cut crosses no edge")
            stats["Kcut"] += 1
            run_level0(inst, S1, restrict(inst, F, S1), P)
            run_level0(inst, S0, restrict(inst, F, S0), P)
    check(float(total) <= pot(0, len(S)) + TOL, "level0 bound")


def run_levelB(inst, S, F, P):
    stats["nodes"] += 1
    total = sum(P[k] for k in F)
    N = len(S)
    if F:
        F1 = [k for k in F if inst.x[k] != 0]
        if 49 * N <= 4 * len(F1):
            check(cond_holds(inst, S, F, P), "band condition")
            c = good_coord(inst, S, F, P)
            check(c is not None, "band good coordinate")
            stats["coord"] += 1
            S1 = {y for y in S if inst.bit(y, c)}
            S0 = set(S) - S1
            run_levelB(inst, S1, restrict(inst, F, S1), P)
            run_levelB(inst, S0, restrict(inst, F, S0), P)
        else:
            stats["discard"] += 1
            run_level0(inst, set(S), [k for k in F if inst.x[k] == 0], P)
    check(float(total) <= pot(Fraction(21, 2), N) + TOL, "band bound")


def run_proof(inst):
    v = inst.nl + inst.nr
    m = len(inst.edges)
    P = [pf(x) for x in inst.x]
    grand = Fraction(0)
    for o in range(8):
        band = [(inst.K[y] + o) // 8 for y in range(v)]
        surv = [k for k, (u, w, _) in enumerate(inst.edges) if band[u] == band[w]]
        for j in set(band):
            Sj = {y for y in range(v) if band[y] == j}
            run_levelB(inst, Sj, [k for k in surv if band[inst.edges[k][0]] == j], P)
        grand += sum(P[k] for k in surv)
    # each edge contributes at least 4 + 2 x_e over the offsets
    check(grand >= sum(4 + 2 * x for x in inst.x), "edge contributions")
    check(float(grand) <= 8 * pot(Fraction(21, 2), v) + TOL, "sum over offsets")
    if inst.t * v <= 4 * m:
        check(sum(inst.x) >= 0, "sum x >= 0 under the size condition")
        check(inst.t <= 2 * math.log2(v) + 84, "headline bound")


def random_checks(inst, rng, trials):
    v = inst.nl + inst.nr
    for _ in range(trials):
        S = [y for y in range(v) if rng.random() < 0.6]
        if not S:
            continue
        Sset = set(S)
        Fall = restrict(inst, range(len(inst.edges)), Sset)
        F = [k for k in Fall if rng.random() < 0.7]
        # node inequality, exactly
        for c in range(inst.t):
            l1, l0, r1, r0, m = node_data(inst, S, F, c)
            N = l1 + l0 + r1 + r0
            check(m <= l1 and m <= r0, "matching bound")
            check(N * m <= (l1 + r1) * (l0 + r0) + N * l1 - (l1 + l0) * (l1 + r1), "node inequality")
        # split lemma with random potentials in [0, 1]
        P = [Fraction(rng.randint(0, 7), 7) for _ in inst.edges]
        if F and cond_holds(inst, S, F, P):
            check(good_coord(inst, S, F, P) is not None, "split lemma")
            stats["split"] = stats.get("split", 0) + 1


def bipartite_double_cover(n, edges):
    out = []
    for a, b, c in edges:
        out.append((a, n + b, c))
        out.append((b, n + a, c))
    return out


def from_bipartite_hypercube(d):
    n, edges = hypercube(d)
    # sides: even and odd weight
    even = [x for x in range(n) if bin(x).count("1") % 2 == 0]
    odd = [x for x in range(n) if bin(x).count("1") % 2 == 1]
    idx = {x: i for i, x in enumerate(even)}
    idx.update({x: len(even) + i for i, x in enumerate(odd)})
    out = []
    for a, b, c in edges:
        u, w = (a, b) if a in even else (b, a)
        out.append((idx[u], idx[w], c))
    return Instance(len(even), len(odd), out, 2 * d)


def random_instance(rng, n):
    adj = {(u, w) for u in range(n) for w in range(n) if rng.random() < 0.45}
    uncol = list(adj)
    rng.shuffle(uncol)
    classes = []
    while uncol:
        cl, covL, covR = [], set(), set()
        rest = []
        for (u, w) in uncol:
            ok = u not in covL and w not in covR
            ok = ok and all((u2, w) not in adj for u2 in covL)
            ok = ok and all((u, w2) not in adj for w2 in covR)
            if ok:
                cl.append((u, w))
                covL.add(u)
                covR.add(w)
            else:
                rest.append((u, w))
        classes.append(cl)
        uncol = rest
    edges = [(u, n + w, c) for c, cl in enumerate(classes) for (u, w) in cl]
    return Instance(n, n, edges, len(classes))


print("3. Code lemma, node inequality, split lemma, and the induction run as an algorithm")
rng = random.Random(20261221)
instances = []
for d in range(2, 7):
    instances.append(("Q_%d" % d, from_bipartite_hypercube(d)))
for d in (2, 4):
    n, edges = hypercube_antipodal(d)
    instances.append(("double cover of Q_%d + antipodal" % d,
                      Instance(n, n, bipartite_double_cover(n, edges), 2 * d + 2)))
for k in range(40):
    instances.append(("random %d" % k, random_instance(rng, rng.randint(2, 7))))
for name, inst in instances:
    check_codes(inst)
    random_checks(inst, rng, 6)
    run_proof(inst)
print("   %d instances; %d induction nodes (%d coordinate splits, %d K-cuts, %d discards);"
      " split lemma tested at %d random nodes where its condition holds"
      % (len(instances), stats["nodes"], stats["coord"], stats["Kcut"], stats["discard"],
         stats.get("split", 0)))


# ---------------------------------------------------------------------------
# the trade-off for the construction
# ---------------------------------------------------------------------------

def H2(y):
    return -y * math.log2(y) - (1 - y) * math.log2(1 - y)


print("4. Trade-off c + a c^2 <= 2 for the limits of the construction")
worst = 0.0
ratio = 0.0
for k in range(1, 5000):
    y = k / 10000
    c = 2 / (1 + H2(y))
    a = (1 + H2(y)) * y * (1 - 2 * y) / (1 - y) ** 2
    check(c + a * c * c < 2, "trade-off at y = %s" % y)
    worst = max(worst, c + a * c * c)
    ratio = max(ratio, a / ((2 - c) / c ** 2))
print("   max of c + a c^2 over the grid: %.4f; max of a / ((2 - c)/c^2): %.4f" % (worst, ratio))

print()
if failures:
    print("%d FAILURES" % len(failures))
    sys.exit(1)
print("all checks passed")
