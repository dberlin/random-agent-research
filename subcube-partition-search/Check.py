"""Finite checks for "Searching a subcube partition" (Paper.typ).  Standard library only.

A subcube of {0,1}^n is a pair (mask, val): the points x with x & mask == val.
A partition is a list of pairwise disjoint subcubes covering the cube.

Checked here:

 1. F(m) = prod_{j=2}^m j^(1/(j-1)) against exp((ln m)^2/2 + 2), and the difference
    ln F(m) - (ln m)^2/2 (Proposition 3).
 2. For EVERY subcube partition of {0,1}^n, n <= 4, and for random partitions for
    n = 5, 6, 7:
      - the split lemma at every node of the tree built in the proof (Lemma 4);
      - that tree names a cell containing the input on all 2^n inputs, has at most
        F(m) leaves and depth at most min(n, m - 1) (Theorem 1);
      - the minimum number of leaves of any search tree (computed exactly by dynamic
        programming over subcubes) is at most F(m).
 3. The two examples of Section 6: the family of four disjoint subcubes of {0,1}^6
    for which the split inequality fails, and the partition into n + 1 cells that
    needs depth n.

Nothing here is used in a proof.  Run:  python Check.py
"""

import itertools
import math
import random
import sys
import time

EPS = 1e-9


def F(m):
    return math.exp(sum(math.log(j) / (j - 1) for j in range(2, m + 1)))


# ---------------------------------------------------------------- partitions

def all_partitions(n):
    """Yield every partition of {0,1}^n into subcubes, as a tuple of (mask, val)."""
    full = (1 << n) - 1
    size = 1 << n
    cubes_at = []  # for each point: the subcubes containing it, as (mask, val, pointset)
    for p in range(size):
        lst = []
        for free in range(size):
            mask = full & ~free
            val = p & mask
            pts = 0
            for x in range(size):
                if x & mask == val:
                    pts |= 1 << x
            lst.append((mask, val, pts))
        cubes_at.append(lst)
    everything = (1 << size) - 1

    def rec(covered, acc):
        if covered == everything:
            yield tuple(acc)
            return
        p = 0
        while covered >> p & 1:
            p += 1
        for mask, val, pts in cubes_at[p]:
            if pts & covered == 0:
                acc.append((mask, val))
                yield from rec(covered | pts, acc)
                acc.pop()

    yield from rec(0, [])


def random_partition(n, rng):
    """A random subcube partition: repeatedly take a random uncovered point and a random
    subcube through it that avoids the covered points (biased towards large subcubes)."""
    full = (1 << n) - 1
    size = 1 << n
    covered = [False] * size
    left = size
    cells = []
    while left:
        p = rng.randrange(size)
        while covered[p]:
            p = rng.randrange(size)
        order = list(range(n))
        rng.shuffle(order)
        free = 0
        stop = rng.random()
        for i in order:
            if rng.random() < stop:
                continue
            cand = free | (1 << i)
            mask = full & ~cand
            val = p & mask
            if all(not covered[x] for x in range(size) if x & mask == val):
                free = cand
        mask = full & ~free
        val = p & mask
        for x in range(size):
            if x & mask == val:
                covered[x] = True
                left -= 1
        cells.append((mask, val))
    return tuple(cells)


# ---------------------------------------------------------------- trees

def restrict(cells, i, beta):
    """Cells compatible with x_i = beta, with coordinate i erased from them."""
    bit = 1 << i
    out = []
    for idx, mask, val in cells:
        if mask & bit:
            if (val >> i & 1) != beta:
                continue
            out.append((idx, mask & ~bit, val & ~bit))
        else:
            out.append((idx, mask, val))
    return out


def proof_tree(n, cells):
    """The tree of the proof of Theorem 1.  cells: list of (index, mask, val).
    Returns (tree, leaves, depth); a tree is ('leaf', index) or ('node', i, t0, t1).
    Raises AssertionError if the split lemma fails at some node."""
    M = len(cells)
    assert M >= 1
    if M == 1:
        assert cells[0][1] == 0, "a single remaining cell must be the whole cube"
        return ('leaf', cells[0][0]), 1, 0
    q = M ** (-1.0 / (M - 1))
    best = None
    for i in range(n):
        bit = 1 << i
        a = sum(1 for _, mask, val in cells if mask & bit and not val & bit)
        b = sum(1 for _, mask, val in cells if mask & bit and val & bit)
        s = q ** a + q ** b
        if best is None or s < best[0]:
            best = (s, i, a, b)
    s, i, a, b = best
    assert s <= 1 + EPS, ("split lemma fails", M, s)
    assert a >= 1 and b >= 1
    c0 = restrict(cells, i, 0)
    c1 = restrict(cells, i, 1)
    assert len(c0) == M - b and len(c1) == M - a
    t0, l0, d0 = proof_tree(n, c0)
    t1, l1, d1 = proof_tree(n, c1)
    return ('node', i, t0, t1), l0 + l1, max(d0, d1) + 1


def evaluate(tree, x):
    while tree[0] == 'node':
        tree = tree[3] if x >> tree[1] & 1 else tree[2]
    return tree[1]


def optimal_leaves(n, cells):
    """Minimum number of leaves of a decision tree that names a cell containing the input.
    Dynamic programming over subcubes rho = (mask, val)."""
    size = 1 << n
    cell_of = [None] * size
    for idx, (mask, val) in enumerate(cells):
        for x in range(size):
            if x & mask == val:
                cell_of[x] = idx
    memo = {}

    def opt(mask, val):
        key = (mask, val)
        r = memo.get(key)
        if r is not None:
            return r
        # a leaf is allowed iff some cell contains the whole subcube rho
        cmask, cval = cells[cell_of[val]]
        if cmask & mask == cmask and val & cmask == cval:
            memo[key] = 1
            return 1
        best = None
        for i in range(n):
            bit = 1 << i
            if mask & bit:
                continue
            r = opt(mask | bit, val) + opt(mask | bit, val | bit)
            if best is None or r < best:
                best = r
        memo[key] = best
        return best

    return opt(0, 0)


def check_partition(n, cells, stats):
    m = len(cells)
    indexed = [(j, mask, val) for j, (mask, val) in enumerate(cells)]
    tree, leaves, depth = proof_tree(n, indexed)
    for x in range(1 << n):
        j = evaluate(tree, x)
        mask, val = cells[j]
        assert x & mask == val, "the tree names a cell not containing the input"
    fm = F(m)
    assert leaves <= fm + EPS, ("leaf bound fails", m, leaves, fm)
    assert depth <= min(n, m - 1), ("depth bound fails", n, m, depth)
    best = optimal_leaves(n, cells)
    assert m <= best <= leaves
    s = stats.setdefault(m, [0, 0, 0])
    s[0] += 1
    s[1] = max(s[1], best)
    s[2] = max(s[2], leaves)


def report(title, stats):
    print(title)
    print("    m   partitions   max optimal leaves   max leaves of proof tree      F(m)")
    for m in sorted(stats):
        cnt, best, proof = stats[m]
        print(f"  {m:3d}   {cnt:10d}   {best:18d}   {proof:24d}   {F(m):7.3f}")


# ---------------------------------------------------------------- main

def main():
    t_start = time.time()
    print("1. F(m) against exp((ln m)^2/2 + 2)")
    print("          m            F(m)   exp((ln m)^2/2+2)   ln F(m) - (ln m)^2/2")
    worst = -1.0
    logF = 0.0
    show = {1, 2, 3, 4, 5, 8, 16, 100, 1000, 10 ** 4, 10 ** 5, 10 ** 6}
    for m in range(1, 10 ** 6 + 1):
        if m >= 2:
            logF += math.log(m) / (m - 1)
        diff = logF - math.log(m) ** 2 / 2
        worst = max(worst, diff)
        assert diff <= 2
        if m in show:
            print(f"  {m:9d}   {math.exp(logF):13.6g}   {math.exp(math.log(m) ** 2 / 2 + 2):17.6g}"
                  f"   {diff:20.6f}")
    print(f"  max over 1 <= m <= 10^6 of ln F(m) - (ln m)^2/2 = {worst:.6f}  (bound proved: 2)")
    assert abs(F(2) - 2) < 1e-12 and abs(F(3) - 2 * math.sqrt(3)) < 1e-12

    print()
    print("2. All subcube partitions, n <= 4")
    expected = {0: 1, 1: 2, 2: 8, 3: 154, 4: 89512}
    for n in range(0, 5):
        stats = {}
        count = 0
        for cells in all_partitions(n):
            count += 1
            check_partition(n, cells, stats)
        assert count == expected[n], (n, count)
        report(f"  n = {n}: {count} partitions, all pass", stats)

    print()
    print("   Random subcube partitions, n = 5, 6, 7")
    rng = random.Random(20261221)
    for n, trials in ((5, 20000), (6, 5000), (7, 1000)):
        stats = {}
        for _ in range(trials):
            check_partition(n, random_partition(n, rng), stats)
        ms = sorted(stats)
        big = [m for m in ms if m >= 3]
        worst_ratio = max(stats[m][1] / F(m) for m in big)
        worst_proof = max(stats[m][2] / F(m) for m in big)
        excess = max(stats[m][1] / m for m in ms)
        print(f"  n = {n}: {trials} partitions, all pass; m from {ms[0]} to {ms[-1]}; "
              f"over m >= 3: max (optimal leaves)/F(m) = {worst_ratio:.3f}, "
              f"max (proof-tree leaves)/F(m) = {worst_proof:.3f}; "
              f"max (optimal leaves)/m = {excess:.3f}")

    print()
    print("3. Examples of Section 6")
    # (a) four pairwise disjoint subcubes of {0,1}^6 that do not cover the cube
    pairs = list(itertools.combinations(range(4), 2))
    cells = []
    for j in range(4):
        mask = val = 0
        for bit, (u, v) in enumerate(pairs):
            if j == u:
                mask |= 1 << bit
            elif j == v:
                mask |= 1 << bit
                val |= 1 << bit
        cells.append((mask, val))
    pts = [sum(1 for x in range(64) if x & mask == val) for mask, val in cells]
    disjoint = all(
        not any(x & m1 == v1 and x & m2 == v2 for x in range(64))
        for (m1, v1), (m2, v2) in itertools.combinations(cells, 2))
    q = 4 ** (-1.0 / 3)
    sums = []
    for bit in range(6):
        a = sum(1 for mask, val in cells if mask >> bit & 1 and not val >> bit & 1)
        b = sum(1 for mask, val in cells if mask >> bit & 1 and val >> bit & 1)
        sums.append(q ** a + q ** b)
    assert disjoint and sum(pts) == 32 and min(sums) > 1
    print(f"  (a) four disjoint subcubes of {{0,1}}^6 covering {sum(pts)} of 64 points: "
          f"min over coordinates of q^a + q^b = {min(sums):.4f} > 1")
    # (b) the partition x_1 = 1; x_1 = 0, x_2 = 1; ...; all zero
    for n in range(1, 8):
        cells = [((1 << (k + 1)) - 1, 1 << k) for k in range(n)] + [((1 << n) - 1, 0)]
        size = 1 << n
        cell_of = {}
        for idx, (mask, val) in enumerate(cells):
            for x in range(size):
                if x & mask == val:
                    assert x not in cell_of
                    cell_of[x] = idx
        assert len(cell_of) == size
        memo = {}

        def depth(mask, val):
            key = (mask, val)
            if key in memo:
                return memo[key]
            cmask, cval = cells[cell_of[val]]
            if cmask & mask == cmask and val & cmask == cval:
                memo[key] = 0
                return 0
            r = min(1 + max(depth(mask | 1 << i, val), depth(mask | 1 << i, val | 1 << i))
                    for i in range(n) if not mask >> i & 1)
            memo[key] = r
            return r

        assert depth(0, 0) == n
    print("  (b) the partition into n + 1 cells needs depth exactly n, for n = 1, ..., 7")
    # (c) the five-cell partition 00*, *10, 1*1, 011, 100 (x_1 x_2 x_3, x_1 = bit 0)
    def cube(s):
        mask = val = 0
        for i, ch in enumerate(s):
            if ch != '*':
                mask |= 1 << i
                val |= int(ch) << i
        return mask, val
    five = tuple(cube(s) for s in ("00*", "*10", "1*1", "011", "100"))
    print(f"  (c) partition 00*, *10, 1*1, 011, 100: optimal search tree has "
          f"{optimal_leaves(3, five)} leaves for 5 cells; F(5) = {F(5):.3f}")

    print()
    print(f"All checks passed in {time.time() - t_start:.1f} s.")


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
