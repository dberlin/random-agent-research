"""Finite cross-checks for the dense Hamiltonicity projection. Python 3, stdlib only.

Run with python -I -B verify_dense_hc.py. Not a proof for arbitrary orders.
The tour search sees only adjacency, not variables, witnesses or XOR metadata.
Tours are counted modulo rotation; for undirected lifts also modulo reversal.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import isqrt


def verify():
    # Compare the generic solver and nested gadget replacements against direct
    # permutation enumeration on the original graph. Include opposite arcs,
    # repeated occurrences, and overlapping endpoints.
    base = set(permutations(range(4), 2))
    tours = [set(zip((0,) + p, p + (0,))) for p in permutations(range(1, 4))]
    x, y = (0, 1), (1, 0)
    for pairs in ([], [(x, y)], [(x, (2, 3)), (x, (3, 2)), (y, (2, 0))],
                  [(x, (0, 2)), (x, (2, 1)), (x, (2, 3)), (x, (3, 2))]):
        expected = sum(all((a in tour) != (b in tour) for a, b in pairs) for tour in tours)
        n, edges = substitute(4, base.copy(), pairs)
        assert count_cycles(n, edges) == expected

    # Compare all directed 3-vertex / undirected 4-vertex path instances with
    # an independent subset DP on the entire dense completion. Reuse the same
    # reference graph for every instance with that labeled degree vector.
    completed = 0
    for h, symmetric in [(3, False), (4, True)]:
        refs = {}
        choices = list((combinations if symmetric else permutations)(range(h), 2))
        for mask in range(1 << len(choices)):
            edges = {e for j, e in enumerate(choices) if mask >> j & 1}
            if symmetric:
                edges |= {(v, u) for u, v in edges}
            ref = refs.setdefault(degrees(h, edges), edges)
            expected = any(all(e in edges for e in zip(p, p[1:]))
                           for p in permutations(range(h)))
            t = h + 1
            n, dense = completion(h, edges, ref, t)
            assert degrees(n, dense) == ((t, t),) * (n - t) + ((n - t, n - t),) * t
            assert has_cycle_dp(n, dense) == expected
            truth = tours if h == 4 else [{(0, a), (a, b), (b, 0)} for a, b in [(1, 2), (2, 1)]]
            assert count_cycles(h, edges) == sum(c <= edges for c in truth)
            if h == 3:
                for length in (3, 4):
                    lifted = lift(h, edges, length)
                    assert has_cycle_dp(length * h, lifted) == bool(count_cycles(h, edges))
            completed += 1
    print(f'Nested XOR and {completed} near-Dirac completions passed.')

    # Real parameters P=2^w, b=2w. Include collisions of multiplicities 2,3,4,
    # two different duplicated words, every address pair, and no collision.
    cases = {1: list(product(range(4), repeat=2)),
             2: [(0, 1, 2, 3), (15, 0, 15, 0), (5, 5, 5, 6), (9, 9, 9, 9)]}
    for i, j in combinations(range(4), 2):
        cases[2].append(tuple(12 if r in (i, j) else r for r in range(4)))
    for w, words_list in cases.items():
        for opposite in (False, True):
            n, fixed, switches, link = projection(w, opposite)
            vector = None
            for words in words_list:
                edges = fixed.copy()
                for (r, h), options in switches.items():
                    edges.update(options[words[r] >> h & 1])
                assert len(edges) == len(fixed) + 4 * len(switches)
                current = degrees(n, edges)
                if vector is None:
                    vector = current
                assert current == vector
                expected = sum(a == b for a, b in combinations(words, 2))
                got = count_cycles(n, edges)
                assert got == expected, (w, opposite, words, got, expected)
                if w == 1:
                    padded = edges - {link} | {(link[0], n), (n, n + 1), (n + 1, link[1])}
                    assert count_cycles(n + 2, padded) == expected
                    for length in (3, 4):
                        lifted = lift(n, edges, length)
                        assert all((v, u) in lifted for u, v in lifted)
                        if length == 4:
                            assert all((u ^ v) & 1 for u, v in lifted)
                        # Degree-two internal vertices force each block path.
                        # Orient the tour forward at the first one; all external
                        # links then force the same direction at every block.
                        external = set()
                        for u, v in lifted:
                            if u // length == v // length:
                                assert abs(u - v) == 1
                            elif u % length == length - 1:
                                assert v % length == 0
                                external.add((u // length, v // length))
                            else:
                                assert u % length == 0 and v % length == length - 1
                        assert len(lifted) == 2 * (n * (length - 1) + len(external))
                        assert count_cycles(n, external) == expected
            print(f'w={w}, opposite={opposite}: {len(words_list)} lists, {n} vertices, '
                  f'{len(edges)} arcs; counts and degrees passed.')


def degrees(n, edges):
    out = Counter(u for u, v in edges)
    inc = Counter(v for u, v in edges)
    return tuple((out[i], inc[i]) for i in range(n))


def count_cycles(n, edges):
    """Exact successor search: propagate rows/columns, reject proper subtours.

    At each search node the selected arcs are disjoint paths. Appending u->v
    joins two paths; the only newly forbidden closure is end[v]->start[u].
    Branching on every option of an undecided row counts each cycle once.
    """
    rows, cols = ([set() for _ in range(n)] for _ in range(2))
    for u, v in edges:
        assert u != v and 0 <= u < n and 0 <= v < n
        rows[u].add(v)
        cols[v].add(u)
    if not all(rows) or not all(cols):
        return 0
    start = list(range(n))
    end = start.copy()
    chosen = [-1] * n
    changes = []

    def drop(u, v, forced):
        rows[u].remove(v)
        cols[v].remove(u)
        changes.append((u, v))
        if not rows[u] or not cols[v]:
            return False
        if len(rows[u]) == 1:
            forced.append((u, next(iter(rows[u]))))
        if len(cols[v]) == 1:
            forced.append((next(iter(cols[v])), v))
        return True

    def explore(forced, left, first):
        while forced:
            u, v = forced.pop()
            if chosen[u] == v:
                continue
            if chosen[u] != -1 or v not in rows[u] or (left > 1 and start[u] == v):
                return 0
            for other in tuple(rows[u]):
                if other != v and not drop(u, other, forced):
                    return 0
            for other in tuple(cols[v]):
                if other != u and not drop(other, v, forced):
                    return 0
            a, b = start[u], end[v]
            changes.append((u, a, b, end[a], start[b]))
            chosen[u] = v
            end[a], start[b] = b, a
            left -= 1
            if left > 1 and a in rows[b] and not drop(b, a, forced):
                return 0
        if not left:
            return 1
        while chosen[first] != -1:
            first += 1
        total = 0
        mark = len(changes)
        for v in sorted(rows[first]):
            total += explore([(first, v)], left, first)
            while len(changes) > mark:
                step = changes.pop()
                if len(step) == 2:
                    i, j = step
                    rows[i].add(j)
                    cols[j].add(i)
                else:
                    i, a, b, old_end, old_start = step
                    end[a], start[b] = old_end, old_start
                    chosen[i] = -1
        return total

    seeds = [(u, next(iter(row))) for u, row in enumerate(rows) if len(row) == 1]
    seeds += [(next(iter(col)), v) for v, col in enumerate(cols) if len(col) == 1]
    return explore(seeds, n, 0)


def has_cycle_dp(n, edges):
    """Independent Held–Karp reachability, starting at vertex zero."""
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
    reachable = [0] * (1 << n)
    reachable[1] = 1
    for mask in range(1, 1 << n, 2):
        ends = reachable[mask]
        while ends:
            bit = ends & -ends
            ends ^= bit
            options = adj[bit.bit_length() - 1] & ~mask
            while options:
                v = options & -options
                options ^= v
                reachable[mask | v] |= v
    return any(v == 0 and reachable[-1] >> u & 1 for u, v in edges)


def completion(h, edges, reference, t):
    n = h + 2 * t - 1
    offset = n - t
    dense = edges.copy()
    for i, j in product(range(offset), range(offset, n)):
        dense.update(((i, j), (j, i)))
    for i, j in reference:
        dense.remove((i, offset + j))
        dense.remove((offset + i, j))
        dense.add((offset + i, offset + j))
    return n, dense


def lift(n, edges, length):
    result = {(u, u + 1) for u in range(length * n) if (u + 1) % length}
    result.update(((u + 1) * length - 1, v * length) for u, v in edges)
    return result | {(v, u) for u, v in result}


def substitute(n, edges, pairs):
    proxy = {}
    for first, second in pairs:
        u, v = proxy.get(first, first)
        x, y = proxy.get(second, second)
        edges.remove((u, v))
        edges.remove((x, y))
        p, q, r = n, n + 1, n + 2
        n += 3
        edges.update(((u, p), (p, q), (q, r), (r, v),
                      (x, r), (r, q), (q, p), (p, y)))
        proxy[first], proxy[second] = (u, p), (x, r)
    return n, edges


class Constraints:
    """Signed positive-index variables, constrained by exactly-one lists."""

    def __init__(self):
        self.size = 0
        self.clauses = []
        self.one = self.var()
        self.clauses.append([self.one])

    def var(self):
        self.size += 1
        return self.size

    def flags(self, count):
        flags = [self.var() for _ in range(count)]
        self.clauses.append(flags)
        return flags

    def disjoint(self, terms):
        terms = list(terms)
        if not terms:
            return -self.one
        if len(terms) == 1:
            return terms[0]
        v = self.var()
        self.clauses.append([-v] + terms)
        return v

    def both(self, a, b):
        if a == self.one or a == b:
            return b
        if b == self.one:
            return a
        if a == -self.one or b == -self.one or a == -b:
            return -self.one
        _, p01, p10, p11 = self.flags(4)
        self.clauses.extend(([-a, p10, p11], [-b, p01, p11]))
        return p11

    def less(self, left, right):
        equal = self.one
        wins = []
        for xs, ys in zip(left, right):
            prefix = -self.one
            same = []
            for x, y in zip(xs, ys):
                wins.append(self.both(equal, self.both(prefix, y)))
                prefix = self.disjoint([prefix, x])
                same.append(self.both(x, y))
            equal = self.both(equal, self.disjoint(same))
        return self.disjoint(wins)


def projection(w, opposite):
    """Build the hub-free slot graph, with one XOR on each B entrance.

    opposite=True uses d=1 and e=1-z on the second copy instead of d=0,
    e=z. Both copies always contain the full degree-preserving 2x2 switches.
    """
    count, width = 1 << w, 2 * w
    k = (width - 1).bit_length()
    alphabet = range(2 * k)
    symbols = list(product(alphabet, repeat=k))
    matches = []
    occupied = set()
    for pairs in product(combinations(alphabet, 2), repeat=k):
        matching = []
        for h in range(width):
            u = tuple(pair[h >> j & 1] for j, pair in enumerate(pairs))
            v = tuple(pair[1 - (h >> j & 1)] for j, pair in enumerate(pairs))
            assert (u, v) not in occupied
            occupied.add((u, v))
            matching.append((u, v))
        matches.append(matching)
    for matching in matches:
        assert all((u, v) not in occupied for i, (u, _) in enumerate(matching)
                   for j, (_, v) in enumerate(matching) if i != j)
    assert len(symbols) ** 2 <= 4 * len(occupied)
    m = isqrt((count - 1) // len(matches)) + 1
    # Matching indices never used by any valid record are omitted.
    matches = matches[:count]
    dims = (m, m, len(matches))
    addresses = list(product(*(range(d) for d in dims)))[:count]
    c = Constraints()
    flags = [[c.flags(d) for d in dims] for _ in range(2)]
    z = [c.var() for _ in range(width)]
    bound = [[c.one if i == last else -c.one for i in range(d)]
             for d, last in zip(dims, addresses[-1])]
    for side in flags:
        c.clauses.append([-c.less(bound, side)])
    c.clauses.append([c.less(*flags)])
    active = {}
    for side, (rows, cols, selectors) in enumerate(flags):
        polarity = int(side == 1 and opposite)
        masks = {('A', u, d): [] for u, d in product(symbols, range(2))}
        masks.update({('B', v, e): [] for v, e in product(symbols, range(2))})
        for select, matching in zip(selectors, matches):
            for h, (u, v) in enumerate(matching):
                masks['A', u, polarity].append(select)
                for e in range(2):
                    masks['B', v, e].append(c.both(select, z[h] if e ^ polarity else -z[h]))
        for (kind, symbol, bit), terms in masks.items():
            local = c.disjoint(terms)
            for index, macro in enumerate(rows if kind == 'A' else cols):
                active[kind, side, index, symbol, bit] = c.both(macro, local)

    fixed, pairs, literals, slots = set(), [], {}, {}
    n = 0
    chain = []
    for i in range(1, c.size + 1):
        s, a, b, t = range(n, n + 4)
        n += 4
        fixed.update(((s, a), (s, b), (a, b), (b, a), (a, t), (b, t)))
        literals[i], literals[-i] = (a, b), (b, a)
        chain.append((s, t))
    for clause in c.clauses:
        s, t = n, n + 1
        cycle = list(range(n + 2, n + 2 + len(clause)))
        n += 2 + len(clause)
        if len(cycle) > 1:
            fixed.update(zip(cycle, cycle[1:] + cycle[:1]))
        for v, literal in zip(cycle, clause):
            fixed.update(((s, v), (v, t)))
            pairs.append(((s, v), literals[-literal]))
        chain.append((s, t))
    for key, activation in sorted(active.items()):
        size = 2 if key[0] == 'A' else 3
        slot = tuple(range(n, n + size))
        n += size
        slots[key] = slot
        fixed.update(combinations(slot, 2))
        pairs.append((slot[:2], literals[activation]))
        chain.append((slot[0], slot[-1]))
    links = [(p[1], q[0]) for p, q in zip(chain, chain[1:] + chain[:1])]
    fixed.update(links)
    switches = {}
    used = set()
    for record, (i, j, index) in enumerate(addresses):
        for h, (u, v) in enumerate(matches[index]):
            options = (set(), set())
            for side, d, e in product(range(2), repeat=3):
                a, successor = slots['A', side, i, u, d]
                _, b, _ = slots['B', side, j, v, e]
                assert (a, b) not in used
                used.add((a, b))
                options[d ^ e].add((a, b))
                fixed.add((b, successor))
            assert len(options[0]) == len(options[1]) == 4
            switches[record, h] = options
    n, fixed = substitute(n, fixed, pairs)
    assert used.isdisjoint(fixed)
    return n, fixed, switches, links[0]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O: the verifier uses assertions.')
    verify()
