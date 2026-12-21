"""Integer certificates for the minimum translated determinant cut, d = 2, ..., 8
(Section 6 of main.tex).  Standard library only.

Run:  python -I -B FerrersMin.py   (about ten seconds).  A finite check, not an
extrapolation.  Notation: NW = north-west Ferrers diagram, given by its row lengths.

The simultaneous degeneration of Section 5 reduces a bad pair to two NW diagrams.
For such diagrams left upper and right lower triangular operations preserve both.
Their products include the open set with all trailing principal minors nonzero
(eliminate from bottom right). Hence shift I attains maximum rank: its orbit
is dense and rank upper bounds are closed. Work over the algebraic closure.

At I expand det(I+A+B) by the disjoint row and column sets used by A and B.
A minor survives exactly if its board has a matching. For a fixed row and
column set all monomials give proportional rows (or columns), with signs
from their internal permutations. Retain one representative. A pair gives
a nonzero coefficient iff its row sets and column sets respectively are
disjoint and the two unions coincide. Thus for fixed disjoint P,Q, rows
use (P+I,Q+I), columns (Q+J,P+J), where + is disjoint union and I,J avoid
P,Q. In this block the remaining condition is I disjoint J. The shuffle
sign is separable: inv(P+I,Q+J)+inv(Q+I,P+J) mod 2 is |P||Q| plus terms
in I alone or J alone (the two inv(I,J) cancel). Different blocks use
disjoint rows and columns. Eliminate over Z using only unit pivots, which
remain legal over every field. A nonzero residual is NOT an upper bound;
require a zero residual for each attaining witness.

Output, one line per d: number of NW diagrams of area floor(d^2/2), number of
unordered pairs (equal diagrams included), pairs settled by the common-square
lemma (even d only), pairs certified explicitly, the minimum, and an equal-diagram
witness attaining it.  The script stops with an AssertionError if any pair falls
below the stated minimum or the witness does not attain it exactly.
"""

from collections import defaultdict
from collections.abc import Iterator
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb

Shape = tuple[int, ...]
Blocks = dict[tuple[int, int], tuple[int, ...]]


def diagrams(rows: int, area: int, cap: int) -> Iterator[Shape]:
    if not rows:
        if not area:
            yield ()
        return
    for width in range((area + rows - 1) // rows, min(cap, area) + 1):
        for tail in diagrams(rows - 1, area - width, width):
            yield (width, *tail)


def blocks(shape: Shape) -> Blocks:
    parts = defaultdict(list)
    # The shortest selected row gets the smallest selected column. Any
    # matching can be uncrossed this way because row neighborhoods nest.
    for size in range(len(shape) + 1):
        subsets = [(sum(1 << i for i in s), s) for s in combinations(range(len(shape)), size)]
        for row_mask, rows in subsets:
            bounds = tuple(shape[i] for i in reversed(rows))
            for col_mask, cols in subsets:
                if all(j < limit for j, limit in zip(cols, bounds)):
                    parts[row_mask & ~col_mask, col_mask & ~row_mask].append(row_mask & col_mask)
    return {key: tuple(masks) for key, masks in parts.items()}


@cache
def unit_rank(rows: tuple[int, ...], cols: tuple[int, ...]) -> tuple[int, bool]:
    matrix = [[int(not (i & j)) for j in cols] for i in rows]
    rank = 0
    while matrix:
        pivot = next(((i, j) for i, row in enumerate(matrix)
                      for j, x in enumerate(row) if abs(x) == 1), None)
        if pivot is None:
            return rank, not any(map(any, matrix))
        i, j = pivot
        row = matrix.pop(i)
        terms = [(k, x) for k, x in enumerate(row) if x]
        for other in matrix:
            scale = row[j] * other[j]
            if scale:
                for k, x in terms:
                    other[k] -= scale * x
        rank += 1
    return rank, True


def certify(left: Blocks, right: Blocks, goal: int, witness: bool = False) -> None:
    total = 0
    for (p, q), rows in left.items():
        cols = right.get((q, p))
        if cols is None:
            continue
        lower, exact = unit_rank(rows, cols)
        if witness and not exact:
            raise AssertionError('uncertified upper rank')
        total += lower
        if total >= goal and not witness:
            return
    if not witness or total != goal:
        raise AssertionError((total, goal, witness))


def check(d: int, goal: int, expected_shapes: int) -> None:
    t = d // 2
    shapes = list(diagrams(d, d * d // 2, d))
    if len(shapes) != expected_shapes:
        raise AssertionError('incomplete enumeration')
    data = {s: blocks(s) for s in shapes}
    explicit = 0
    for left, right in combinations_with_replacement(shapes, 2):
        # For even d, a common t-square and an identity on its complement
        # already give all sum_j binom(t,j)^2 complementary minor pairs.
        if d % 2 == 0 and min(left[t - 1], right[t - 1]) >= t and comb(d, t) >= goal:
            continue
        certify(data[left], data[right], goal)
        explicit += 1
    witness = (d,) * t + ((t,) if d % 2 else ()) + (0,) * t
    certify(data[witness], data[witness], goal, witness=True)
    total = comb(len(shapes) + 1, 2)
    print(d, len(shapes), total, total - explicit, explicit, goal, witness)
    unit_rank.cache_clear()


if __name__ == '__main__':
    print('d diagrams unordered_pairs common_square explicit minimum equal_diagram_witness')
    for side, (minimum, count) in enumerate(
        [(2, 2), (4, 3), (6, 8), (18, 20), (20, 58), (68, 169), (70, 526)], 2
    ):
        check(side, minimum, count)
