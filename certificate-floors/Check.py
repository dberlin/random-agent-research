"""Independent finite controls for the row and the weighted gate inequality."""

from itertools import combinations, product
from math import comb, isqrt


def check_volumes() -> None:
    for j in (3, 4, 5, 12, 32, 100):
        k = 100 * j
        volume = sum(comb(k, i) for i in range(j + 1))
        assert volume <= 2 ** (10 * j)
        assert ((volume << j) + 2) * volume < 2 ** (k - j - 1)


def check_row() -> None:
    # Translate the length-16 affine truth tables by x0*x1 + x2*x3.
    # This small row tests the three properties, not the asymptotic parameters.
    row = {
        sum(
            (((a & i).bit_count() + b + (i & 3 == 3) + (i & 12 == 12)) % 2) << i
            for i in range(16)
        )
        for a in range(16)
        for b in (0, 1)
    }
    assert {x.bit_count() for x in row} == {6, 10}
    assert min((x ^ y).bit_count() for x, y in combinations(row, 2)) == 8
    for positions in combinations(range(16), 3):
        mask = sum(1 << i for i in positions)
        assert len({word & mask for word in row}) == 8
    for x in range(1 << 16):
        if x in row:
            assert all(x ^ (1 << i) not in row for i in range(16))
            continue
        differences = [x ^ y for y in row]
        near = [mask for mask in differences if mask.bit_count() < 4]
        assert len(near) <= 1
        extra = (near[0] & -near[0]) if near else 0
        assert all(mask.bit_count() + 4 * bool(mask & extra) >= 4 for mask in differences)


def check_gates() -> None:
    # Squared prices give exact integer square roots. Exhaust all partial assignments.
    prices = ((1, 9), (16, 4), (4, 4))
    cap = sum(isqrt(a * b) for a, b in prices) ** 2
    assignments = list(product((0, 1), repeat=3))
    cubes = []
    for fixes in product((None, 0, 1), repeat=3):
        cost = sum(pair[b] for pair, b in zip(prices, fixes) if b is not None)
        mask = sum(
            1 << i
            for i, bits in enumerate(assignments)
            if all(v is None or v == b for v, b in zip(fixes, bits))
        )
        cubes.append((mask, cost))
    for table in range(1, 255):
        zero = min(cost for mask, cost in cubes if not mask & table)
        one = min(cost for mask, cost in cubes if mask & table == mask)
        assert zero * one <= cap


if __name__ == "__main__":
    check_volumes()
    check_row()
    check_gates()
    print("Passed: six volume bounds, 65,536 row inputs, 560 projections, 254 nonconstant gates.")
