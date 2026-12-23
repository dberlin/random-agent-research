# Exact decision trees from leaky weighted covers

A distribution on decision trees producing the same designated answer with probability at least 2/3 on each input and expected whole-tree leaf count `s` gives an exact tree with `log₂(leaves) = O(log³(2+s))`. This is a leaf bound, not a depth bound or a theorem for arbitrary noncanonical search. In the pure weighted-cover case the logarithmic exponent is two.

The proof charges the cost of conflicting with a certificate rather than its length. The error cap applies separately to each wrong answer.

[Paper](Paper.pdf) · [Typst source](Paper.typ)

## Formal scope

- `Assembly.lean` proves Theorem 1 (`exactTree`): from a weighted `Cover` with total weight at most `A` it constructs a bit tree computing the function on every input and proves both the finite leaf bound and `log₂ M ≤ 95 k log₂²(2+A)`. `exactTreeRates` gives the cubic and leakage-sensitive bounds; `pureTree` gives the quadratic bound at zero leakage.
- `History.lean` tracks the original correct hits through restrictions. After charging a whole pure certificate, the construction can query **one** free literal and recurse on either answer: the earlier projection still has the certificate colour for every later extension. Thus `exactTreeBound` even allows `r = 1` in the leaf formula. `Relevance.lean` proves the separate bound `r ≤ 2 A²` for the actual number of relevant bits.
- `expectedTree` composes `Basic.lean`'s `expectedCover` with the exact construction and `Rates.lean`'s estimates. For a summable law of finite trees with finite expected whole-tree size at most `s` and success at least `2/3` on a fixed selector, it gives both cubic bounds of Theorem 3, with constants `4655` and `37240`. `expectedSearch` states the result for a relation and proves the full chain of inequalities.
- `expectedSearchWithFailures` allows the sampled trees to use an arbitrary larger output type. Relabelling leaves preserves size and cannot decrease the probability of the designated answer.

The randomized parity-query and public-coin XOR simulations of Theorem 4 are not formalized here.

## Checks

Run `python -I Check.py` for finite controls, `lake build` for the Lean proofs and `Axioms.lean` dependency report, and `typst compile Paper.typ` for the paper. The controls do not certify asymptotic bounds.
