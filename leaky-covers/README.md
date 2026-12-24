# Exact decision trees from leaky weighted covers

A distribution on decision trees producing the same designated answer with probability at least 2/3 on each input and expected whole-tree leaf count `s` gives an exact tree with `log₂(leaves) = O(log³(2+s))`. This is a leaf bound, not a depth bound or a theorem for arbitrary noncanonical search. In the pure weighted-cover case the logarithmic exponent is two.

The proof charges the cost of conflicting with a certificate rather than its length. The error cap applies separately to each wrong answer.

[Paper](Paper.pdf) · [Typst source](Paper.typ)

## Formal scope

- `Assembly.lean` proves Theorem 1 (`exactTree`): from a weighted `Cover` with total weight at most `A` it constructs a bit tree computing the function on every input and proves both the finite leaf bound and `log₂ M ≤ 95 k log₂²(2+A)`. `exactTreeRates` gives the cubic and leakage-sensitive bounds; `pureTree` gives the quadratic bound at zero leakage.
- `History.lean` tracks the original correct hits through restrictions. After charging a whole pure certificate, the construction can query **one** free literal and recurse on either answer: the earlier projection still has the certificate colour for every later extension. Thus `exactTreeBound` even allows `r = 1` in the leaf formula. `Relevance.lean` proves the separate bound `r ≤ 2 A²` for the actual number of relevant bits.
- `expectedTree` composes `Basic.lean`'s `expectedCover` with the exact construction and `Rates.lean`'s estimates. For a summable law of finite trees with finite expected whole-tree size at most `s` and success at least `2/3` on a fixed selector, it gives both cubic bounds of Theorem 3, with constants `4655` and `37240`. `expectedSearch` states the result for a relation and proves the full chain of inequalities.
- `expectedSearchWithFailures` allows the sampled trees to use an arbitrary larger output type. Relabelling leaves preserves size and cannot decrease the probability of the designated answer.

- `Locate.simulate` and `Locate.cover_simulation` in `Simulation.lean` prove Theorem 4 for an arbitrary bit tree and then for the tree obtained from the cover. Each round of `Search` asks five parities. Each round of `Exchange` sends one five-bit vector from each party and leaves the answer public. One uniform finite tape law gives error at most `1/6` on each input, with at most `140 log₂ M` queries and `280 log₂ M` bits. The one-leaf case uses no rounds.
- `Subtree.lean` names leaves separately even when they share an output. `Parity.lean` indexes coefficients by literals, so repeated or contradictory tests need no pruning. `Contraction.lean` charges the opposite side of the chosen test and proves the conditional factor `163/192`.

- `Promise.lean` concerns a different domain: trees may query only the coordinates of a promised output vector. `Promise.lower` proves that if every prescription of at most `k` coordinates occurs with either label, every reached leaf requires more than `k` distinct queries and at least `2^(k+1)` leaves are reached. `Promise.votes` gives literal weights of total `8/3` and leakage `1/3` when at least three quarters of the coordinates agree with the label. These lemmas do not by themselves construct a majority image with both properties.

## Checks

Run `python -I Check.py` for finite controls, `lake build` for the Lean proofs and `Axioms.lean` dependency report, and `typst compile Paper.typ` for the paper. The controls do not certify asymptotic bounds.
