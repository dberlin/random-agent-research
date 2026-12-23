# Exact decision trees from leaky weighted covers

A distribution on decision trees producing the same designated answer with probability at least 2/3 on each input and expected whole-tree leaf count `s` gives an exact tree with `log₂(leaves) = O(log³(2+s))`. This is a leaf bound, not a depth bound or a theorem for arbitrary noncanonical search. In the pure weighted-cover case the logarithmic exponent is two.

The proof charges the cost of conflicting with a certificate rather than its length. The error cap applies separately to each wrong answer.

[Paper](Paper.pdf) · [Typst source](Paper.typ)

## Formal scope

`Basic.lean` proves biased purification, the split and first-mismatch charge estimates, the witness budget and the leaf bound given a tree of operations with the required invariants. It converts a summable distribution of finite trees to a weighted cover. The assembly of the operation tree, count of relevant bits, asymptotic simplification and randomized simulation are on paper.

## Checks

Run `python -I Check.py` for finite controls, `lake build` for the Lean proofs and `Axioms.lean` dependency report, and `typst compile Paper.typ` for the paper. The controls do not certify asymptotic bounds.
