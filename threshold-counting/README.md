# Deterministic additive counting for polynomial thresholds

One input-dependent empirical list approximates the joint distribution of the threshold bits in total variation. For local scope `d`, input length `L`, error `ε` and integer score widths `bᵢ ≥ 2`, bit cost is `(L + 1/ε + ∏ bᵢ)^{O(2^d)}`. Equality is included. At fixed degree and polynomial integer magnitudes, `O(log L / log log L)` thresholds are allowed, also on independent standard Gaussians. This is not relative counting or an input-independent generator.

Theorem 3 compresses local products by comparing continuations of smaller scope. Lemma 5 packs the signed frequency blocks into one mixed-radix integer so the cost of the desired precision is not multiplied across tests.

[Paper](Paper.pdf) · [Typst source](Paper.typ)

## Formal scope

**Partial.** `Recursive.lean` proves the accuracy and list length of Theorem 3 (`recursive_compression`) for finite product laws on supported alphabets. It splits local products, recursively estimates the Gram entries at smaller scope, realizes greedy counts as a list and proves the prefix hybrid identity. This is an existence proof using classical choices, not an executable tie-broken rational algorithm. `calls_bound` bounds the full-matrix invocation recurrence, not the bit cost of an implementation.

`Packing.lean` proves mixed-radix expansion from twisted single-digit expansions and the single accuracy charge for a cyclic sampler. `Counting.lean` (`packed_counting`) combines these with per-factor rounding, compression and evaluation of the original answers. It gives one list with error at most `3ε/4` for every event and a bound on the invocation recurrence in terms of the sampled support size.

Still needed for Theorem 1: construct the threshold blocks and prove their identities, coefficient and twisted bounds; construct the short rational sampler and bound its support; implement phase rounding, selection and exact rational arithmetic with bit costs. For Theorem 2, `Basic.lean` proves the one-coordinate polynomial boundary estimate, not the Gaussian grid algorithm or its full analysis.

## Checks

Run `python -I Check.py` for finite controls, `lake build` for the Lean proofs and `Axioms.lean` dependency report, and `typst compile Paper.typ` for the paper. The controls do not certify asymptotic bounds.
