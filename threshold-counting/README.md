# Deterministic additive counting for polynomial thresholds

One input-dependent empirical list approximates the joint distribution of the threshold bits in total variation. For local scope `d`, input length `L`, error `ε` and integer score widths `bᵢ ≥ 2`, bit cost is `(L + 1/ε + ∏ bᵢ)^{O(2^d)}`. Equality is included. At fixed degree and polynomial integer magnitudes, `O(log L / log log L)` thresholds are allowed, also on independent standard Gaussians. This is not relative counting or an input-independent generator.

Theorem 3 compresses local products by comparing continuations of smaller scope. Lemma 5 packs the signed frequency blocks into one mixed-radix integer so the cost of the desired precision is not multiplied across tests.

[Paper](Paper.pdf) · [Typst source](Paper.typ)

## Formal scope

`Basic.lean` proves the finite simultaneous compression step from entrywise Gram error, including the greedy score and energy estimates and restoration of a common suffix contraction. It also proves the precision and depth inequalities, product and hybrid estimates, the half-period test, transfer under uniform approximation and the two-jump bound for polynomial comparisons on one coordinate. The recursive algorithm, mixed-radix Fourier panel, Gaussian grid construction and complete bit-cost proof are on paper.

## Checks

Run `python -I Check.py` for finite controls, `lake build` for the Lean proofs and `Axioms.lean` dependency report, and `typst compile Paper.typ` for the paper. The controls do not certify asymptotic bounds.
