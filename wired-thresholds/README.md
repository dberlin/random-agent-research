# Real thresholds of modular sums of tables on parities

An exact MOD5 representation costs at least `n^(4/3) exp(−O(√ln n))` for fixed table arity. Each distinct wired table is charged for parity support at each port, in addition to table-to-test incidences and tests. This does not count arbitrary shared circuits. The same conclusion holds for the identity bit on valid permutation words. The paper also derives a product-fiber gap for A5.

The weight of the linear sketch is eliminated before differencing by averaging over its kernel. Row laws matching light tests force a residue decoder on the columns.

[Paper](Paper.pdf) · [Typst source](Paper.typ)

## Formal scope

**Theorem 1, both conclusions.** `WiredThresholds.mod5_lower_bound` (`Representation.lean`) and `WiredThresholds.permutation_lower_bound` (`Permutation.lean`) prove that for each `d ≥ 1` there is a `B > 0` such that for all sufficiently large lengths the cost is at least `n^(4/3) exp(−B √(log(n+2)))`. The inputs are the actual integer tables, affine parity masks and offsets, test incidences, residue sets and real threshold, with either strict or weak comparison. Index each distinct wired table once. The permutation theorem requires correctness only on valid encodings and even allows the encoding and width to vary with length. Neither theorem assumes a layout, correlation estimate, decoder, or scale inequality.

The Lean proof uses two variants of the paper's argument:

- `RowLaw.lean` groups twelve row positions into four triples. In each triple a binary character agrees on some pair. Among the 81 choices of four pairs there is therefore at least one good choice per character in every block. Counting layouts gives a single sampler for every light test. `Wiring.lean` constructs the charged cut and proves the collision obstruction. `Modes.lean` combines all heavy incidences of each table before taking a character.
- For the actual joint modes, `TableDecay.lean` adds **every port** of each long table to the sketch. `Kernel.lean` constructs a kernel shift equal to its seed on an information set. `Thin.lean` colors the coordinates and takes a large color class in this set meeting each remaining table in at most `r = ⌈3 √(log(m+2))⌉` positions. After one kernel difference, `Power.lean` uses six copies: on positions where all six shifts vanish, a sixth-root factor either cancels or loses an active position, whereas a fifth-root slope is unchanged. Averaging the surviving counts gives `wired_fifth` (`Headline.lean`) without the general mixed-field estimate. `Scale.lean` and `Bound.lean` handle the floors and asymptotic comparisons.

**Other results remain partial.** `Basic.lean` includes the finite-group junction average and a fiber-gap reduction. The independent five-fourths argument, the general conditional-mean and mixed-field estimates, parity interpolation, block correlation, the A5 projections and the quantitative A5 fiber-gap theorem are not proved here.

## Checks

Run `python -I Check.py` for finite controls, `lake build` for the Lean proofs and `Axioms.lean` dependency report, and `typst compile Paper.typ` for the paper. The controls do not certify asymptotic bounds.
