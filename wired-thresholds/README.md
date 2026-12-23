# Real thresholds of modular sums of tables on parities

An exact MOD5 representation costs at least `n^(4/3) exp(−O(√ln n))` for fixed table arity. Each distinct wired table is charged for parity support at each port, in addition to table-to-test incidences and tests. This does not count arbitrary shared circuits. The same conclusion holds for the identity bit on valid permutation words. The paper also derives a product-fiber gap for A5.

The weight of the linear sketch is eliminated before differencing by averaging over its kernel. Row laws matching light tests force a residue decoder on the columns.

[Paper](Paper.pdf) · [Typst source](Paper.typ)

## Formal scope

`Basic.lean` proves the coset energy identity, weighted differencing and change of section, the balanced row-law and alternating-score steps, the residue inversion and decoder count, and the arithmetic through the two floors in the four-thirds estimate. The last deduction takes the representation charges, law and phase hypotheses and scale inequalities as inputs. It also proves averaging over finite-group product fibers. Tuple-layout existence, the analytic decay estimates and construction of the group projections are on paper.

## Checks

Run `python -I Check.py` for finite controls, `lake build` for the Lean proofs and `Axioms.lean` dependency report, and `typst compile Paper.typ` for the paper. The controls do not certify asymptotic bounds.
