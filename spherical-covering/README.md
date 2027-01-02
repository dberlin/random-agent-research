# The simplex bound for coverings by equal spherical caps

**Work in progress.** The Lean formalization is being developed autonomously, and updates are pushed here as portions are completed. At any given time this checkout may or may not build or pass verification. We will update this README when the full formalization is complete.

[Paper (PDF)](paper.pdf) · [LaTeX source](main.tex) · [Lean covering theorem](SphericalCovering.lean) · [Certificates](certificates/)

Section 5 of the paper describes the results already verified in Lean. The general theorem `UnitCapCover.of_tests` still takes comparison hypotheses; it is not a complete machine-checked proof of the paper.

## Reproduction

Run commands from this directory. Build the paper with `pdflatex -no-shell-escape -halt-on-error main.tex`, repeating until references resolve. The resulting `main.pdf` is distributed as `paper.pdf`.

Use the Lean version in `lean-toolchain` and the dependencies pinned in `lake-manifest.json`. `lake build` checks the default proof library. The larger certificate replays are separate targets. For `UnitCapCover.calibrated`, use Python 3.13 with `python-flint` 0.9.0 and GNU C++ on Linux:

```sh
python -B certificates/c16/replay.py
```

The replay generates Lean sources under `.lake/c16` and checks them with the Lean kernel. Once generation has finished, `python -B certificates/c16/replay.py --resume --batch 2` can reuse completed batches. Generated sources and build caches are not included in this repository.

For the dimension-46 angular family on `6 ≤ K ≤ 7`, generate the coefficient tables before building the optional proofs:

```sh
python -B certificates/angular_family.py --emit
python -B certificates/angular_family_residual.py --emit
python -B certificates/angular_family_value.py --emit
python -B certificates/angular_family_balance.py --emit
lake build AngularFamilyPositive AngularFamilyNegative AngularFamilyHigh AngularFamilyValueDot AngularFamilyBalance
```

The tail proofs assume bounds on the diagonal residuals. The generators check polynomial bounds and coefficient errors numerically. Lean verification of the individual certificate rows is still in progress.

For the partial derivative, `lake build AngularFamilyLow` verifies orders 0–7 and `AngularFamilyHigh` covers orders 256–1151 analytically. To replay the remaining orders individually by block, run `python -B certificates/angular_family_blocks.py`, then `lake build +AngularMiddleProof.FamilyUx8` for orders 8–15. Subsequent block names use the first order in each block, in steps of eight through `FamilyUx248`.
