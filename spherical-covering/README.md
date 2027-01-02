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

Run `python -B certificates/angular_family_blocks.py` to generate the low-order proofs. Build each block separately to limit memory use. The number in a module name is the first order it checks.

- Partial derivative: `lake build AngularFamilyLow` checks orders 0–7. Continue with `lake build +AngularMiddleProof.FamilyUx8`, in steps of eight through `FamilyUx48`.
- Value and balance: start with `lake build +AngularMiddleProof.FamilyUV0`, in steps of four through `FamilyUV52`.
- From order 56, both series use steps of two through `FamilyUx254` and `FamilyUV254`.

`AngularFamilyHigh` and `AngularFamilyValueHigh` cover orders 256 and above analytically.

For the middle interval, `python -B certificates/angular_family_middle.py --emit` generates the scalar data, 24 parameter layers and their aggregate `AngularMiddleProof.Family46Middle`. The reported truncation and rounding bounds are interval arithmetic checks, not a Lean proof of the middle inequalities. To limit memory, build the layers sequentially (Bash):

```sh
for suffix in Scalars D{0..11} E{0..11} ''; do
  lake build "+AngularMiddleProof.Family46Middle$suffix" || exit 1
done
```

To check the packed inputs against those same layers, run:

```sh
python -B certificates/angular_family_middle_prepack.py --emit
for suffix in D{0,16,32,48,64} E{0,16,32,48,64} ''; do
  lake build "+AngularMiddleProof.Family46MiddlePacked$suffix" || exit 1
done
```

Lean proves that the packed integers equal the original signed coefficient layers packed in base $2^{768}$. This verifies the inputs, not the chart inequalities.

The last radial row of the near chart has been verified for all 101 spatial controls over the full parameter interval. To replay it:

```sh
python -B certificates/angular_family_middle_slices.py near 76 --emit
lake build +AngularMiddleProof.Family46MiddleNear76
```

The other rows are still being checked. A single row does not establish the full chart.

`lake build AngularFamilyCertificate` verifies the scalar rows and checks that the diagonal, residual and chart certificates imply the angular inequalities throughout the closed interval. It does not replay those remaining certificates.
