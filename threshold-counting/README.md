# Deterministic additive counting for polynomial thresholds

One input-dependent empirical list approximates the joint distribution of the threshold bits in total variation. For local scope `d`, input length `L`, error `ε` and integer score widths `bᵢ ≥ 2`, bit cost is `(L + 1/ε + ∏ bᵢ)^{O(2^d)}`. Equality is included. At fixed degree and polynomial integer magnitudes, `O(log L / log log L)` thresholds are allowed, also on independent standard Gaussians. This is not relative counting or an input-independent generator.

Theorem 3 compresses local products by comparing continuations of smaller scope. Lemma 5 packs the signed frequency blocks into one mixed-radix integer so the cost of the desired precision is not multiplied across tests.

[Paper](Paper.pdf) · [Typst source](Paper.typ)

## Formal scope

**Partial.** Theorem 3 now has an executable rational compressor. `ProductPanel.supported_compression` in `RationalSupport.lean` proves positive support and simultaneous error at most `ρ` on the returned occurrences for every ordered finite panel of valid products. `RationalLoop.lean` proves the exact list length (`count_eq`), prefix and full error (`loop_error`, `compress_error`) and the counted program's invocation recurrence (`compress_cost`) and bound (`compress_cost_bound`). `Recursive.lean` supplies the real-law existence theorem and the numerical bound on that recurrence. Invocation counts are not bit costs.

`FiniteCounting.lean` (`integer_counting`) proves the supported-list conclusion for arbitrary sums of local **integer** tables under finite product laws, including zero-mass symbols. The input scores already include subtraction of the thresholds. A Lean width parameter `b i` represents paper width `b i + 2`; the range condition is `|Sᵢ| < 2^(b i + 1)`. Equality at zero is accepted. One nonempty list works for every Boolean event with error at most `3ε/4`. The theorem bounds the sampled panel size and the invocation recurrence; it assumes no Fourier, sampling or phase-approximation data.

- `Fourier.lean`, `Digits.lean` and `Blocks.lean` prove discrete inversion, the exact signed dyadic decomposition and coefficient bounds. Discrete summation by parts and two harmonic tails give the twisted norm bound, without differentiating the coefficients.
- `Panel.lean` combines the blocks with `Packing.lean` and proves the joint identity, factorization, and the `B`, `B²`, `B⁵` bounds on pattern count, box count and Fourier budget. `Rounding.lean` rounds both coordinates toward zero on a rational grid. `IntegerCounting.lean` applies `packed_counting` to these local factors.
- `PrimeGrid.lean`, `Sampler.lean` and `Progressions.lean` prove the prime-grid sampler, including cyclic bias, support and the arbitrary-real-frequency conclusion of Lemma 4. `SamplingList.lean` gives sparse rational occurrence lists (`cyclicList`, `progressionList`), with proofs of their weights and length. For binary width bound `b` and cyclic tolerance `η`, the per-box bound is `K · 32(K+1)² · Q`, where `K = ⌈4(b+1)/η⌉` and `Q = ⌈32/η²⌉`.

`RationalInput.lean` and `Monomials.lean` prove `rational_counting` and `monomial_counting` on the original comparisons. They clear positive denominators, handle repeated powers on both cubes, bound widths by input bits and prove the same supported-list guarantee with rational estimates in `[0,1]`. These results use the concrete phase evaluator, not the exact-real rounding argument above. `Machin.lean`, `Taylor.lean` and `RationalTurn.lean` give a rational contraction within `2^(-p)` for every rational turn. `RationalLocal.lean` and `RationalPanel.lean` propagate the error for any fixed ordering of the packed digits.

`RationalGreedy.lean` implements the list-order minimum and exact rational scoring with replacement. `rational_selection` bounds the error of the actual returned occurrences, including ties. `RationalProduct.lean` constructs each child without joining scopes: it drops unread factors, restricts touched ones, conjugates the row and computes the real part of the empirical mean. `ProductPanel.child_valid`, `child_value` and `child_length` check the scope decrease, value and factor-count bound.

`RationalStep.lean` computes and caches the whole matrix for each coordinate; `step_error` uses the smaller-scope estimates and `step_cost` counts the children. The input supplies coordinate, alphabet and test orders. The empty coordinate list and scope zero both require only the root invocation.

`RationalRoster.lean` builds the sampled tests from the ordered comparisons. Every occurrence has positive mass, so merging repeated indices needs no weight summation. `support_iff` and `panelRoster_size` check the support and its size. `SamplingWidth.lean` bounds the integer operands before modular reduction and the binary size of each rational mass, including the singleton period.

`PanelCost.enumeration` bounds the total occurrences generated before deduplication as well as the resulting panel length. `PanelCost.invocation` bounds the list length in every recursive call by a polynomial in the dimension, sum and product of the shifted score widths, and reciprocal error for fixed scope. These are list sizes, not bit-operation counts.

`RationalExecute.lean` compiles the rational phase tables and uses the particular list's test accuracy for all events (`execute_spec`). `ProductPanel.tables_spec` in `RationalQueries.lean` certifies the output of `ProductPanel.tables` on the original rational tables. For every event the returned frequency lies in `[0,1]` and differs from its exact probability by at most `3ε/4`. The same run supplies positive support, the exact list length and the invocation bound. `solve_spec` treats summands with an explicit denominator and cap.

`GaussianHybrid.lean` and `GaussianPolynomial.lean` prove independent coordinate replacement for real polynomial comparisons, including constant slices and ties. `GaussianAtomic.lean` identifies the product of atomic laws with the finite rational event mass. `Grid.estimate_spec` in `GaussianGrid.lean` proves error at most `13ε/32` for the actual estimator on any supplied rational grid satisfying both one-dimensional tail bounds. Real powers are retained, even with repeated variables; zero exponents do not consume coordinates.

`GaussianWeights.lean` computes the positive rational inverse-power weights. `GaussianCells.lean` and `GaussianMass.lean` prove the standard-normal quadrature, truncation and normalization estimates. `GaussianExecute.lean` bounds both ray errors, including a cut at a midpoint atom. `Normal.estimate_spec` proves the `13ε/32` guarantee against the actual independent standard Gaussian integral, with no grid or approximation hypotheses.

`RationalWidth.lean` bounds both parts of each product after restriction and conjugation. `Descends.mean_payload` bounds any depth-`j` fresh real average by `2(2^j R + floor(log₂ m) + 2)` bits, where `R` is the root table payload and `m` the list length. `BinarySize.lean` and `GaussianWidth.lean` give explicit numerator and denominator budgets for the rational mesh, raw weights, every partial normalizer and the normalized grid.

`SelectionWidth.lean` bounds partial sums, scores and both integer cross-products used to compare candidates at every draw. `ProductPanel.recursive_comparison` applies this to the actual nested caches and the recursively computed empirical means. The width depends on the original table payload, descent depth, panel and alphabet sizes, weight width and list lengths; deeper score widths do not accumulate.

`PhaseWidth.lean` bounds the precision chosen from the rational tolerance, the Machin sums, the angle after reducing arbitrary signed turns, and both the running Taylor sum and the next term. `PhaseWidth.turn_bits` gives a polynomial bound on the combined binary length of the contracted rational output.

`BudgetWidth.lean` bounds the tolerance payload and list length along the recursion, including the initial panel and singleton descendants. `BudgetPath.list_length` uses the logarithm of the reciprocal tolerance, not the binary length of its denominator.

`CompiledWidth.lean` constructs the factor rows from local settings, at most `a^d` per factor for maximum alphabet size `a`. `ProductPanel.compiled_mean` and `ProductPanel.compiled_comparison` carry the signed frequency and local integer bounds through compilation and Gram descents to the fresh mean and the selector’s cross-products.

`InvocationWidth.lean` covers the support-repaired panel used by `execute`. `Invocation.bounds` controls the tolerance and sample length from the root parameters. `execute_comparisons` gives one root-data bound for every draw and candidate comparison, even allowing arbitrary words and pin sets in the recursive calls.

Still needed for both full running-time theorems: end-to-end bit-operation bounds, including sampler construction, phase generation, operation counts and bit costs per recursive call.

## Checks

Run `python -I Check.py` for finite controls, `lake build` for the Lean proofs and `Axioms.lean` dependency report, and `typst compile Paper.typ` for the paper. The controls do not certify asymptotic bounds.
