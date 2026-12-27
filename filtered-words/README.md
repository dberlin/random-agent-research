# filtered-words: Lean 4 / Mathlib formalization of FilteredWords

Source note (read only): `E:/sources/approach/indexzpp/joins/round-184/FilteredWords.md`, with the
script `FilteredWords.py` beside it.

## Build

```
export PATH="/e/sources/papersandlean/supplement/.toolchain/lean-4.36.0-windows/bin:$PATH"
lake --packages=E:/sources/papersandlean/.lake/v436/local.json build
```

Lean 4.36.0, the shared Mathlib revision `fc4f59e5`, `warningAsError = true`. Every file under
`FilteredWords/` is a module of the library (`globs`). `FilteredWords/Headline.lean` lists the
headline theorems and ends with `#print axioms` for each one. Every theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`. The development has no `sorry`, no `axiom`, no
`native_decide` and no cited hypotheses. It is about 13,200 lines in 46 files.

## What the note proves

The note gives an unbiased list estimator for the total weight `Z` of the **distinct** words of an
ambiguous decomposable program (Vatsa–Eiers) that pass a linear nonzero test over a field. The test
bit must be parse invariant. The estimator satisfies display (1):
`E X_x = w(x)` and `E[X_x Ẑ] ≤ (1+1/K)^s w(x) Z`. It is exact at zero on every tape, and it yields
an FPRAS, a direct sampler and a pointwise sampler. Section 6 adds two results: representative
counters on linear matroids, and an application to the coefficient mass of independent monomials of
monotone circuits.

## Result → Lean theorem

| Note | Lean | File |
|---|---|---|
| Model (§1): programs, parses, words, multiplicities, flows | `Program`, `Program.WF`, `Tree`, `Program.Valid`, `word`, `vec`, `mult`, `flow` | Defs.lean |
| Estimator (§2): candidates, `÷ m_g(x)`, one thinning per gate | `Program.cand`, `procX`, `Xw`, `Zhat` | EstDefs.lean |
| **Theorem (§1), display (1) + exact zero** | `Program.estimator_theorem` (s bounds parse size), `Program.estimator_theorem_card` (s = number of gates), `Program.moment_bound` (any thinning with the §2 properties) | MainTheorem.lean |
| FPRAS (§§1, 5: K ≥ 32s/ε², Chebyshev, median of O(log 1/δ) runs) | `Program.fpras_filtered`; abstract: `fpras`, `fpras_delta`, `K_choice`, `median_mem`, `many_failures`, `chebyshev_rel(_strict)` | MainTheorem, Moments |
| Direct sampler (§5), marginal ≥ w/(CZ), TV ≤ 1−1/C ≤ s/K | `Program.sampler_filtered`; `MomentEstimator.q_lower`, `tv_le`, `tv_le_s_div_K` | MainTheorem, MomentsSampler |
| Pointwise sampler (§5): pooling, leave-one-out, tail bound, choice of t, p_* = 2^(-3N²), dyadic rounding | `Program.pointwise_sampler_filtered`; `MomentEstimator.pooled_lower`, `lower_tail`, `pooled_upper`, `pointwise_sampler(_rounded/_of_threshold)`, `t_choice`, `doubling_stops_threshold`, `pstar_bound`, `roundProb_close`, `roundProb_zero` | MomentsSampler, MomentsRounding |
| §2 rank sampler (sort, greedy independent layers, bands, groups, uniform slot) | `thinRank` | Thin*.lean |
| §2 descending-layer observation `iw ≤ W` | `descending_layer` | ThinLayers.lean |
| §2 unbiased, forcing raises live mass ≤ W/K, first layer spans | `thinRank_props` (an instance of the interface `ThinProps`) | Thin.lean, ThinSpec.lean |
| §2 output size ≤ (DK+1)(1+⌊log₂ M⌋); list recurrence B=(8PK)^4 | `thinRank_length_le`, `list_recurrence` | Thin.lean |
| §2 exact zero (span argument) | `Program.Zhat_eq_zero_iff` | Planting.lean |
| §3 planting, displays (2), (3); unbiasedness; flows sum to one | `Program.planting`, `Program.Ex_Xw`, `Program.Ex_meas_procX`, `Program.flow_sum` | Planting*.lean |
| §4 first extras (main step) | `Program.first_extras` (also `first_extras_gen`, `bstat`, `replacement`, `antichain_sum_le`) | FirstExtras*.lean |
| §6 Vandermonde compression over F(z) | `compress_linearIndependent_iff` | Compress.lean |
| §6 wedge test, dim binom(k,p), tensor products for several matroids | `wedgeTest_ne_zero_iff`, `compress_wedgeTest_ne_zero_iff`, `finrank_wedgeSpace`, `tensorTest_ne_zero_iff`, `piTensorTest_ne_zero_iff`, `finrank_piTensor` | Wedge.lean |
| §6 principal partition, first-hit lemma, minimization criterion, density gap | `Counter.layer_maxDensity`, `Counter.density_antitone`, `Counter.sum_layerRank_le`, `Counter.firstHit`, `Counter.density_le_liveMass`, `Counter.neg_min_iff`, `Counter.density_gap` | CounterPartition.lean |
| §6 protected basis, dyadic bins (≤ 2dK+1 per layer), Chernoff, union bound | `Counter.numBins_le`, `Counter.Ex_out`, `Counter.liveMass_out_pos_iff`, `Counter.contrib_le_div`, `Counter.chernoff`, `Counter.layered_counter(_rat)` | Counter*.lean |
| §6 representative counters (entry `linear-extension-counter`) | `linear_extension_counter`, `counter_K_choice` (K = O(ε⁻²(1+q log(n+1)+log 1/δ))), `card_small_subsets_le` ((n+1)^q queries) | MatroidCounter.lean |
| §6 lower bound binom(k,p) | `binomial_records_lower_bound` | Wedge.lean |
| §6 circuit application (entry `matroid-monomial-mass`) | `Circuit.circuit_application`, `Circuit.circuit_fpras`, `Circuit.Zacc_eq_mass`, `Circuit.mass_eq_zero_of_card_lt` | Circuit*.lean |
| §1 example: ambiguous CNF grammar with matrix filter | `gram_fpras`, `gram_estimator`, `gram_sampler`, `gram_Zacc_eq`, `gram_parseInv`; bridge to Mathlib CFGs: `mem_language_toCFG_iff` | Grammar*.lean |
| §1 example: ROABP coefficient strings; odd path count over F₂ | `roabp_fpras`, `Zroabp_eq_coeff`, `parity_fpras`, `parity_entry_ne_zero_iff` | GrammarFPRAS, GrammarROABP, GrammarParity |
| §7 finite controls (81; 256, 8, 1383589/18432; 6561) | `Controls.check_layers_eq`, `Controls.check_program_eq`, `Controls.check_truncation_eq` (kernel evaluation, `decide +kernel`) | Controls*.lean |

## Modelling choices

- **Randomness.** Randomness is a uniform element of a finite type (`Ex`, `Pr` in Basic.lean).
  The coin of one thinning step on lists of length ≤ n is `Fin n → Fin (2^n)`, so it is a bounded
  number of fair bits. Each group takes slot `ω j mod a`, which is uniform because the group size
  `a` divides `2^n`.
- **Shared vector space.** All gates share one vector space `V`, and `D = finrank V`. This is the
  note's "dimension at most D" with smaller gates embedded.
- **Weights.** Weights are nonnegative reals. This includes the note's rationals.
- **Machine model.** Running time is modelled at the level the note's own argument uses: explicit
  list-size bounds (`thinRank_length_le`, `list_recurrence`) and explicit program sizes in the
  applications (gate and piece counts, parse sizes, `finrank V = 2^(ch)` in the circuit
  application). There is no bit-level cost model.

## Not formalized

These are cited or remark-level parts of the note. None of them is a hypothesis of any Lean theorem.

- **Polynomial bit complexity of the arithmetic.**
  - Gaussian elimination and fraction-free elimination over ℚ, finite fields and F(z) run in
    polynomial bit time (Edmonds 1967; Bareiss 1968).
  - The note's denominator and magnitude bounds for vector entries and masses (§2, last
    paragraph; §6, linearization) are not formalized.
  - The Lean theorems are about the mathematical algorithm and its explicit list sizes. Statements
    of the form "polynomial bit time" are therefore not Lean theorems.
- **Computing the principal partition by submodular minimization.** This uses Iwata–Fleischer–
  Fujishige 2001 and only matters for running time. The mathematics the bisection uses is proved:
  the sign criterion `Counter.neg_min_iff` and the density gap `Counter.density_gap`.
- **Remarks without a stated result.** "Linear nonzero tests, not squared norms, are essential"
  and the provenance and search remarks of §7 are not formalized.

## Differences from the note (no mathematical errors found)

- **Bounds that came out stronger.** These are the bins per layer (`2dK` rather than `2dK+1`),
  the support (`(2K+1)·rank` is proved, while `(2K+2)·rank` is stated), and the thinning output
  size (`DK(1+⌊log₂M⌋)` is the actual bound).
- **Promise not needed for §4.** The first-extras bound holds without the parse-invariance
  promise (`first_extras_gen`). The promise is used only to relate `Ẑ` to accepted words.
- **Circuit encoding.** Tokens are needed only at sum gates. Padding can sit inside the token
  leaf's word, so the note's auxiliary padding gates are not needed. Words still identify circuit
  parses uniquely.
- **Grammar example.** Deleting empty languages first is not needed.
