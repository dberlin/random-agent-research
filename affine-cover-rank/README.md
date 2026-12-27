# Fourier support versus rank for XOR tables on unions of affine pieces

Paper: `Paper.typ` / `Paper.pdf`. Lean 4 / Mathlib formalization: the `.lean` files in this
directory, all in the namespace `AffineCoverRank`. Finite checks: `Check.py` (standard library
only, a few seconds; not part of any proof).

## Results

Setting: `G = F_2^n`, `N = 2^n`, a nonzero label `f : G → ℝ` with Walsh support of size `k`, row set
`X = C_1 ∪ … ∪ C_s` a union of `s` affine subspaces (arbitrary directions, overlaps allowed), column
set `Y ⊆ G` arbitrary, `r` = real rank of `(f(x+y))_{x∈X, y∈Y}`, and a fixed floor
`|X ∩ (z+Y)| ≥ δN` for every `z`, with `0 < δ ≤ 1`. Logarithms are base two.

- **Theorem 1.** `log k ≤ M_δ log²(2s) log(2sr)` with an explicit `M_δ` (`M_1 ≈ 1.9·10^5`).
- **Theorem 2.** If every piece has codimension at most `c`:
  `log k ≤ M_{δ/2} (8+3 log(1/δ))³ (1+c)² (1+c+log r)`, independently of `s`.
  Direct isolation gives the sharper `log k ≤ 1 + log M + 2w(24 log(3M) + 48w + 1)`
  with `w = c+1`, `l = ⌈3(c+2+log(1/δ))⌉`, `M = 2^(l+1) r`. In particular the
  representation floor contributes only a logarithm, even when the number of pieces is unrestricted.
- **Corollary 1.** For sign labels with `log k ≥ αn` and `log(2s) = O(log n)` or `c = O(log n)`,
  `n = O(log(2+r) (log log(4+r))²)`, so the trivial protocol is that efficient.
- **Theorem 3.** For coordinate subcubes with overlap at most `B`, with `R = log(2r/δ)`:
  `log k ≤ 81 δ^{-1} R log(2 + B max(1, s/R))`; polynomial in `r` when `s = O(log k)`.
- **Theorem 4.** For arbitrary affine pieces, with `L = log(2k)`:
  `L ≤ F_δ log²(2 + s/L) log(2sr)` with an explicit `F_δ`.
- **Theorem 4′.** `L ≤ F′_δ log(2 + s/L) log(2sr)`. Applying Theorem 5 at the same reduced width
  as in Theorem 4 saves one logarithm of the ratio. With the constants of Section 1,
  `C_δ = (2^18 B_δ/γ)(c₀ + 10 + log(1/γ) + 2B_δ)` and `F′_δ = max(8,d₀,(338C_δ)²,339C_δ)`.
  For `s ≤ L log^a(2L)` with fixed `a > 0` this gives `log(2+r) = Ω(L/log log(4L))`.
- **Corollary 2.** If `s ≤ C log(2k)` then `k ≤ (2+r)^{D(C,δ)}`. For sign labels with
  `log k ≥ αn` and `s ≤ C₁ n`, deterministic communication of the restricted (nonconstant) table is
  `Θ(log(2+r))`. With full Walsh support and `s = O(n)`, the rank is `2^{Ω(n)}`.
- **Theorem 5 (list bound).** For a nonzero `h` on `F_2^m` with sparsity `K` and parity tests of
  width at most `w ≥ 1` accepting every point with probability at least `γ` under a law `μ`, with
  `sp(hV) ≤ M` (`M ≥ 1`) for every test in the support and `P = 10 + log(M/γ) + w`:
  `log K < 1024 w ⌈64P/γ⌉ ≤ 2^17 (w/γ) P` (the `+ w` may be dropped if `h` is nowhere zero).
  Linear in `w`, no count of tests.
- **Theorem 5′.** Modulo a common `D`-dimensional frequency subspace, let `q` count the occupied
  cosets, `U_i` be the images of the parity scopes, and `λ = max_{L ≠ 0} E_i dim(U_i ∩ L)/dim L`
  over quotient subspaces (zero in the zero space). Then `γ ≤ M/q + λ log q`. If
  `λ log K ≤ γ/2`, this gives `log K ≤ log M + D + 1 + log(1/γ)`. This sufficient condition
  is not automatic even for width one: for the inner-product sign on `2n` bits and uniform
  tests `1{x_i = b}`, every `D < n` leaves `λ log K ≥ 2`.
- **Theorem 5″.** For arbitrary real labels and width at most one (including constants),
  `γ sp(h) ≤ E_i sp(h V_i) ≤ max_{μ_i > 0} sp(h V_i)` without an overlap assumption. Two
  equally likely complementary tests on one `x` bit in the preceding example attain equality.
  At width two the packet `(3,−1,−1,−1)` loses its cancellation on replacing coefficients by
  signs. A separate cover disproves the inequality itself at every width `w ≥ 2`.
- **Shared auxiliary input.** A mask may test a fixed parity of the primary input
  against an arbitrary function of `h` shared auxiliary bits. Under pointwise
  coverage `γ`, the expected number of primary frequencies in the masked support
  is at least `γ` times the original number. If every masked sparsity is at most
  `M`, full sparsity is at most `2^h M/γ`. The parity direction may vary between
  masks but not with the auxiliary bits.
- **Common allowed spectrum.** Even with exact half coverage and one allowed
  set of `7^k` frequencies, balanced width-three tests can force the compatible
  spectra onto one line. Every nonzero member has magnitude ratio `3^k` and
  squared mass `(8/3)^k` times its squared peak. This rules out uniform
  flattening, not a bound on support size.
  At coverage `1/3`, a second width-three example has a quarter of its energy
  outside the allowed set. Even those `5^k` outside coefficients have a forced
  magnitude ratio `2^k`.
- **Quarter bound.** For any real label and tests on three parity readings accepting an even
  number of the eight answers, `(γ − 1/4) sp(h) ≤ E sp(hV)`. This includes all width-two
  tests and balanced three-bit tests. Directions can differ across tests. The proof allows
  leakage on completely cancelled packets instead of requiring exact preservation of zeros.
  [Octet.lean](Octet.lean) proves the local inequality; [Quarter.lean](Quarter.lean)
  proves the physical mask identity, normal form and weighted conclusion (`Quarter.even_three`).
- **Punctured cubes.** For `h = 1{x ≠ 0}` on `w` bits, choose a uniform linear `j`-space
  (`1 ≤ j < w`) and accept zero and all points outside that space. Then `K = 2^w`, `M = 2^(w−j)` and
  `γ = (2^w−2^j)/(2^w−1) > 1/2`. At width two `M = 2 < 8/3 = γK`. Hyperplanes give
  `log K − log M = w−1` even at `M = 2`. This uses a label with a zero.
- **Theorem 5‴ (mere coverage).** For a cover by any number of affine flats of
  codimension at most `w ≥ 1`, if each intrinsic restriction has sparsity at most `M`,
  `log K ≤ 1 + log M + 2w(24 log(3M) + 48w + 1)`. In particular a probability
  floor on the tests is unnecessary. The representation floor on the XOR table
  yields `log k ≤ 195 log(2s/δ) log(2sr/δ)`.
- **Theorem 6.** For arbitrary affine pieces, with `w₀ = ⌈log(8s/δ)⌉`:
  `log k ≤ 2^18 (w₀/δ)(8w₀ + log r)`, a single logarithm of `s`. If `s ≤ C L^B` with
  `L = log(2k)`, then `log(2+r) ≥ L / (D log(2L))` with explicit `D = D(B, C, δ)`. This improves
  Theorem 1 asymptotically by a factor `log(2s)`. For `s = L^B` with fixed `B > 1`, Theorems 4′
  and 6 give the same order, not a polynomial bound. For `s = O(L)` both ratio bounds give
  polynomial support (Corollary 2).
- **Corollary 3.** For sign labels with `log k ≥ αn` and `s` polynomial in `n` (or codimension
  `O(log n)`), deterministic communication is `O(log(2+r) log log(4+r))`; this replaces the
  `(log log)²` of Corollary 1 by `log log`.
- **Spectral incidence.** Let `pᵤ` be the probability that frequency `u` survives in the
  masked spectrum. If `pᵤ ≤ γ` on the original support and the masks cover every point
  with probability at least `γ`, every positive-weight mask simply retains a subset of
  the original coefficients unchanged. Then `E sp(hV) = γ sp(h)`. The cap is extra.
- **Greedy peeling.** With pointwise coverage `γ`, masks on `w` arbitrary parity bits
  and masked sparsity at most `M`, the normalized squared Walsh spectrum has
  `H ≤ log M + (h₂(γ) + (1−γ)w)/γ`. Keeping `M Σ_{j<t} 2^{wj}` frequencies
  leaves at most `(1−γ)^t` relative squared error. This is not an exact support bound.
- **Theorem 8 (spectral entropy).** For a sign label let `p = f̂²` (a probability distribution by
  Parseval) and `H(p) ≤ log k` its Shannon entropy in bits. Then, with `w₀ = ⌈log(8s/δ)⌉`,
  `H(p) ≤ log r + log L + w₀ + log(1/δ) + 6 + 5.76 (w₀ L²/δ)^{1/3}`, and for `θ ∈ (0, 1/2)`,
  `α = H(p)/L`: `(1−2θ) H(p) ≤ w₀ + log(16rL/δ) + 2 + 7.08 w₀/(δθ²α²)` (at `θ = 1/8`:
  `(3/4) H(p) ≤ w₀ + log(16rL/δ) + 2 + 453 w₀/(δα²)`). Proof: an energy form of the fiber bound
  (`rank ≥ Σ_b y_b Σ_c p_b(c)/q(c)`, which adds over fibers), a heavy-list lemma on each piece,
  and a slice space chosen by maximizing the entropy deficit.
- **Corollary 4.** If `H(p) ≥ αL` (`0 < α ≤ 1`): `log r ≥ (3/4)αL − log L − 3 − 455 w₀/(δα²)`;
  if moreover `log(8s/δ) ≤ δα³L/1820`, then `αL/4 ≤ log r + 3 + log(3/α) + 455/(δα²)`, so
  `k ≤ D (2+r)^{4/α}` for every polynomial number of pieces. For sign tables with `H(p) ≥ αn`
  and `log(8s/δ) ≤ δα⁴n/14560` (e.g. `log s = o(n)`), deterministic communication is
  `Θ(log(2+r))`. Theorem 8 bounds `H(p)`, not `log k`, so it does not supersede Theorems 4–6.
- **Theorem 9 (spectral entropy without pieces).** For any nonzero real label, with
  `p = f̂²/Σf̂²` (the usual Fourier entropy) and arbitrary `X, Y` with the floor:
  `H(p) ≤ log r + μ_δ − 1 + log(e(μ_δ+1)) ≤ log r + 3/δ + 2`, `μ_δ = 1/(1 − 2^{−δ})`
  (`< log r + 4.03` at `δ = 1`). Proof: a tail inequality (Lemma 24),
  `r + |T| ≥ δ Σ_{u∉T} f̂(u)² / max_{u∉T} f̂(u)²` for every frequency set `T`, from the Frobenius and
  operator norms of the table of `f` minus its `T`-part; it gives tails `≤ (r/(r+t))^δ`, and a shell
  count bounds the entropy. It needs no affine pieces and no `w₀`, `L` terms, and it implies
  Theorem 8 (whose bound is vacuous when `δ < 1/(4L)`); Theorem 8 is kept for its lemmas.
- **Corollary 5.** If `H(p) ≥ α log(2k)`, then `k ≤ 2^{(3/δ+2)/α} r^{1/α}` for arbitrary `X, Y` with
  the floor (no condition on `s`). For sign tables with `H(p) ≥ αn`, deterministic communication is
  `Θ(log(2+r))`. This improves Corollary 4.
- **Proposition 2 (padding).** Padding `G` by `b` bits (`D = {(z,0): f(z) = −1}`,
  `X' = X × F_2^b`, `Y' = Y × F_2^b`) keeps the pieces and the floor, gives `r' ≤ (r+1)2^b`,
  `sp(1_D) = 2^b sp(1_{f=−1})`, density `≤ 2^{−b}` and `H(p') ≤ h(4μ) + 4μ log k'`. So a power bound
  for labels with few `−1` values and bounded spectral entropy would give one (with doubled exponent)
  for all labels.
- **Proposition 1 (general entropy form).** For a sign label, all `λ, T > 0`, `β = |Y|/N`,
  `A = log(1/β)`: `H(p) ≤ 2A/λ + 4βL/(3Tδ) + 5Tλw₀L + w₀ + log(16rL/δ) + 2`.
- **Theorems 10 and 11 (dimension without pieces).** For arbitrary `X, Y` with the floor and
  `μ = f̂(0)`: `dim span S ≤ 4D√(r(1−|μ|))/δ` for `f = (−1)^P`, `deg P ≤ D`; and
  `dim span S ≤ 3·96^{1/3} (r/δ²)(1−μ²)^{1/3}` for every sign.
- **Theorem 12 (Walsh dimension for signs).** With `A = r/δ²` and `m = dim span S`:
  `m = O(min(√(A/δ) log²(2A), δA log(2A))) = O(A^{2/3} log^{5/3}(2A))`; for fixed `δ` the support
  has size `2^{O_δ(√r log²(2r))}`. Lean proves this with explicit constants:
  `m ≤ 4096 √(A/δ) log²(2A)`, `m ≤ 27 δA log(2A)`, `m ≤ 768 A^{2/3} log^{5/3}(2A)`,
  `m ≤ 16384 δ^{−3/2}(1+log(1/δ))² √r log²(2r)` and `k ≤ 2^{(last bound)}`.
- **Theorem 13 (Rényi entropy after affine substitutions).** For `g = Σ_{i≤l} c_i f(A_i z + b_i)`
  nonzero (arbitrary real `f`, linear `A_i`), `H(p_g) ≤ H_q(p_g) ≤ log(lr) + O(l/√δ)` with
  `q = 1/(1+√β/32)`, `β = min(δ,1/2)`; Lean proves the constant `512`. Conditioning on a frequency
  packet of codimension `j` gives `log r + j + 512·2^j/√δ`.

Scope: these are comparisons of sparsity and rank for restricted XOR tables. They are not a
log-rank bound for general XOR functions or matrices; the communication statements need high
support (`log k ≥ αn`) or, in Corollaries 4 and 5, high spectral entropy (`H(p) ≥ αn`), which excludes, for example, the iterated Sort functions
(`log k = 2(2^d − 1)` on `4^d` bits). The floor `δ` must be fixed. For polynomially many pieces
the bound is quasi-polynomial (`k ≤ (2+r)^{O(log log(4+r))}`), not a power bound, except for
labels of spectral entropy `H(p) ≥ αL` (Corollary 5). Open: labels of small spectral entropy and
large support, e.g. `χ_u (1 − 2·1_D)` with `D` of small density and many nonzero coefficients; by
Proposition 2 this case is as hard as the general one.

## Lean formalization

`Codimension.lean` proves Theorem 2 from the original matrix (`Flats.codimension_rank`)
and the stronger direct bound (`Flats.codimension_direct`). `AffineSampler.lean` isolates
representations with a pairwise independent affine map. `AffinePrivate.lean` bounds
the number of isolated sample points by the dimension of the binary degree space.

`Flats.batch` in `Batch.lean` proves the price of a full batch of affine equations from the
actual test values. It constructs a retraction fixing the solutions or bounds the support
directly, including the large-span and inconsistent cases. `Flats.hashed_batch` constructs
the simultaneous restrictions from the bad lists, proves the rank and sparsity bounds,
and shows that the image is the entire joint fiber. `Flats.halve` selects the tests from
the current family and gives either a direct bound or a new family with at most half
the previous width. `Flats.bad_answers` constructs the lists from actual column counts
after `Flats.stabilize_budget`; `Flats.dimension_budget` controls the total paid rank.
`Flats.CutState.cut` charges columns at their first sparse fiber. `Flats.CutState.gap_floor`
proves the representation gap of Lemma 14 on every subsequent subslice.

**Theorem 4′ is proved end to end.** `Flats.ratio_rank` in `RatioHeadline.lean` takes only a
nonzero real label, the affine union of rows, the column set and the per-sum representation
floor, with `s ≥ 1` and `0 < δ ≤ 1`. It proves the stated bound with `F′_δ`. `ColumnData.start`
prices the actual masks by the table rank. `ColumnData.step` and `ColumnData.run` carry all
restrictions and costs through the iteration. `ColumnData.finish` uses the resulting cover.
`Flats.strong_rank` derives Theorem 4 with its original constant by comparison.
`Flats.linear_pieces` gives Corollary 2(a), including the polynomial bound. `ProtocolRank.lean`
defines the least binary protocol cost, constructs the row protocol and proves the rank bound.
`Flats.linear_communication` and `Flats.full_support_rank` prove Corollary 2(b,c).
`Flats.polynomial_communication` and `Flats.codimension_communication` prove the two cases of
Corollary 3, including the dimension bound and both communication inequalities.

`Headlines.lean` proves Theorems 1 and 6 with the stated constants and the
polynomial-piece consequence (`Flats.count_rank`, `Flats.single_log`,
`Flats.polynomial_pieces`). They start from the restricted table and use the
small-floor bound rather than the earlier operator argument. `Flats.list_bound`
proves both inequalities of Theorem 5 with `P = 10 + log(M/γ) + w`.
`Flats.list_bound_nowhere` (`ListNowhere.lean`) proves the nowhere-zero clause,
`P = 10 + log(M/γ)`, by the list argument of Section 8: auxiliary tests and Lemma 18
(`ListAux.lean`), Lemma 20 (`Flats.intersection`, `ListCore.lean`), finitely supported laws
(`ListLaw.lean`), Lemma 21 (`Flats.resample`, `ListResample.lean`), the iteration and the
terminal count. Slices are affine pullbacks; the test law is assumed nonnegative with total
mass at most one (in the paper it is a probability distribution).

`Peeling.greedy_peeling` in `Peeling.lean` gives the residual squared energy and
removed sparsity bounds at every step. `Peeling.mask_entropy` and `Peeling.width_entropy`
in `MaskEntropy.lean` prove the Shannon bounds by first appearance and Gibbs' inequality,
including `γ = 1`. `PeelTail.lean` proves the tail in decreasing-rearrangement form
(`Peeling.peel_tail_rearranged`, `Peeling.width_tail_rearranged`) and the closing remarks
(`coverage_one`, `width_zero`); the Rényi comparison is not formalized (the Shannon bound,
which is the stated result, is).
`Incidence.identity` and `Incidence.rigidity` in `Incidence.lean` prove the spectral
incidence identity and equality case without a width or independence hypothesis.

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Lemma 1 | Orthogonality, inversion, Parseval; sparsity of sums and products. | `sum_chi`, `walsh_inversion`, `parseval`, `sp_add_le`, `sp_sum_le`, `sp_mul_le` | `Walsh.lean`, `Interp.lean` |
| Lemma 2, Lemma 4 | Character submatrices have rank `≥ \|S\|\|T\|/2^d`; the fiber bound `\|T\| sp(g) ≤ 2^d rank`. | `char_submatrix_rank`, `fiber_rank` | `Walsh.lean` |
| Lemma 5 | Telescoping, the changed block, the signed identity, `∏(1−ρ_j) ≤ 2^{−Σρ_j}`. | `telescope`, `commutator_vanishes`, `signed_partition`, `prod_one_sub_le` | `Interp.lean` |
| Lemmas 8, 9, 10 | Owner gap; local charge; first-hit count (triangular independence in the degree-`≤ c` space); second moment. | `owner_gap`, `local_charge`, `first_hit_independent`, `finrank_lowDeg_le`, `first_hit_count`, `second_moment`, `hit_lower`, `small_owner_mass` | `Covers.lean` |
| Lemma 11 and strengthening | Normalize each projected frequency separately and bound their combined energy by rank; remove owners hitting the selected coordinates. | `shift_multiplier`, `fiber_energy`, `projection_charge`, `literal_charge` | `ShiftMultiplier.lean`, `ProjectionCharge.lean`, `LiteralCharge.lean` |
| Lemma 12, Theorem 3 | Deterministic compatible selection, light-load and heavy-coordinate bounds, packing and both conclusions for the original table in any common basis. | `light_load`, `heavy_count`, `projection_packing`, `transport_basis`, `coordinate_rank` | `LightLoad.lean`, `HeavyCount.lean`, `ProjectionPacking.lean`, `BasisTransport.lean`, `CoordinateRank.lean` |
| (3.1), Theorems 1–3 | Absorption and all final arithmetic. | `absorb`, `count_bound`, `binom_sum_le`, `codim_choice`, `codim_arith`, `coordinate_arith`, `coordinate_poly` | `Bounds.lean` |
| Section 2 | Sort spectrum `(−χ₁₂ − χ₂₃ − χ₃₄ + χ₁₄)/2`, sparsity 4, `k_d = 4^{2^d−1}`. | `sort_walsh`, `sort_sp`, `sortSparsity_eq`, `sort_log_le` | `SortControl.lean` |
| Lemmas 13–16 | Cut and gap arithmetic, bad offsets, rank and hash budgets. | `kl_bad_atoms`, `hash_budget`, `dyadic_weights`, `strong_absorb`, `strong_poly` | `Strong.lean` |
| Theorem 4, Corollaries 2–3 | Original-table statements and communication consequences. | `strong_rank`, `linear_pieces`, `linear_communication`, `full_support_rank`, `polynomial_communication`, `codimension_communication` | `LinearPieces.lean`, `LinearCommunication.lean`, `LogCommunication.lean` |
| Theorem 4′ | From the actual restricted XOR table, including all cuts, width reduction, iteration and the two exceptional ranges. | `ColumnData.run`, `Flats.ratio_rank` | `RatioRun.lean`, `RatioHeadline.lean` |
| Lemma 17 | Uncertainty: `2^d ≤ \|{g ≠ 0}\| sp(g)` for `g ≠ 0`; a function vanishing outside `F` with `\|F\| sp(g) < 2^d` is zero. | `uncertainty`, `vanish_of_sparse` | `ListBound.lean` |
| Lemma 19 | Completion: two success strips with injective restrictions extend to one table with columns in `E` and rows in `F`. | `completion` | `ListBound.lean` |
| Lemmas 20, 21 | Erasure, discrepancy and list-size constants; Markov's inequality, union, conditioning and eightfold amplification `2^(16−224a) ≤ 2^(−128a)`. | `intersection_arith`, `markov_finset`, `pair_failure`, `failure_amplify` | `ListBound.lean` |
| Theorem 5 | Initial miss `(1−γ)^t ≤ 2^(−32a)`; `a = 2P` admissible; `65P ≤ 2^P`; initial list `tM ≤ 2^(2P)`; recursion step (`d' ≤ d/8`, `ℓ' ≥ 1024d'`, `ℓ' > 2a'`); terminal count; final constant `1024·65 < 2^17` (needs `P/γ ≥ 1`). | `initial_miss`, `initial_a`, `sixtyfive_le`, `initial_list`, `list_step`, `list_ratio`, `terminal_accepts`, `final_bound` | `ListBound.lean` |
| Theorem 5′ | Occupied cosets of the actual core, survival at a firing point, the quotient entropy cap, exact overlap maximum, packet bound, additive cost and converse. | `packet_transversal`, `packet_survival`, `packet_gap`, `quotient_bits`, `residual_maximum`, `residual_overlap` | `PacketTransversal.lean`, `PacketSurvival.lean`, `PacketGap.lean`, `QuotientBits.lean`, `ResidualMaximum.lean`, `OverlapExit.lean`, `ResidualOverlap.lean` |
| Theorem 5″ | One-bit predicates, signed spectrum, masked energy, weighted bound, positive-weight witness, two-bit sharpness and failure of flattening at width two. | `affine_bit_mask`, `walsh_parityMask`, `walsh_flatLabel`, `flatLabel_energy`, `flatLabel_mask_energy`, `width_one_mean`, `width_one`, `width_one_sharp`, `width_two_obstruction` | `WidthOne.lean` |
| Shared auxiliary input | Primary block count and full product Walsh support bound. | `BlockParity.primary`, `BlockParity.gluing` | `BlockParity.lean` |
| Common allowed spectrum | Local complementary masks, full compatible line in Walsh coordinates, support, size, extremal entries and energy. | `CommonMask.balanced`, `CommonMask.rigidity`, `CommonMask.support`, `CommonMask.size`, `CommonMask.range_energy` | `CommonMask.lean` |
| Outside the allowed set | Balanced parity tests with a two-bit flip, Walsh matrix, coverage, compatible line, support, outside magnitude ratio and squared mass. | `SharpMask.coverage`, `SharpMask.matrix_entry`, `SharpMask.rigidity`, `SharpMask.support`, `SharpMask.size`, `SharpMask.outside` | `SharpMask.lean` |
| Punctured cubes, `1 ≤ j < w` | Uniform law on all linear `j`-spaces; exact coverage, product support, width and strict violation. | `uniform_outside`, `puncture_support`, `puncture_all` | `UniformIncidence.lean`, `Punctured.lean` |
| Corollary 1 | Both the preliminary bound and the stronger one-log-log communication estimate under either hypothesis. | `first_price`, `first_communication` | `FirstPrice.lean`, `FirstCommunication.lean` |
| Theorem 5‴, direct blocks | For `t > 16 log(3M) + w + 1` selected independent blocks in the projection model, `K ≤ 2M`. | `Gluing.triple_cancel`, `Gluing.minimizer_glues`, `Gluing.vanishing_lower`, `Gluing.affine_gluing` | `Gluing.lean` |
| Theorem 5‴, slice selection | Affine pullbacks, sparse extensions, retaining subslices, a spread law and its transfer to intrinsic coordinates. | `Flats.sp_affine`, `Flats.extend`, `Flats.subslice`, `Flats.select`, `Flats.spread_transfer` | `FlatGeometry.lean`, `FlatSelection.lean`, `FlatSlicing.lean` |
| Theorem 5‴, weighted interpolation | Projection entropy, singleton matches on affine triples, weighted counting, interpolation and vanishing from coverage. | `Flats.bits_super`, `Flats.bits_rank`, `Flats.Spread.increment`, `Flats.triple_match`, `Flats.frequent`, `Flats.spread_gluing` | `FlatLoss.lean`, `FlatMatching.lean`, `FlatCounting.lean`, `FlatGluing.lean` |
| Theorem 5‴ | Full log bound for arbitrary affine flats with intrinsic restriction sparsities, and for arbitrary covering parity tests. | `Flats.mere_cover`, `Flats.affine_cover`, `Flats.parity_cover` | `MereCover.lean` |
| Small representation floors | Paper bound with `w = max(1, ⌊log(s/δ)⌋)`, `M = sr/δ` and the actual restricted table rank; product bound with absolute constant 195. | `Flats.small_floor`, `Flats.small_floor_product` | `SmallFloor.lean` |
| Theorem 6 | `P ≤ 8w₀ + log r` for the affine-piece tests; from `s ≤ C L^B`, `2^18 (w₀/δ)(8w₀ + log r) ≤ Q q(q+y)`; `log₂ x ≤ 4x^(1/4)`; `L/log(2L) ≤ 5700 Q² y`. | `cover_P_bound`, `onelog_input`, `logb_le_four_rpow`, `onelog_poly` | `ListBound.lean` |
| Theorem 7 | Weighted power bound for actual tests of arbitrary width, strengthened to omit the multiplier `q`. Price eight in the gluing objective requires only `9/16` agreement. | `Flats.priced_cover`, `Flats.power_price`, `Flats.weighted_power` | `MereCover.lean`, `PowerPrice.lean`, `WeightedPower.lean` |
| Lemma 22 | Rank step of the energy bound: `Σ M_ij² ≤ c · rank M` when `xᵀMMᵀx ≤ c xᵀx`; orthonormal rows restricted to columns have rank at least their squared Frobenius norm. | `rank_ge_frobenius`, `orthonormal_restrict_rank` | `Entropy.lean` |
| Lemma 23 | From the energy bound to `Σ q_h/q ≤ 2r/β'`; Markov `q_h({q < θ}) ≤ θR`; `\|{q ≥ θ}\| ≤ 1/θ`; heavy-list mass; light fraction `≤ 5·KL` (Lemma 13). | `heavy_energy`, `heavy_markov`, `heavy_card`, `heavy_mass`, `light_le_five_kl` | `Entropy.lean` |
| Proposition 1 | Bad-fiber Markov step; owner count (bad sums `≤ 4β/(3Tδ)`); slice bound; assembly of the general form. | `bad_fiber_mass`, `bad_sums`, `slice_arith`, `entropy_assembly` | `Entropy.lean` |
| Theorem 8 and Corollaries 4–5 | Both entropy forms, support powers, dimension and communication for the actual table. Uses the piece-free bound of Theorem 9 instead of the separate slice argument. | `spectral_cap`, `spectral_piece_bounds`, `spectral_rank_powers`, `spectral_communication` | `SpectralCap.lean`, `EntropyCompare.lean`, `EntropyHeadlines.lean` |
| Lemma 24 | Tail inequality in full: Walsh transform of a correlation, operator norm of the XOR matrix, Frobenius count, rank subadditivity, `δ Σ_{u∉T} f̂² ≤ m (rank + \|T\|)`. | `walsh_conv`, `conv_energy_le`, `sum_table_eq`, `rank_add_le'`, `tail_rank` | `SpectralTail.lean` |
| Theorem 9, Corollary 5 | Tail decay `T(t) ≤ (r/(r+t))^δ` from `δT(t) ≤ (r+t)p_t`; Gibbs; shells; entropy from tails; `μ_δ − 1 + log(e(μ_δ+1)) ≤ 3/δ + 2`; corollary arithmetic. | `tail_decay`, `gibbs`, `shell_count`, `shell_fiber_card`, `entropy_of_tails`, `ent_const`, `entropy_of_tail_ineq`, `ent_power`, `ent_comm` | `SpectralTail.lean` |
| Theorem 9, Corollary 5(a) | Both entropy bounds and the support power bound for the normalized Walsh law of the original nonzero label, with the actual table rank and floor. | `spectral_entropy_rank`, `spectral_support_power` | `Spectrum.lean` |
| Proposition 1 | The general entropy form (entgen) in full: Lemma 22 (`energy_rank`), Lemma 23 (`heavy_list`), slices, chain rule and mixture inequality (`entropy_slices`), divergence identity (`diverge_sum`), Steps 1–4. | `Flats.entropy_general` | `EntGen*.lean`, `EntropyGeneral.lean` |
| Proposition 2 | Padded pieces and floor, rank `≤ (r+1)2^b`, spectrum, density, entropy, and the consequence (fixed `s` and `s ≤ C L^B`). | `Padding.pad_pieces`, `pad_floor`, `pad_rank`, `sp_padInd`, `pad_density`, `pad_entropy`, `padding_consequence`, `padding_polynomial_pieces` | `Padding.lean`, `PaddingEntropy.lean`, `PaddingClass.lean` |
| Theorem 10 | With the constant 4. | `Dim.theorem_ten` | `DimTen.lean` (framework `DimPolynomial`, `DimLayer`, `DimCoset`, `DimGreedy`) |
| Theorem 11 | With the constant `3·96^{1/3}`. | `Dim.theorem_eleven` | `DimEleven.lean` |
| Theorem 12 | Local first-level estimate, sum over cosets, bands; encoding rows; explicit constants `4096`, `27`, `768`, `16384`. | `Dim.local_first`, `Dim.light_sum`, `RowCode.encoding_rows`, `Dim.theorem_twelve` | `DimLocal.lean`, `DimTwelve.lean`, `RowCode.lean`, `Damping.lean` |
| Theorem 13 and the packet | Constant `512`; packets of codimension `j`. | `Renyi.renyi_affine_pullbacks`, `Renyi.renyi_packet` | `RenyiPullback.lean`, `RenyiNorms.lean`, `RenyiEntropy.lean`, `RenyiPacket.lean` |

`Axioms.lean` prints the axioms of the main theorems: all use only `propext`, `Classical.choice`
and `Quot.sound` (two use only `propext` and `Quot.sound`). `Headline.lean` prints the
statement and the axioms of every numbered result; there is no `sorry`, no added axiom
and no `native_decide`.

For Theorem 5′ the Lean proof peels off the last slope first, subtracting that slope times
the rank. It needs only a maximum at the current endpoint. `Flats.residual_overlap`
uses the interval of subspaces above the core, with quotient dimension given by the
difference in dimensions. It includes zero-dimensional quotients and tests of zero mass.
The general example showing why the overlap condition is not automatic remains on paper.

For Theorem 5″ the unnormalized transform of `flatLabel h` is `2^d` times the signs of
`walsh h`. The mean bound allows arbitrary nonnegative weights, the witness a probability law.
Sharpness is formalized on two bits; the general inner-product calculation is on paper.
`Check.py` tests all 625 two-bit spectra over `{−2,−1,0,1,2}` against all eight masks,
a nonuniform cover, the two-bit obstruction, and equality on two, four and six bits.
For punctured cubes the proof handles all subspace dimensions. The script also checks
all intermediate subspace dimensions on two through five bits, including the product supports.

For Theorem 5‴ the Lean proof indexes one covering flat through each point. It selects
a retaining slice by minimizing a squared penalty on the dimension constraints, with
ties broken by codimension. A first variation yields a submodular function whose
minimizers are closed under intersection, giving the spread law on the slice. The
weighted interpolation argument lifts one term at a time, accounting for the signs
of the affine restrictions. No independent-block or probability hypothesis is used
in the cover theorem or its XOR application.

Not formalized (none of these is needed for a numbered theorem): the alternative owner-pruning
proof of Theorem 2; the triangular-minor proof of Lemma 11 (the energy argument is proved
instead); the operator construction of Lemma 5 and the frequency counts of its outputs;
Lemma 6 and the alternative stage proof of Theorem 7; the alternative owner-based derivation of
Theorems 1–2; the probabilistic part of Lemma 10; the alternative weighted-power argument
leading to `strong_absorb`; the general Sort composition sparsity; the Rényi comparison in the
greedy-peeling proposition; the inner-product example showing that residual overlap need not be
small; the equality case of Lemma 22; the alternative piece-count argument for Corollary 4(b).
These proofs are given in full in the paper.

## Building

```
lake build
```

with the Lean toolchain of `lean-toolchain` and the Mathlib revision pinned in `lakefile.toml`.
The paper compiles with Typst: `typst compile Paper.typ`.
