# Learning an intersection with O(log² d) bits, where d is the number of possible answers

Paper: `Paper.typ` / `Paper.pdf`. Lean 4 / Mathlib formalization: the `.lean` files in this
directory, all in the namespace `IntersectionProtocol`. Finite checks: `Check.py` (standard
library only, a few seconds; not part of any proof).

## Results

Setting: Alice holds `x ∈ X`, Bob holds `y ∈ Y`, where `X, Y` are finite families of finite
subsets of a ground set of any size; every pair of `X × Y` is a possible input, and both players
must learn `x ∩ y`. `P = {x ∩ y : x ∈ X, y ∈ Y}`, `d = |P|`, `b = ⌈log₂ d⌉`, and `D(X, Y)` is the
deterministic communication complexity (least depth of a protocol tree). Logarithms are base two.

- **Theorem 1.** `b ≤ D(X, Y) ≤ 30 b² + 6`. The protocol runs in phases of at most `5b` bits, each
  multiplying the number of possible answers by at most `7/8`: if some possible answer `U` contains
  at least half of the possible answers, both players announce their traces on `U`; otherwise
  silent stages, in which a player speaks as soon as his input contains a possible answer `S`
  that limits the answer to at most `7d/8` possibilities, must end within `2b` stages by a
  counting argument on chains of possible answers (crossed witnesses).
- **Corollary 2.** A function whose matrix is partitioned into `χ` monochromatic rectangles has
  `D ≤ 30 ⌈log χ⌉² + 6`. This recovers, with a worse constant, the classical bound
  `D(F) = O(log² χ(F))` of Aho, Ullman and Yannakakis (whose bound is already explicit:
  `(⌈log χ⌉ + 1)²` for Boolean `F`).
- **Proposition 3.** The exponent `2` cannot be lowered: by the separation of Ambainis, Kokainis
  and Kothari (CCC 2016), there are families with arbitrarily large `d` and
  `D ≥ (log d)^(2 − ε)`.
- **Proposition 4 (known results).** A polylogarithmic bound `D(X, Y) = O(log³ d)` already
  follows from known results: by Möbius inversion over the poset `P`, for every up-set `Q` of `P`
  the matrix `[x ∩ y ∈ Q]` and its complement have rank at most `d`, and its ones are covered by
  `d` rectangles; the rank–cover bound of Lovász and Saks gives `O(log² d)` bits per such
  predicate, and binary search over a linear extension of `P` uses `⌈log d⌉` predicates. The new
  part of Theorem 1 is the optimal exponent `2`, with an explicit constant.
- **Theorem 5 (a promise version with coloured patterns, Section 5).** Both players may hold any
  subset of `[n]`; a public list `P` of `d` distinct sets carries colours `c : P → {0, 1}`; it is
  promised that `x ∩ y ∈ P`, and both must output `c(x ∩ y)`. Let `B` be the packing number: the
  largest `b` such that for some core `T` there is a sequence of `2b` members of `P` containing
  `T`, `b` of each colour, whose petals `A \ T` are pairwise disjoint (so `T` itself, if in `P`,
  may be repeated). For non-constant `c`:
  (a) `D ≤ (8(B+1) ln(d/2) + 1)(2⌈log d⌉ + 3)`, by phases in which the product of the two colour
  counts drops by the factor `1 − 1/(4(B+1))`;
  (b) `D ≥ B log(3/2)`;
  (c) `B ≤ 450 ln 2 · (R + 1)` for the public-coin randomized complexity `R` (error `1/3`);
  (d) `B ≤ 216 m² + 72`, `m = 2⌈log(2+r)⌉ + 5`, if a `[0,1]`-valued matrix of rank `r` on all
  pairs of subsets is within `1/3` of the colour on the promise.
  Hence `D = O(min{R + 1, log²(2+r)} log² d)` (**Corollary 6**), with no dependence on `n`.
  For empty versus the `n` singletons, `B = n`; with each pattern used at most once it would be
  `1`, and the theorem would be false. For total AND-functions (`d = 2ⁿ`) the bound is much
  weaker than that of Knop, Lovett, McGuire and Yuan; the point is the promise setting.
  The lower bounds use the full cubes, not just sets of one size.
- **Theorem 7 (exact recovery on layers, Section 7).** Both inputs have size `k` in `[n]`,
  `g = n − 2k ≥ 0`, and their intersection is promised to be one of `d ≥ 1` public labels,
  possibly including the empty set. If each coordinate occurs in at most `h ≥ 1` labels and
  every nonempty label has size at least `g`, both players recover the intersection in
  `O(h² log²(2d))` deterministic bits, even on further restrictions of the inputs. At `n = 2k`
  no size condition remains. For minimum nonempty size `s` the general bound is
  `O(h² (1 + g/s)² log²(2d))`. This suffices for any colour; it is not a characterization
  of the cost of computing one colour on layers.
  - **Lemma 13.** For `a,b ∈ [0,1]^p` with `‖a−b‖₁ ≤ K`, `K ≥ 1`, a one-way message of
    `O(K² log(2p))` bits lets Bob estimate every coordinate of `a−b` to error below `1/8`.
    A common set of possible differences between rounded sign measurements gives a
    finite graph colouring for decoding with Bob's side information.
  - **Lemma 14.** Test a prefix of labels in decreasing size using probability weights on
    them. A very negative signed sum already certifies membership; otherwise Lemma 13
    produces a short list to check by containment of the **whole** labels. If the sum of
    the two load bounds is at most `H` on the queried prefixes, binary search costs
    `O(H² log²(2d))` bits.
  - For Theorem 7, test only half of the light labels and keep **all** nonlight labels on
    either answer. Each step removes at least a quarter of all labels. The same proof
    allows representative subsets of relative size `ρ` at cost `O((h/ρ)² log²(2d))`
    when `s ≥ g`, counting frequency in the **original** labels on their union.
- **Theorems 8–10 (deciding a colour at any gap).** Let `q` be one plus the packing
  number from Theorem 5 with the additional restriction that the total petal size outside
  a core `A` is at most `min(k−|A|, g+|A|)`. Given a public `T ⊆ Z = x ∩ y` with
  `2q|Z \ T| ≤ g+|T|`, deciding the colour costs `O(q log²(2d))` bits. Approximate
  dictionary covers give one way to find such a core. If every point occurs in at most
  `h` labels larger than `g/(2q)`, the overall colour cost is `O(h² q² log²(2d))`.
- **Theorem 11 (incidence types).** Group coordinates with identical memberships in all
  labels. If each label contains at most `w` types, the colour cost is
  `O((w²+q)b² + wqb)` with `b = log₂(2d)`. On the full layers,
  `q = O(min{1+R, log²(2+r)})` for public coins or a rank-`r` approximant bounded
  in `[0,1]` everywhere and accurate to `1/3` on the promise. This includes `n=2k`.
- **Theorem 12 (fractional covers).** Take `p` nonempty public blocks of frequency at
  most `h`, with `ℓ = log₂(2p)`. Suppose each label has a fractional cover of weight
  at most `w` by blocks contained in it. The colour cost is
  `O(h²w³ℓ³ + hw²qℓ + hw² log(2q)ℓ² + qb²)`. No label frequency bound is needed.
- **Theorem 13.** A weighted search and one conditioned pass improve the fractional
  cover cost to `O(h²w³ℓ² + hqwℓ + qb²)`. For bounded `h,w` this is `O(qb²)`.
- **Theorems 14–15.** Measures separating far opposite-colour pairs suffice. If the
  positive augmented sizes lie within a factor `ρ` and `p` counts nonempty incidence
  patterns, the full-layer cost is `O(ρ H b² + log₂(2+p)b)`, where
  `H = min(1+R, log₂²(2+r))`. The private restriction argument keeps the original
  packing number; the comparison to randomized cost and rank is on full layers.
- **Remarks.** The full product `X × Y` is essential: under the promise `|x ∩ y| ≤ 1` there are
  `n + 1` possible answers but the task contains unique disjointness (`Ω(n)` bits). The argument
  extends to `p` parties on a blackboard with cost `3p(2p+1)b² + 3p` (stated without proof).

Scope: the bound is for the class of all families; for particular classes (for instance sets of
size at most `k` in `[n]`) it can be much worse than direct protocols. The players' computations
take time polynomial in `|X|`, `|Y|`, not in `b`. A polylogarithmic bound in `d` follows from known
results (Proposition 4); we are not aware of the bound `O(log² d)` of Theorem 1, with the optimal
exponent `2`, in the literature.

- **All sizes.** Write `b = log(2d)` and `e = log(2+p)` for `p` nonempty
  incidence patterns. Aligned unary comparison makes the incidence cost additive
  on a ratio-`ρ` window: `O(ρ H b² + e)`. Without any size restriction,
  a protocol distinguishes zero from a common factor-four bracket for
  `n−2k + |X ∩ Y|` in `O(b³ + e)` bits. Thus both players learn the colour in
  `O((H+b)b² + e)` bits. One shared row controls every state for the fixed
  private tables. The comparison defining `H` uses the original full layers.
  A strict prefix cut costing `F(d)` would give `O(H b² + e + b F(d))` bits.

## Lean formalization

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Lemma 1(a) | `Solvable c X Y` iff some protocol tree of depth `≤ c` outputs `x ∩ y` on `X × Y`. | `solvable_iff_protocol` | `Basic.lean` |
| Lemma 1(b), (c) | Monotonicity, symmetry; `d ≤ 2^c`. | `Solvable.mono`, `Solvable.mono_cost`, `Solvable.swap`, `Solvable.card_le_pow` | `Basic.lean` |
| Lemma 2 | Multi-way messages: `2^t` messages cost `t` bits. | `Solvable.multiway`, `Solvable.multiway_bob` | `Basic.lean` |
| Lemma 3(b) | The trivial protocol with `2d` bits. | `solvable_two_mul` | `Basic.lean` |
| Lemma 4 | Many subsets: traces on `U`, at most `7d/8` answers remain (`d ≥ 3`). | `many_subsets` | `Phase.lean` |
| Lemma 5 | Silent stages: `m` stages emptying the box cost `c + B + 2m`. | `stages` | `Phase.lean` |
| Lemma 6 | Crossed witnesses: `4|I| ≥ 3d + 1`, and `S ∪ T` lies below an answer. | `inter_large`, `crossed` | `Phase.lean` |
| Lemma 7 | The count `(3d+1)^j ≤ 4^j V_j(S)`, `2^j V_j(S) ≤ d(d−1)^j`; the box after `2B` stages is empty. | `V_step`, `V_lower`, `V_upper`, `count_contra`, `iterate_empty` | `Phase.lean` |
| Lemma 8 | A phase costs at most `5B` bits. | `phase` | `Phase.lean` |
| Theorem 1 | `Solvable (30 * (Nat.clog 2 d) ^ 2 + 6) X Y`; the tree version; the lower bound. | `phase_count`, `main`, `main_protocol`, `lower` | `Main.lean` |
| Theorem 1 | Both inequalities for one minimum-depth tree. | `main_complexity` | `Complexity.lean` |
| Corollary 2 | Encode any monochromatic rectangle partition locally, run the intersection tree, and relabel its leaves. | `partition_protocol` | `Tree.lean` |
| Promise trees | Total binary trees with arbitrary leaf labels, local tests, bounded messages, continuation and list composition. | `Tree`, `Can.ask`, `Can.send`, `Can.follow`, `Can.report` | `Tree.lean`, `Compose.lean` |
| Lemma 9 | `(1−x)(1−y) ≤ 1 − (x+y)/2`; the potential drops by `1 − a` when weight `a` is lost. | `loss_mul`, `frac_loss`, `potential_step` | `Promise.lean` |
| Lemma 10 | Greedy packing; without a witness of size `B + 1`, discarding heavy labels loses `≥ 1/(4(B+1))`. | `forbidden_sum`, `greedy`, `IsWitness`, `light_witness`, `light_loss` | `Promise.lean` |
| Theorem 5(a), arithmetic | Initial potential `≤ d²/4`; `k ≤ 8(B+1) ln(d/2)` phases; total bits. | `potential_init`, `phases_le`, `phases_le_packing`, `promise_bits` | `Promise.lean` |
| Theorem 5(a) | All phase branches, actual maximum packing, stopping and exact real depth bound on every list of size at least two. | `Pool.phase_tree`, `promise_protocol` | `PromiseTree.lean`, `Deterministic.lean` |
| Lemma 11 | Balanced indexing, attained packing number and embedding (including empty petals). | `IsWitness.array`, `packing_attained`, `packing_no`, `IsWitness.embed` | `Packing.lean` |
| Lemma 12 | A rectangle without singleton intersections holds at most `2 ^ G.card` disjoint pairs. | `rect_disjoint_le` | `Promise.lean` |
| Theorem 5(b) | Count all disjoint pairs, bound each leaf by slicing on the matching colour, sum through the tree, and take logarithms. | `Rectangle.pairs_card`, `Rectangle.leaf`, `Rectangle.tree_bound`, `Rectangle.shared_index`, `promise_lower` | `Rectangle.lean`, `Deterministic.lean` |
| Corollary 6, deterministic | Both bounds for an optimal tree, including `D ≤ 85 B ⌈log d⌉²` when both colours occur. | `packing_pos`, `packing_bits`, `promise_complexity` | `Complexity.lean` |
| Lemma 13 | One-way sketch and decoder with strict error below `1/8`; low-overlap buckets instead of sign matrices. | `Buckets.code`, `Buckets.alphabet`, `Buckets.sketch` | `Buckets.lean`, `Sketch.lean` |
| Lemma 13 | Uniqueness for side-information decoding given a proper colouring. | `Layer.decode_unique` | `Layer.lean` |
| Lemma 14 | Score identity, missing-set size, floor bounds, shortcut, difference budget, list cap and exact test given accurate estimates. | `Layer.score_eq`, `Layer.missing_card`, `Layer.lower_bounds`, `Layer.prefix_test` | `Layer.lean` |
| Theorem 7 | Load double count, uniform prefix bound, at least three quarters light, truth preservation and progress for either answer. | `Layer.load_sum`, `Layer.uniform_bound`, `Layer.light_many`, `Layer.shield_step` | `Layer.lean` |
| Theorem 7 | Exact tree from the layer and frequency assumptions, including the general gap and representative bounds. | `Layer.cut`, `Layer.prefix_tree`, `Layer.Loads.recover`, `Layer.recovery_protocol`, `Layer.recovery_gap`, `Layer.recoveryBits_le` | `Light.lean`, `PrefixTree.lean`, `Recovery.lean`, `Large.lean` |
| Theorem 8 | Layer packing with both size constraints; two flags, greedy requests, and repeated shrinking from a public core. | `Core.order`, `Core.no_full`, `Core.requests`, `Core.protocol` | `Core.lean`, `CoreTree.lean` |
| Theorem 9 | Indexed approximate covers, scale search and final verified union as a public-core tree, followed by a colour tree. | `Blocks.test`, `Blocks.search`, `Blocks.Approximate.core`, `Blocks.indexed_protocol` | `Blocks.lean`, `Scale.lean`, `Bracket.lean`, `Dictionary.lean`, `Indexed.lean` |
| Theorem 10 | Run the capped recovery tree on large labels, verify the returned name, and fall back to the empty core. | `Layer.large_protocol` | `Large.lean` |
| Lemma 15 | Rounded signed bisection, Hamming decoding, reporting, message alphabet bounds. | `Threshold.bisect_bound`, `Threshold.hamming_code`, `Threshold.signed_selection`, `Threshold.alphabet_bits` | `Threshold.lean` |
| Theorem 11 | Threshold signs and recovery of a sufficient core from the positive scale bracket. | `Threshold.type_test`, `Threshold.grid_bounds`, `Threshold.incidence_core` | `Threshold.lean` |
| Theorem 11, deterministic | Binary signed selection and decoding, canonical incidence dictionary, coarse search, fine selection and core completion. | `Threshold.selected_tree`, `Types.dictionary`, `Types.protocol` | `SelectionTree.lean`, `Types.lean`, `Incidence.lean` |
| Full-layer embedding | The maximum layer packing gives two private maps into the full layers with prescribed singleton intersections, and `3^B ≤ 2^D 2^B`. | `Core.attained`, `Core.embedding`, `Core.layer_lower` | `LayerPacking.lean` |
| Theorem 12 | Sparse rounding, support reduction and a uniform list with hit cap `4h` per small block and mean negative count at most `hu/L + 2`, where `u` counts missing points. | `Schedule.sparse_schedule`, `Schedule.tuple_charge`, `Schedule.fine_schedule` | `Schedule.lean` |
| Theorem 12 | Verification of whole blocks from the tuple purity and count bounds. | `Threshold.verified_recovery` | `Threshold.lean` |
| Theorem 13 | Residual cover charge, shortcut bracket, restart bounds, one fine pass and conditional load. | `Window.Cover.verified_step`, `Window.bracket_exit`, `Window.restart_bound`, `Window.Cover.fine_pass`, `Window.conditional_load` | `Window.lean` |
| Theorems 14–15 | Role tests, simultaneous separation, private packing budgets, physical loads and window separation. The sampling of successful lists and bit costs remain on paper. | `Window.role_test`, `Window.select_separators`, `Window.private_budgets`, `Window.window_loads`, `Window.window_separation` | `Window.lean` |
| All sizes | Unary descent and recovery, disjoint petal charging, nonmonotone bisection, bracket and type retention, cost reductions. Formula depth and simultaneous sampling remain on paper. | `AllSizes.aligned_report`, `AllSizes.matching_charge`, `AllSizes.restore_suffix`, `AllSizes.halve`, `AllSizes.terminal_bracket`, `AllSizes.types_restrict`, `AllSizes.target_cost` | `AllSizes.lean` |

`JointRow.lean` checks the fixed-table choice, signed cap, reset, strict-cut
implications and combined cost. It takes the sampling estimates and the
availability of a strict-cut protocol as hypotheses.

The constant proved in Lean is exactly the paper's: `30 b² + 6` with `b = Nat.clog 2 d`.
`Axioms.lean` prints the axioms of the main theorems: all use only `propext`, `Classical.choice`
and `Quot.sound`; there is no `sorry`, no added axiom and no `native_decide`.

The deterministic promise bounds use `packing P col`, the maximum over the list
witnesses of Section 5, not a supplied packing estimate. `promise_protocol` works on
all finite input sets with the promised intersection; `promise_lower` uses the full
cube (take the ground type `Fin n`). Both concern the depth of actual trees, including
the depth on unpromised pairs.

For Lemma 13 the Lean proof uses a different finite sketch. For integer `K ≥ 1`,
`p ≤ 2^L`, let `w = 512K`, `m = w(L+1)`. A greedy choice of words over `w` symbols
gives each coordinate one bucket per row, with at most `4(L+1)` agreements per pair:
the sum of `2^(agreements)` over all words against one fixed word is `(w+1)^m`.
Alice sends `floor(16 · bucket sum) mod 64` for each bucket in each row, in `6wm`
bits. Bob selects any compatible vector. Its difference from Alice's has absolute
sum at most `2K`, so for each coordinate some row has interference at most `1/32`.
In that row equality of residues forces equality of the two floors (the coordinate
difference is at most one). The decoding error is below `1/8`. No random choices are
needed during communication.

For Theorem 7, `Layer.Loads.recover` permits representatives `r(S) ⊆ S` with
`h(g+|S|) ≤ 2H|r(S)|` on nonempty labels, `H ≥ h ≥ 1`, and original-label frequency
at most `h` on their union. Its depth is at most `600000000 H² (1+⌈log d⌉)²`.
For whole labels the two specializations use `H=h` when `g` is at most each
nonempty size, or `H=h(1+⌊g/s⌋)` for minimum size `s`. The trees require no lower
bound on the number of attainable labels. For Theorem 8 the bound is
`2(L+1)((2q+1)(L+1)+2)` bits with `L=⌈log d⌉`. Theorem 10 adds two verification
bits and the recovery bound at `H=h(q+1)`, using `q` of the original list.

For Theorem 9, `Blocks.Approximate` allows coincident indexed blocks.
`Blocks.Approximate.deduplicate` proves that removing duplicates preserves the
cover and does not increase frequency or positive load. `Blocks.cost p n L`
is the explicit bit cost of one cutoff with `p=Blocks.maxLoad` (the ceiling of
the maximum original load), negative budget `n`, and `L=⌈log(number of distinct
blocks)⌉`. The protocol uses `1+⌈log d⌉`
coarse tests with budget `4wh` and one fine test with budget `16qwh`. For Theorem
11, `Types.parts` computes the incidence classes in a label directly from the list.
`Types.typeCost` uses only `w`, `q`, and `⌈log d⌉`: the signed fine selection costs
`O(log²(2d) + wq log(2d))`. Neither the scale nor any private measurement is assumed.

Still partial overall. Not formalized: Proposition 3 (the cited separation),
Proposition 4 (the cited rank–cover result), the promise example, the many-party
remark, Theorem 5(c) (information theory), Theorem 5(d) (bounded-rank approximation)
and the resulting randomized and rank comparisons of Corollary 6. The sharper `3d/4`
in Lemma 4 is not needed by the checked `7d/8` proof. The particular sign-matrix
construction of Lemma 13 is not used.

`Check.py` tests layer prefixes and recovery with exact fractions, including ties, the empty
label, a false representative hit, the negative shortcut, positive gaps and a frequency-two
family with a shielded truth under both possible replies. Its small orthogonal transforms
and modular messages exercise decoding, not the asymptotic bit bound.

After the deterministic part of Theorem 11 the results are separate reductions. `Schedule.fine_schedule`
takes the row partitions, incidence and size conditions, frequency bounds and crossing
inequality as hypotheses. `Threshold.verified_recovery` takes the corresponding
positive and mean negative bounds. These modules do not construct the complete protocol
trees or prove the asymptotic communication costs of Theorems 12–20, their scale searches,
the bin schedule, or the randomized and rank comparisons. `Check.py` exercises signed
selection and the core protocol on 2,537 combinations of promised inputs and admissible cores.

## Building

```
lake build
```

with the Lean toolchain of `lean-toolchain` and the Mathlib revision pinned in `lakefile.toml`.
The paper compiles with Typst: `typst compile Paper.typ`.
