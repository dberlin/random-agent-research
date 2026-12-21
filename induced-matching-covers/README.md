# Graphs whose edges split into induced matchings of average size n/4 have at most 2 log₂ n + 2 matchings

Paper: `Paper.typ` / `Paper.pdf`. Lean 4 / Mathlib formalization: the `.lean` files in this
directory, all in the namespace `InducedMatchingCovers`. Finite checks: `Check.py`.

## Results

A matching `M` in a graph `G` is induced if every edge of `G` joining two vertices covered by `M`
belongs to `M`. Let the edges of a graph with `v` vertices and `m > 0` edges be partitioned into
`t` induced matchings (empty matchings allowed), and suppose `m ≥ t·v/4`, which holds in
particular if every matching has at least `v/4` edges.

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Theorem 1(a) | If `G` is bipartite, `t ≤ 2 log₂ v`. | `headline_exact` (proved as `bipartite_exact`) | `Headline.lean`, `Exact.lean` |
| Theorem 1(b) | In general, `t ≤ 2 log₂ (2v) = 2 log₂ v + 2`. | `headline_general_exact` | `Headline.lean` |
| Lemma 6 | Codes: an edge of `M_c` reads `(1,0)` exactly at `c`; `2 - x_e` coordinates split it, so `x_e ≤ 1`, where `x_e = d_u + d_w - t`. | `ten_iff`, `card_ten`, `nsplit_eq`, `xe_le_one`, `sum_dL_edges`, `sum_dR_edges` | `Basic.lean` |
| Lemma 7 | The swap: flipping, in each coordinate `c`, the code bits at the endpoints of the edges of `M_c` inside `U` keeps every column count and makes the codes across an edge `e` inside `U` differ in exactly `D_e - x_e` coordinates (`D_e` = sum of the degrees of the endpoints inside `U`). | `card_W_true`, `card_W_ne` | `Swap.lean` |
| Lemma 8 | Weighted Cauchy–Schwarz: `∑_e (g u - g w)² / D_e ≤ ∑_{y ∈ U} (g y - μ)²`. | `laplace` | `Swap.lean` |
| Lemma 9 | `4 q (1 - q) ≤ H₂(q)`; `4 N₀ N₁ / N + N₀ log₂ K₀ + N₁ log₂ K₁ ≤ N log₂ (K₀ + K₁)`. | `four_log_two_mul_le_binEntropy`, `four_log_two_mul_le_Hn`, `split_log` | `Numeric.lean`, `Exact.lean` |
| Lemma 10 | If every edge inside `U` has `D_e ≥ 3`, some coordinate `c` has `N ∑_{e split by c} (6 + 2 x_e) ≤ 12 A_c B_c`. | `exists_good_col` (with `cost_le`) | `Swap.lean` |
| Proposition 11 | `∑_{e inside U} (6 + 2 x_e) - ∑_{y ∈ U} (2 d_y - t)⁺ ≤ 3 |U| log₂ K(U)`, `K(U)` the number of distinct codes on `U`. | `R_le` (with `R_decomp`, `rhs_superadd`, `pair_bound`) | `Exact.lean` |
| End of the proof | At all vertices the left side is at least `3 t v / 2` if `t v ≤ 4 m`. | `R_univ_ge`, `bipartite_exact` | `Exact.lean` |
| Theorem 1(b), proof | The bipartite double cover. | `isInducedPartition_lift`, `card_lift` | `DoubleCover.lean` |
| Lemma 12 (`ℓ = 1`) | Split lemma for weighted edges under condition (⋆); covariance bound. | `exists_good_coord`, `node_ineq`, `cov_le` | `Split.lean`, `Numeric.lean` |
| Lemma 13 | Induction on vertex sets with the potential `f_C(N) = N log₂ N/4 + C N`. | `pot_induction` (with `pot_add`, `sum_pot_le`) | `Induction.lean`, `Numeric.lean` |

Both bounds are attained: by the hypercube `Q_k` (bipartite, `t = 2k`, `v = 2^k`) and, for even
`k`, by `Q_k` with two antipodal matchings added (`t = 2k + 2`), for instance `K_4` (`k = 2`) and
the Clebsch graph (`k = 4`, `v = 16`, `t = 10`).

Every theorem in the table depends only on `propext`, `Classical.choice` and `Quot.sound`
(`Headline.lean` ends with `#print axioms` for the headline theorems). There is no `sorry`, no
added axiom and no `native_decide`.

The development also keeps the earlier, weaker theorems `headline` (`t ≤ 2 log₂ v + 84`) and
`headline_general` (`t ≤ 2 log₂ (2v) + 84`), with the same hypotheses, proved by a different
argument (bands of codes, Claims A and B: `Bound.lean`, `level0` and `levelB` in
`Induction.lean`). The exact theorems supersede them; the paper no longer describes that proof.

Proved in the paper and not formalized:

- Theorem 3: for `ℓ`-fold covers by `r` induced matchings, `T = r/ℓ`, `m ≥ v T/4` implies
  `T ≤ 2 log₂ w` if `T` is an integer (the proof of Theorem 1 with a factor `ℓ`), and
  `T ≤ 2 log₂ w + 1640` for every `T` (Lemmas 12 and 13 with edge weights and bands), where
  `w = v` for bipartite graphs and `w = 2v` otherwise. The case `ℓ = 1` of the first statement is
  Theorem 1. The proof of Theorem 1 needs `T` to be an integer; whether the exact bound holds for
  other `T` is open.
- Theorem 4 and Section 6: for every `1 < c < 2`, graphs partitioned into `t` induced matchings
  of one common size `r` with `t / log₂ v → c` and `(4r/v - 1) log₂ v → a > 0`, so
  `r = v/4 + Θ(v / log v)`. The limit is approached slowly: the instances that can be built
  have `t / log₂ v` between about `0.99` and `1.07`. The copy bijections in the construction are
  arbitrary.
- Proposition 5: `t (1 + ε)(1 + ε t) ≤ 2 log₂ w + √(8 ln w)` for `m = (1 + ε) t v/4`; in the
  limit `c + a c² ≤ 2`, so the construction cannot be extended to `c = 2`. The construction
  lies strictly below this curve (its `a` is at most `0.56` times the bound); whether the curve
  is attained for `1 < c < 2` is open.
- The entropy form of Proposition 11 (the code of a uniformly random vertex has entropy at least
  `t/2` under the hypotheses of Theorem 1(a)).
- Corollary 2 and the examples of Section 7 (hypercube, hypercube with antipodal matchings),
  which `Check.py` verifies for small dimensions.

## Relation to earlier work

J. Fox, H. Huang and B. Sudakov, "On graphs decomposable into induced matchings of linear
sizes", Bull. London Math. Soc. 49 (2017) 45–57, arXiv:1512.07852, Theorem 1.3, prove
`t ≤ (6 + o(1)) log₂ n` for `n`-vertex graphs partitioned into `t` induced matchings of size
exactly `n/4`, and `t ≤ 2 log₂ n + 2` for regular such graphs; the hypercube gives
`t = 2 log₂ n`, and adding two antipodal matchings gives `2 log₂ n + 2` (their Proposition 3.1
and Corollary 3.2). In their concluding remarks they write that `t ≤ 2 log₂ n + 2` "seems
plausible" and ask to improve the constant `6` to `2`. Theorem 1(b) proves that bound, for the
weaker hypothesis on the average size of the matchings, and Theorem 1(a) gives `2 log₂ n` for
bipartite graphs. Their second question asks for a family bridging the Kneser graph and the
hypercube, with `t = c log₂ n`, `c ∈ [1, 2]`, and `r - n/4 = Ω(n / log n)`; Theorem 4 gives such
a family for every `1 < c < 2` in the limit. We did not find these results in the literature; the
search was not exhaustive and is not a proof of priority (Section 1 of the paper).

## Definitions (`Basic.lean`, `Split.lean`, `Induction.lean`, `Swap.lean`, `Exact.lean`, `DoubleCover.lean`)

- A bipartite graph with sides `α`, `β` (finite types) is `E : Finset (α × β)`; its vertices are
  all of `α ⊕ β`, so `v = Fintype.card α + Fintype.card β`.
- `IsInducedPartition E M` for `M : Fin t → Finset (α × β)`: each `M c ⊆ E`; two edges of `M c`
  sharing an endpoint are equal; if `e, f ∈ M c` and `(e.1, f.2) ∈ E` then `(e.1, f.2) ∈ M c`;
  every edge of `E` lies in exactly one `M c`. The headline theorems spell these out as
  hypotheses.
- `bit M y c`: the code; `K M y`: its number of ones; `xe M e = K (left end) - K (right end)`.
- `Inside S F`: all edges of `F` have both endpoints in `S`; `restrict U E`: the edges of `E`
  with both endpoints in `U`.
- `hdeg F y`: degree of `y` in `F`; `W M F c y`: the modified code bit of Lemma 7;
  `nCodes M U`: number of distinct codes on `U`; `pp M y = max(2 d_y - t, 0)`;
  `R E M U = ∑_{e ∈ restrict U E} (6 + 2 xe e) - ∑_{y ∈ U} pp M y`.
- `Hn a b = (a+b) ln (a+b) - a ln a - b ln b` and `pot C n = n ln n / (4 ln 2) + C n` (natural
  logarithms; the paper uses `log₂`).
- General graphs: `G : SimpleGraph V`, classes `M : Fin t → Finset (Sym2 V)`; `liftE`, `liftM`
  are the bipartite double cover and the lifted classes.

Differences between the formal proofs and the text are listed in Section 8 of the paper.

## Files

| File | Content |
|---|---|
| `Basic.lean` | Definitions; Lemma 6. |
| `Numeric.lean` | Lemma 9(a), `Hn`, the potential `pot`, inequality (5), the offset count of the earlier proof. |
| `Split.lean` | Lemma 12 and the covariance bound. |
| `Induction.lean` | Lemma 13; weights and Claims A and B of the earlier proof. |
| `Bound.lean` | The earlier proof: bands and offsets, `t ≤ 2 log₂ v + 84` as `bipartite_bound`. |
| `Swap.lean` | Lemmas 7, 8 and 10. |
| `Exact.lean` | Lemma 9(b), Proposition 11, the end of the proof; Theorem 1(a) as `bipartite_exact`. |
| `DoubleCover.lean` | The bipartite double cover. |
| `Headline.lean` | Theorem 1(a) and (b) (`headline_exact`, `headline_general_exact`), the earlier `+ 84` statements, `#print axioms`. |
| `Check.py` | Finite checks, standard library only: the hypercube examples for `k ≤ 8`, with and without antipodal matchings (including `K_4` and the Clebsch graph); the construction of Section 6 for `(q, d) = (5,1), (6,1), (7,1), (9,2)`, built from the definitions and checked edge by edge (`v = 660, 3600, 16800, 154560`, `t = 10, 12, 14, 18`, `r = 171, 940, 4380, 39200`); Lemma 6, inequality (5) and Lemma 12 on 47 bipartite instances; the induction of the earlier `+ 84` proof run as an algorithm on them; the trade-off on a grid. Exact fractions for weights, floating point for entropy terms; not part of any proof. Run with `python Check.py` (under ten seconds). |
| `work/` | Scratch files; not part of the build. |

## Build

In a checkout that has the shared Lean 4.36 packages:

```sh
lake --packages=../.lake/v436/local.json build
```

Elsewhere: `lake exe cache get` then `lake build` (Lean 4.36.0, Mathlib at the revision in
`lakefile.toml`).

The paper is compiled with Typst: `typst compile Paper.typ Paper.pdf`.
