# Graphs whose edges split into induced matchings of average size n/4 have at most 2 log₂ n + 86 matchings

Paper: `Paper.typ` / `Paper.pdf`. Lean 4 / Mathlib formalization: the `.lean` files in this
directory, all in the namespace `InducedMatchingCovers`. Finite checks: `Check.py`.

## Results

A matching `M` in a graph `G` is induced if every edge of `G` joining two vertices covered by `M`
belongs to `M`. Let the edges of a graph with `v` vertices and `m > 0` edges be partitioned into
`t` induced matchings (empty matchings allowed), and suppose `m ≥ t·v/4`, which holds in
particular if every matching has at least `v/4` edges.

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Theorem 1(a) | If `G` is bipartite, `t ≤ 2 log₂ v + 84`. | `headline` (proved as `bipartite_bound`) | `Headline.lean` |
| Theorem 1(b) | In general, `t ≤ 2 log₂ (2v) + 84 = 2 log₂ v + 86`. | `headline_general` | `Headline.lean` |
| Lemma 7 | Codes: an edge of `M_c` reads `(1,0)` exactly at `c`; `2 - x_e` coordinates split it, so `x_e ≤ 1`; `∑ x_e ≥ 0` if `m ≥ t v/4`. | `ten_iff`, `card_ten`, `nsplit_eq`, `xe_le_one`, `sum_xe_nonneg` | `Basic.lean` |
| Lemma 8 | `4 q (1 - q) ≤ H₂(q)` on `[0,1]`, and `4 A B ≤ (A + B)·ℰ(A, B)`. | `four_log_two_mul_le_binEntropy`, `four_log_two_mul_le_Hn` | `Numeric.lean` |
| Inequality (1) | `N m_c ≤ A B + N l₁ - a A` at a node. | `node_ineq`, `mc_le_left`, `mc_le_right` | `Numeric.lean`, `Split.lean` |
| Lemma 9 | Split lemma: under condition (⋆) some coordinate splits weight at most `N H₂(A/N)/4`. | `exists_good_coord` (covariance bound `cov_le`) | `Split.lean` |
| Lemma 10 | The induction on vertex sets with the potential `f_C(N) = N log₂ N/4 + C N`. | `pot_induction` (with `pot_add`, `sum_pot_le`) | `Induction.lean`, `Numeric.lean` |
| Claims A, B | `f_0` for edges with `x_e = 0`; `f_{21/2}` inside a band of width 8. | `level0`, `levelB` | `Induction.lean` |
| Section 4 | Bands, the eight offsets, the final inequality. | `sum_survive_le`, `card_offsets_ge`, `edge_contrib`, `four_card_le`, `bipartite_bound` | `Bound.lean`, `Numeric.lean` |
| Theorem 1(b), proof | The bipartite double cover. | `isInducedPartition_lift`, `card_lift` | `DoubleCover.lean` |

Every theorem in the table depends only on `propext`, `Classical.choice` and `Quot.sound`
(`Headline.lean` ends with `#print axioms` for both headline theorems). There is no `sorry`, no
added axiom and no `native_decide`.

Proved in the paper and not formalized:

- Theorem 2: `t ≤ 2 log₂ v + √(8 ln v)` for bipartite graphs and `t ≤ 2 log₂ (2v) + √(8 ln (2v))`
  in general (random orderings of the coordinates and Pinsker's inequality). Smaller than
  Theorem 1 for `v < e^882`.
- Theorem 4: for `ℓ`-fold covers by `r` induced matchings, `T = r/ℓ`, `m ≥ v T/4` implies
  `T ≤ 2 log₂ w + 1640`, and `T ≤ 2 log₂ w + 84` if `T` is an integer (`w = v` bipartite,
  `w = 2v` otherwise). The case `ℓ = 1` is Theorem 1.
- Theorem 5 and Section 6: for every `1 < c < 2`, graphs partitioned into `t` induced matchings
  of one common size `r` with `t / log₂ v → c` and `(4r/v - 1) log₂ v → a > 0`, so
  `r = v/4 + Θ(v / log v)`. The limit is approached slowly: the instances that can be built
  have `t / log₂ v` between about `0.99` and `1.07`. The copy bijections in the construction are
  arbitrary.
- Proposition 6: `t (1 + ε)(1 + ε t) ≤ 2 log₂ w + √(8 ln w)` for `m = (1 + ε) t v/4`; in the
  limit `c + a c² ≤ 2`, so the construction cannot be extended to `c = 2`. The construction
  lies strictly below this curve (its `a` is at most `0.56` times the bound); whether the curve
  is attained for `1 < c < 2` is open.
- Corollary 3 and the examples of Section 7 (hypercube, hypercube with antipodal matchings),
  which `Check.py` verifies for small dimensions.

## Relation to earlier work

J. Fox, H. Huang and B. Sudakov, "On graphs decomposable into induced matchings of linear
sizes", Bull. London Math. Soc. 49 (2017) 45–57, arXiv:1512.07852, Theorem 1.3, prove
`t ≤ (6 + o(1)) log₂ n` for `n`-vertex graphs partitioned into `t` induced matchings of size
exactly `n/4`, and `t ≤ 2 log₂ n + 2` for regular such graphs; the hypercube gives
`t = 2 log₂ n`, and adding two antipodal matchings gives `2 log₂ n + 2` (their Proposition 3.1
and Corollary 3.2). In their concluding remarks they ask to improve the constant `6` to `2`,
which Theorem 1 does, and suggest that `t ≤ 2 log₂ n + 2` may always hold, which is not proved
here (the additive constant here is `86`, or `2 + √(8 ln 2n)` by Theorem 2). Their second
question asks for a family bridging the Kneser graph and the hypercube, with `t = c log₂ n`,
`c ∈ [1, 2]`, and `r - n/4 = Ω(n / log n)`; Theorem 5 gives such a family for every `1 < c < 2`
in the limit. A search for later work on both questions found none; it was not exhaustive and
is not a proof of priority (Section 1 of the paper).

## Definitions (`Basic.lean`, `Split.lean`, `Induction.lean`, `DoubleCover.lean`)

- A bipartite graph with sides `α`, `β` (finite types) is `E : Finset (α × β)`; its vertices are
  all of `α ⊕ β`, so `v = Fintype.card α + Fintype.card β`.
- `IsInducedPartition E M` for `M : Fin t → Finset (α × β)`: each `M c ⊆ E`; two edges of `M c`
  sharing an endpoint are equal; if `e, f ∈ M c` and `(e.1, f.2) ∈ E` then `(e.1, f.2) ∈ M c`;
  every edge of `E` lies in exactly one `M c`. The headline spells these out as hypotheses.
- `bit M y c`: the code; `K M y`: its number of ones; `xe M e = K (left end) - K (right end)`.
- `Inside S F`: all edges of `F` have both endpoints in `S`. `Hn a b = (a+b) ln (a+b) - a ln a -
  b ln b` and `pot C n = n ln n / (4 ln 2) + C n` (natural logarithms; the paper uses `log₂`).
- `pf`: the edge weight, `6/7, 1/2, 2/7` for `x_e = 1, 0, -1` and `0` otherwise.
- General graphs: `G : SimpleGraph V`, classes `M : Fin t → Finset (Sym2 V)`; `liftE`, `liftM`
  are the bipartite double cover and the lifted classes.

Differences between the formal proofs and the text are listed in Section 8 of the paper: natural
logarithms throughout, Lemma 10 for an abstract family closed under restriction, edges with
`x_e ≤ -2` kept with weight `0` instead of dropped, the sum over the offsets taken directly.

## Files

| File | Content |
|---|---|
| `Basic.lean` | Definitions; Lemma 7. |
| `Numeric.lean` | Lemma 8, `Hn`, the potential `pot`, inequality (1), the offset count. |
| `Split.lean` | Lemma 9 and the covariance bound. |
| `Induction.lean` | Lemma 10, the weights, Claims A and B. |
| `Bound.lean` | Bands and offsets; Theorem 1(a) as `bipartite_bound`. |
| `DoubleCover.lean` | The bipartite double cover. |
| `Headline.lean` | Theorem 1(a) and (b) with `#print axioms`. |
| `Check.py` | Finite checks, standard library only: the hypercube examples for `k ≤ 8`; the construction of Section 6 for `(q, d) = (5,1), (6,1), (7,1), (9,2)`, built from the definitions and checked edge by edge (`v = 660, 3600, 16800, 154560`, `t = 10, 12, 14, 18`, `r = 171, 940, 4380, 39200`); Lemma 7, inequality (1) and Lemma 9 on 47 bipartite instances; the induction of Sections 3–4 run as an algorithm on them; the trade-off on a grid. Exact fractions for weights, floating point for entropy terms; not part of any proof. Run with `python Check.py` (under ten seconds). |
| `work/` | Scratch files; not part of the build. |

## Build

In a checkout that has the shared Lean 4.36 packages:

```sh
lake --packages=../.lake/v436/local.json build
```

Elsewhere: `lake exe cache get` then `lake build` (Lean 4.36.0, Mathlib at the revision in
`lakefile.toml`).

The paper is compiled with Typst: `typst compile Paper.typ Paper.pdf`.
