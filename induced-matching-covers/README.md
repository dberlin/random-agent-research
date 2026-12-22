# Graphs whose edges split into induced matchings of average size n/4 have at most 2 log₂ n + 2 matchings

Paper: `Paper.typ` / `Paper.pdf`. Lean 4 / Mathlib formalization: the `.lean` files in this
directory, all in the namespace `InducedMatchingCovers`. Finite checks: `Check.py`. Computations used in
the proofs of Sections 9 to 12: `CoverCertificates.py`.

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
| Inequality (12) | The counting inequality in the proof of Proposition 5. | `node_ineq` | `Numeric.lean` |

Multicovers. A list of `r` induced matchings (repetitions and empty entries allowed) is an
`ℓ`-fold cover if every edge lies in exactly `ℓ ≥ 1` of them; put `T = r/ℓ` and suppose
`m ≥ v T/4`.

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Theorem 3(a), integral `T` | `T ≤ 2 log₂ v` for bipartite `G`, `T ≤ 2 log₂ (2v)` in general. | `cover_exact`, `cover_general_exact` (with `r = T ℓ`, `T : ℕ`); `cover_exact'`, `cover_general_exact'` (with `ℓ ∣ r` and `T = r/ℓ` real) | `CoverHeadline.lean` |
| Theorem 3(a), every `T` | The same bounds for every `T = r/ℓ`. | `frac_exact`, `frac_general_exact` (proved as `bipartite_frac`) | `FracHeadline.lean`, `Lemma13.lean` |
| Lemmas 6, 7, 10 and Proposition 11 for covers | `ℓ`-fold versions with `x_e = d_u + d_w - T`: `ℓ (2 - x_e)` coordinates split `e`; the modified codes differ in `ℓ (D_e - x_e)` coordinates; the good coordinate; `R(U) ≤ 3 |U| log₂ K(U)` with `s_y = 2 d_y - T`. | `ten_iff_cov`, `nsplit_eq_cov`, `xT_le_one`, `card_W_true_cov`, `card_W_ne_cov`, `exists_good_col_cov`, `RT_le`, `RT_univ_ge`, `bipartite_cover_exact` | `Cover.lean` |
| Proposition 12 | `Φ(U) ≤ |U| log₂ K(U)` for the potential with charges at receivers; inequalities (6), (7). | `Phi_le` (with `charge_le`, `Phi_decomp`, `exists_good_col_charge`) | `Fractional.lean` |
| Inequalities (9) | Lower bounds for `f` and `g`. | `gF_ge_four_thirds`, `gF_ge_sub_two`, `fF_ge_half`, `fF_ge_two_thirds` | `Fractional.lean` |
| Lemma 13 | If `4m ≥ vT`, then `C(V) ≥ λ (ν + k S)`; identity (8). | `lemma13` (with `sum_xR`, `sum_xR_split`, `nPos_eq`, `even_count`, `even_vertex`, `odd_scalar`) | `Lemma13.lean` |
| Theorem 1(a) and Theorem 3(a), integral `T`, for a `SimpleGraph` with `G.Colorable 2` | As above, stated for a 2-colourable simple graph. | `bipartite_graph_exact`, `bipartite_graph_cover_exact` | `Corollary2.lean` |

Corollary 2 and the examples.

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Corollary 2, bounds | If every one of `t` induced matchings partitioning `G` has at least `n/4` edges, then `t ≤ 2 log₂ n + 2`, and `t ≤ 2 log₂ n` if `G` is bipartite. | `cor2_general`, `cor2_bipartite` | `Corollary2.lean` |
| Corollary 2, equality | For `n = 2^k ≥ 4` the largest `t` of a bipartite `(n/4, t)`-RS graph on `n` vertices is `2k`; for `n = 4^j ≥ 4` the largest `t` of an `(n/4, t)`-RS graph on `n` vertices is `2 log₂ n + 2`. | `cor2_bipartite_max`, `cor2_general_max` (as `IsGreatest` on the vertex type `Fin k → Bool`) | `Corollary2.lean` |
| Section 7 | The `2k` matchings `M_(i,p)` partition `Q_k` into induced matchings of size `2^k/4`; for even `k` the `2k + 2` matchings of `Q_k^+` do the same; `Q_k` is bipartite and `Q_k^+` is not. | `cube_isList`, `cube_card`, `cubePlus_isList`, `cubePlus_card`, `cube_colorable`, `Qp_not_colorable` | `Hypercube.lean`, `Corollary2.lean` |
| Lemma 15 | For `k ≥ 2` every induced matching of `Q_k` has at most `2^k/4` edges, with equality only for the `M_(i,p)`; for even `k` the same for `Q_k^+` and its `2k + 2` matchings. | `lemma15_cube`, `lemma15_cubePlus` | `Lemma15.lean` |

Orders beyond the equality cases, for `T = 2k` with an integer `k ≥ 2` (Sections 9 to 13 of the
paper). In this table `G` is bipartite and `k`-regular with a list of `2kℓ` induced matchings
covering every edge exactly `ℓ ≥ 1` times.

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Proposition 17 | For every `k ≥ 2` and `ℓ` there is such a `G` with `3·2^(k-1)` vertices; for `k ≥ 3` every matching has `n/4` edges. | `second_family` (with `Hx_card`, `Hx_colorable`, `Hx_degree`, `Hx_isList`, `Hx_class_card`, `IsInducedList.repeat_cover`) | `SecondFamily.lean` |
| Lemma 18, in part | With `X_y` the indices covering `y`: `\|X_y\| = ℓ·deg y`; the two ends of an edge are covered together at exactly the `ℓ` indices of the edge and both missed at exactly `ℓ` indices; edges sharing a vertex have disjoint index sets; two vertices of one side have at most two common neighbours; in a four-cycle the indices of an edge are those missing both ends of the opposite edge. | `card_cov`, `cov_inter_cov`, `card_cls`, `card_missed`, `cls_disjoint`, `codeg_left`, `codeg_right`, `square_cls` | `Regular.lean` |
| Inequality (14) | `2 \|F(U)\| ≤ \|U\| log₂ \|U\|`; if every vertex of `U` has at least `d` neighbours in `U`, then `\|U\| ≥ 2^d`. | `subset_bound`, `min_degree_order` | `Regular.lean` |
| Lemma 22 | No five vertices of one side have each at least three neighbours among the same five vertices of the other side. | `no_five_rows` | `Regular.lean` |
| Corollary 26, first statement, `2 ≤ k ≤ 4` | `G` has `2^k` or at least `3·2^(k-1)` vertices. | `regular_second_order` | `Regular.lean` |
| Theorem 34, attainment of `96` for `k = 7` | The `96` vertices of `Q_7` whose coordinates `5` and `6` are not both `1` each have at least `6` of their neighbours `flp x i` among them. | `order96_card`, `order96_degree` | `Order96.lean` |

Both bounds of Theorem 1 are attained: by the hypercube `Q_k` (bipartite, `t = 2k`, `v = 2^k`)
and, for even `k`, by `Q_k` with two antipodal matchings added (`t = 2k + 2`), for instance `K_4`
(`k = 2`) and the Clebsch graph (`k = 4`, `v = 16`, `t = 10`); this is formalized
(`cor2_bipartite_max`, `cor2_general_max`). By Theorem 3(b) of the paper (not formalized), these
are the only graphs and partitions attaining them.

Every theorem in the tables depends only on `propext`, `Classical.choice` and `Quot.sound`
(`Headline.lean`, `CoverHeadline.lean`, `Corollary2.lean`, `Lemma15.lean`,
`FracHeadline.lean`, `SecondFamily.lean`, `Regular.lean` and `Order96.lean` end with `#print axioms` for their main theorems). There is no `sorry`, no
added axiom and no `native_decide`.

The development also keeps the earlier, weaker theorems `headline` (`t ≤ 2 log₂ v + 84`) and
`headline_general` (`t ≤ 2 log₂ (2v) + 84`), with the same hypotheses, proved by a different
argument (bands of codes, Claims A and B: `Bound.lean`, `level0` and `levelB` in
`Induction.lean`; a split lemma for weighted edges, `exists_good_coord` with `cov_le`, in
`Split.lean`; an induction on vertex sets with the potential `N log₂ N/4 + C N`, `pot_induction`
with `pot_add`, `sum_pot_le`, in `Induction.lean` and `Numeric.lean`). The exact theorems
supersede them; the paper no longer describes that proof.

Proved in the paper and not formalized. The proofs in Sections 1 to 8 have been read
independently; none of the following is machine-checked.

- Theorem 3(b), equality cases (also for `ℓ = 1`): for bipartite `G`, `T = 2 log₂ v` if and only
  if `G ≅ Q_k` (`k ≥ 1`) and the list is `ℓ` copies of each of the `2k` matchings `M_(i,p)`
  (edges in direction `i` whose endpoints have parity `p` on the other coordinates); for
  non-bipartite `G`, `T = 2 log₂ (2v)` if and only if `G ≅ Q_k^+` (`Q_k` plus antipodal edges,
  `k` even `≥ 2`) and the list is `ℓ` copies of each of its `2k + 2` matchings. Hence also the
  statement that equality in Corollary 2 holds only for these graphs. Only the examples with
  `ℓ = 1` are formalized (table above).
- Lemma 14 (the double cover of `Q_k^+` is `Q_(k+1)`). Lemma 15 is formalized without it (see the
  paper, Section 14).
- Corollary 16: if the fractional strong chromatic index `χ*` satisfies `4m ≥ v χ*`, then
  `χ* ≤ 2 log₂ w`, with equality only for `Q_k` (`k ≥ 2`) and `Q_k^+` (`k` even `≥ 2`), where
  the optimal fractional colouring is unique (weight 1 on each `M_(i,p)`). The Lean bound
  `frac_general_exact` applies to every `ℓ`-fold cover, but the reduction from fractional
  colourings to covers (rationality of an optimal solution) is not formalized.
- A stability statement for the equality cases is recorded in Section 8 as a remark **without
  proof** (the proof is not included in the paper). It has content only for large `k`: since
  `n` is an integer, every non-equality case already has `Δ ≥ log₂(1 + 2^(-k))`, which exceeds the
  stated bounds for `k ≤ 22` (general) and `k ≤ 14` (regular).
- Theorem 4 and Section 6: for every `1 < c < 2`, graphs partitioned into `t` induced matchings
  of one common size `r` with `t / log₂ v → c` and `(4r/v - 1) log₂ v → a > 0`, so
  `r = v/4 + Θ(v / log v)`. The limit is approached slowly: the instances that can be built
  have `t / log₂ v` between about `0.99` and `1.07`. The copy bijections in the construction are
  arbitrary.
- Proposition 5 (except inequality (12)): `t (1 + ε)(1 + ε t) ≤ 2 log₂ w + √(8 ln w)` for
  `m = (1 + ε) t v/4`; in the limit `c + a c² ≤ 2`, so the construction cannot be extended to
  `c = 2`. The construction lies strictly below this curve (its `a` is at most `0.56` times the
  bound); whether the curve is attained for `1 < c < 2` is open.
- The entropy form of Proposition 11 (the code of a uniformly random vertex has entropy at least
  `t/2` under the hypotheses of Theorem 1(a)), and the corresponding remark after Proposition 12.
- Theorem 35 for `k = 5`, `k = 6` and `k = 7` (**computer-assisted**): a bipartite `k`-regular graph
  with an `ℓ`-fold cover by `2kℓ` induced matchings has `2^k` or at least `3·2^(k-1)` vertices (`128`
  or at least `192` for `k = 7`). (For `2 ≤ k ≤ 4` the bound is formalized, see above; that `2^k`
  occurs only for `Q_k` is Theorem 3(b).) The case `k = 7` is proved in Lemmas 34.1 to 34.4: between
  the two orders all matchings would have the same size (Lemma 34.3), and this is impossible
  (Lemma 34.4). We do not know the second order for `k ≥ 8`.
- Theorems 35.2, 35.3 and 35.7 (**computer-assisted**): the same without regularity. Let `2 ≤ k ≤ 7` and
  let a graph with `v ≥ 1` vertices and average degree at least `k` have an `ℓ`-fold cover by `2kℓ`
  induced matchings. If it is bipartite, it is `Q_k` or has at least `3·2^(k-1)` vertices, and if it has at
  most `6, 13, 26, 51, 100, 192` vertices (`k = 2, …, 7`), it is `k`-regular; for `k = 2` the number `6` is
  best possible. If it is not bipartite, it is `Q_(k-1)^+` (`k` odd) or has at least `3·2^(k-2)` vertices;
  for `k = 7` this is order `64` or at least `96`.
  The same orders hold if the fractional strong chromatic index is at most `2k`. The proofs use an
  inequality at one vertex of large degree (Lemma 35.1, no computation), Lemmas 35.4 and 35.5, and
  explicit numbers that the script checks. No part of this is formalized, for any `k`:
  `regular_second_order` is about `k`-regular graphs only.
- Proposition 35.8 (no computation): for every odd `k ≥ 5` there is an explicit connected `k`-regular
  graph with `3·2^(k-2)` vertices that is not bipartite and whose edges are partitioned into `2k` induced
  matchings with `v/4` edges each. The script checks it edge by edge for `k = 5, 7, 9` (`24`, `96`, `384`
  vertices); the check is not part of the proof.
- Corollary 35.9 (bounds **computer-assisted**, through Theorem 35.7): a graph that is not bipartite, with
  average degree at least `k` and an `ℓ`-fold cover by `2kℓ` induced matchings, has `16` or at least `24`
  vertices for `k = 5` and `64` or at least `96` for `k = 7`, and all four orders occur.
- Proposition 35.10 (**computer-assisted** only through Theorem 35.2 for `k = 3`): for `k = 3` such a graph
  has `4` or at least `8` vertices, and both occur (`K_4`; two disjoint copies of `K_4`, or a connected graph of order `8`); so the bound
  `3·2^(k-2) = 6` is not attained. For `k = 6` we do not know whether `3·2^(k-2) = 48` is attained, and
  for odd `k ≥ 9` whether `3·2^(k-2)` is the second order.
- Lemma 35.11 (no computation): if a graph contains a triangle with vertices of degrees `a`, `b`, `c`, the
  `a + b + c - 3` edges meeting it lie in different induced matchings, so an `ℓ`-fold cover has at least
  `(a + b + c - 3)ℓ` members; a `k`-regular graph with a triangle has fractional strong chromatic index at
  least `3k - 3`, which is larger than `2k` for `k ≥ 4`.
- Proposition 35.12 (no computation): no `4`-regular graph with at most `15` vertices, bipartite or not, has an
  `ℓ`-fold cover by `8ℓ` induced matchings.
- Proposition 35.13 (no computation): for every even `k ≥ 4` there is a connected graph with `2^k` vertices and
  average degree `k` (degrees `k - 1`, `k`, `k + 1`) that is not bipartite and whose edges are partitioned into `2k`
  induced matchings with `v/4` edges each: `Q_k^+` without the edges of `M_(1,0)` and `M_(2,0)`. So for `k = 6` the
  least order of a graph that is not bipartite, with average degree at least `k` and an `ℓ`-fold cover by `2kℓ`
  induced matchings, is between `48` and `64` (lower bound **computer-assisted**, through Theorem 35.7). A
  `k`-regular example for every `k ≥ 3` is the Kneser graph of the `(k-1)`-subsets of a `(2k-1)`-set (order `35` for
  `k = 4`), whose fractional strong chromatic index is `2k - 1`.
- Theorem 35.14 and Corollary 35.15, with Lemmas 35.16 and 35.17: a graph with average degree at least `4` and an
  `ℓ`-fold cover by `8ℓ` induced matchings, bipartite or not, regular or not, has at least `16` vertices. With `16`
  vertices it has `32` edges, all matchings have four edges, its fractional strong chromatic index is `8`, and it is
  `Q_4` or one of two explicit graphs `Y_2`, `Y_4` that are neither bipartite nor regular (`Y_4` is the graph of
  Proposition 35.13 for `k = 4`). So the least order of a graph that is not bipartite is also `16`, and a `4`-regular one has
  at least `17` vertices; we know no `4`-regular one below the order `35`. All this is proved without a computer, except
  that `Q_4` is the only `4`-regular graph of order `16` (and with it the bound `17`): this is **computer-assisted**,
  through a small enumeration in Lemma 35.17 that the script carries out. An independent exhaustive enumeration
  mentioned in a remark of the paper is not part of the script, and nothing depends on it.
- Lemma 35.6 (**computer-assisted**, through Lemma 34.2): for `k = 7` and a bipartite graph with `192`
  vertices as above every matching of the list has exactly `48` edges.
- Theorem 34 (**computer-assisted**): for `k ≥ 6`, a nonempty subgraph of minimum degree at least
  `6` of such a graph has exactly `64` or at least `96` vertices, and with `64` it is a 6-cube; `96` occurs for every `k ≥ 6` (for `k = 6` the example is the graph of `second_family`, for `k = 7` it is formalized in
  `Order96.lean`, and `k ≥ 8` is not formalized). The proof uses Lemmas 27 to
  33: bounds for `7 × 6`, `7 × 8`, `13 × 12` and `14 × 13` (Lemma 28), no `24` rows of degree at
  least `5` on `23` columns (Lemma 29), how a set placed in a cube extends across a coordinate
  (Lemma 29.1, no computation), the structure of some dense small subgraphs and further one-sided
  bounds (Lemmas 29.2 to 29.4), at most `126` edges from `25` rows of degree at least `5` to `24`
  columns and at most `133` from `26` such rows to `25` columns (Lemma 29.5), and the exclusion of
  the orders `88`, `90`, `92`, `94` (Lemmas 31, 32) and `91`, `93`, `95` (Lemma 33).
- Theorems 24 and 25, Corollary 26 for `k = 5` and for covers with fewer than `10ℓ` bad
  coordinates, Lemmas 19 to 21, 23, 27 to 33 (including 29.1 to 29.5) and 34.1 to 34.4, and the statements of Lemma 18 about the codes
  `Z_y` and the sets `J_e`. Theorem 25(a) for `d = 5`, and therefore Theorem 25(b) for `d ≥ 5` and
  Corollary 26 for `k = 5` and (for every `k ≥ 5`) for covers with fewer than `10ℓ` bad coordinates,
  are **computer-assisted**; Theorem 25(a) for `d = 5`, Lemma 21 and Lemmas 23 and 27 to 33 (except
  Lemma 29.1) use `CoverCertificates.py`; Lemmas 34.2 to 34.4 depend on it through its values `T(s)`,
  Lemmas 27, 29 and 29.5 and Theorems 25(a) and 34, and Theorem 35 depends on it for `k = 5`, for
  `k = 6` through Theorem 34, and for `k = 7` through Lemmas 34.3 and 34.4.
- Theorem 36 with Lemmas 37 to 41 (no computation): for `k ≥ 2` and a graph with an `ℓ`-fold cover by
  `2kℓ` induced matchings and `2m ≥ kv > 0`, put `n = v` if it is bipartite and `n = 2v` otherwise;
  then `n = 2^k` or `log₂ n ≥ k + 10^(-15)`. It says more than integrality of `n` only for
  `k ≥ 51`.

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
a family for every `1 < c < 2` in the limit. We did not find these results, the bound for
non-integral `T` or the equality cases in the literature; the search was not exhaustive and is not
a proof of priority (Section 1 of the paper).

## Definitions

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

- Covers (`Cover.lean`): `IsInducedCover E ℓ M` replaces "exactly one" by "exactly `ℓ`"
  (`(univ.filter (fun c => e ∈ M c)).card = ℓ`). For integral `T`, `xT E T e = d_u + d_w - T`
  with `d` the degree in `E` (the paper's `x_e`; the code difference `xe M e` equals `ℓ · xT`),
  `ppT E T y = max(2 d_y - T, 0)` and `RT E T U` the corresponding `R(U)`.
- Arbitrary `T` (`Fractional.lean`, `Lemma13.lean`): `T` is a real number with `r = T ℓ`;
  `tfl T = ⌊T⌋`, `alT`, `beT`, `kap`, `laT` are `α`, `β`, `β/(1+α)`, `λ`; `IsPos`, `Recv`,
  `SymV` are positive edges, receivers and vertices of degree `(t+1)/2`; `xR E T e` is `x_e`;
  `pc E T U y` is `p_y`; `fF`, `gF` are `f`, `g`; `Cpot` and `Phi` are `C(U)` and `Φ(U)`;
  `nu`, `nPos`, `Sdev` are `ν`, `P`, `S`.
- Hypercubes (`Hypercube.lean`): `Cube k = Fin k → Bool`; `Q k` and `Qp k` are `Q_k` and
  `Q_k^+` as `SimpleGraph`s; `cubeM k i p` and `antiM k p` are `M_(i,p)` and the antipodal
  matchings; `IsInducedList G N` says that a family of edge sets of `G` consists of induced
  matchings partitioning the edges.
- Second family (`SecondFamily.lean`): `Hx j` is the graph of Proposition 17 for `k = j + 2`, on
  `Cube j × Fin 6`; `HxM j` its `2j + 4` matchings (`vM i p` vertical, `hM j a` by label).
- Regular covers (`Regular.lean`): `cov M y` is the set of indices whose matching covers `y`,
  `cls M e` the set of indices whose matching contains `e`; the hypotheses are
  `IsInducedCover E ℓ M`, `r = 2 * k * ℓ` and `hdeg E y = k` for every vertex `y`.
- Order 96 (`Order96.lean`): `InS96 x` says that the coordinates `5` and `6` of `x : Cube 7` are
  not both `true`; the degree is counted as the number of indices `i : Fin 7` with `InS96 (flp x i)`
  (that the `flp x i` are the pairwise different neighbours of `x` is not stated in Lean).

Differences between the formal proofs and the text are listed in Section 14 of the paper.

## Files

| File | Content |
|---|---|
| `Basic.lean` | Definitions; Lemma 6. |
| `Numeric.lean` | Lemma 9(a), `Hn`, the potential `pot`, inequality (12), the offset count of the earlier proof. |
| `Split.lean` | Split lemma and covariance bound of the earlier proof. |
| `Induction.lean` | Induction lemma, weights and Claims A and B of the earlier proof. |
| `Bound.lean` | The earlier proof: bands and offsets, `t ≤ 2 log₂ v + 84` as `bipartite_bound`. |
| `Swap.lean` | Lemmas 7, 8 and 10. |
| `Exact.lean` | Lemma 9(b), Proposition 11, the end of the proof; Theorem 1(a) as `bipartite_exact`. |
| `DoubleCover.lean` | The bipartite double cover. |
| `Headline.lean` | Theorem 1(a) and (b) (`headline_exact`, `headline_general_exact`), the earlier `+ 84` statements, `#print axioms`. |
| `Cover.lean` | Lemmas 6, 7, 10 and Proposition 11 for `ℓ`-fold covers; Theorem 3(a) for bipartite graphs and integral `T` (`bipartite_cover_exact`). |
| `CoverHeadline.lean` | Theorem 3(a) for integral `T` (`cover_exact`, `cover_general_exact` and primed forms), the lift of covers to the double cover, `#print axioms`. |
| `Fractional.lean` | The potential `Φ` for arbitrary `T`, inequalities (6), (7), (9), Proposition 12 (`Phi_le`). |
| `Lemma13.lean` | Identity (8), Lemma 13 (`lemma13`), Theorem 3(a) for bipartite graphs and every `T` (`bipartite_frac`). |
| `FracHeadline.lean` | Theorem 3(a) for every `T` (`frac_exact`, `frac_general_exact`), `#print axioms`. |
| `Hypercube.lean` | `Q_k`, `Q_k^+`, the matchings `M_(i,p)` and the antipodal matchings; they partition the edges into induced matchings of size `2^k/4`. |
| `Corollary2.lean` | Theorem 1(a) and Theorem 3(a) (integral `T`) for 2-colourable simple graphs; Corollary 2 with its equality cases; `Q_k^+` is not bipartite; `#print axioms`. |
| `Lemma15.lean` | Lemma 15 for `Q_k` and `Q_k^+`, `#print axioms`. |
| `SecondFamily.lean` | The graphs of Proposition 17 and their matchings, for every `k ≥ 2` and `ℓ` (`second_family`), `#print axioms`. |
| `Regular.lean` | Regular covers: parts of Lemma 18, inequality (14), Lemma 22, the second order for `2 ≤ k ≤ 4` (`regular_second_order`), `#print axioms`. |
| `Order96.lean` | The example of order `96` in Theorem 34 for `k = 7` (`order96_card`, `order96_degree`), `#print axioms`. |
| `CoverCertificates.py` | The table `W` of Lemma 21 (for `a + b ≤ 51`) and the finite enumerations used in Lemmas 23, 27 to 33 (except 29.1) and Theorem 25(a), in integers and exact fractions, standard library only; every result is compared with the list printed in the paper and an assertion fails if they differ. It also repeats the arithmetic of Lemmas 34.2 to 34.4 and checks the certificates for average degree at least `k` (Theorems 35.2 and 35.3, Lemmas 35.4 to 35.6), and carries out the enumeration in Lemma 35.17. It is part of the proofs that quote it and is not verified in Lean. It also checks the graphs of Proposition 17 for `2 ≤ k ≤ 7`, the example of order `7` for `k = 2`, the graphs of Proposition 35.8 for `k = 5, 7, 9` and the orders `6` and `8` for `k = 3` (Proposition 35.10), Lemma 35.11 and the edge count of Proposition 35.12 on a few explicit graphs, the graphs of Proposition 35.13 for `k = 4, 6`, the Kneser graph of order `35`, the graphs `Y_2` and `Y_4` of Theorem 35.14, and tests the inequalities of Sections 12.2 to 12.4 on examples; these checks are not part of a proof. Run with `python CoverCertificates.py` (a few seconds, one process). |
| `Check.py` | Finite checks, standard library only: the hypercube examples for `k ≤ 8`, with and without antipodal matchings (including `K_4` and the Clebsch graph); the construction of Section 6 for `(q, d) = (5,1), (6,1), (7,1), (9,2)`, built from the definitions and checked edge by edge (`v = 660, 3600, 16800, 154560`, `t = 10, 12, 14, 18`, `r = 171, 940, 4380, 39200`); Lemma 6, inequality (12) and the split lemma of the earlier proof on 47 bipartite instances; the induction of the earlier `+ 84` proof run as an algorithm on them; the trade-off on a grid. Exact fractions for weights, floating point for entropy terms; not part of any proof, and it does not test the arguments of Sections 4 and 8 to 13 of the paper. Run with `python Check.py` (under ten seconds). |

## Build

In a checkout that has the shared Lean 4.36 packages:

```sh
lake --packages=../.lake/v436/local.json build
```

Elsewhere: `lake exe cache get` then `lake build` (Lean 4.36.0, Mathlib at the revision in
`lakefile.toml`).

The paper is compiled with Typst: `typst compile Paper.typ Paper.pdf`.
