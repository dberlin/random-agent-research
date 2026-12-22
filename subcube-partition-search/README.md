# A partition of the cube into m subcubes can be searched by a decision tree with m^(O(log m)) leaves

Paper: `Paper.typ` / `Paper.pdf`. Lean 4 / Mathlib formalization: the `.lean` files in this
directory, all in the namespace `SubcubeSearch`. Finite checks: `Check.py`.

## Results

A subcube of `{0,1}^n` is the set of points agreeing with a partial assignment. If the cube is
partitioned into `m` subcubes, a search tree is a decision tree (one variable per query) that
on every input names the cell containing the input.

    F(m) = ∏_{j=2}^{m} j^(1/(j-1))  ≤  exp((ln m)²/2 + 2)  =  e²·m^((ln m)/2)

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Theorem 1 | Every partition of `{0,1}^n` into `m` subcubes has a search tree with at most `F(m)` leaves and depth at most `min(n, m-1)`. | `exists_search_tree_depth` (without depth: `exists_search_tree`) | `Headline.lean` |
| Proposition 2, upper bound | `F(m) ≤ exp((ln m)²/2 + 2)` for `m ≥ 1`. | `F_le_exp` (combined with Theorem 1: `exists_search_tree_exp`) | `Headline.lean` |
| Proposition 2, lower bound | `exp((ln m)²/2) ≤ F(m)` for `m ≥ 1`. | `exp_le_F` | `Estimate.lean` |
| Proposition 2, constant 1.803 | `F(m) ≤ exp((ln m)²/2 + 1.803)` for `m ≥ 3`. | `F_le_exp_1803` (all three bounds: `F_bounds`) | `Estimate.lean` |
| Corollary 3(a) | The clauses negating the cells of a partition into `m` subcubes have a tree-like Resolution refutation of size at most `3·F(m)`. | `exists_refutation_of_partition` | `Resolution.lean` |
| Corollary 3(b) | An unsatisfiable hitting formula with `m` clauses has a tree-like Resolution refutation of size at most `3·F(m)`. | `exists_refutation_of_hitting` | `Resolution.lean` |
| Corollary 3(c) | If `G` is an unsatisfiable hitting formula with `m` clauses and every clause of `G` contains a clause of `Φ` (a Hitting refutation of `Φ` of size `m`), then `Φ` has a tree-like Resolution refutation of size at most `3·F(m) ≤ 3·exp((ln m)²/2 + 2)`. | `exists_refutation_of_hitting_refutation`, `exists_refutation_of_hitting_refutation_exp` | `HittingRefutation.lean` |
| Lemma 5 | Split lemma: for `M ≥ 2` cells and `0 < q ≤ 1` with `q^(M-1) ≤ 1/M`, some variable has `q^a + q^b ≤ 1`, where `a`, `b` count the cells fixing it to `0`, `1`. | `exists_split` (with `exists_conflict`, `sum_cell`) | `Split.lean` |
| Lemma 6 | `ln x/(x-1)` is decreasing; `F(M-a) ≤ q^a·F(M)` for `q = M^(-1/(M-1))`; the step inequality `F(M-a) + F(M-b) ≤ F(M)`. | `log_div_sub_one_anti`, `F_sub_le`, `F_split_le` | `Numeric.lean` |
| Section 3 | The induction. | `exists_tree_aux`, `restrict_partition` | `Tree.lean` |
| Lemma 7 | A decision tree with `L` leaves that names a falsified clause of `Φ` on every input gives a tree-like refutation of `Φ` with at most `3L - 1` nodes. | `exists_refutation_of_tree`, `exists_deriv_of_tree` | `Resolution.lean` |
| Lemma 7 without weakening (Section 5) | The same tree gives a derivation without weakening of a subclause of `C_ρ` with at most `2L - 1` nodes; for the whole cube, a refutation with at most `2L - 1` nodes. | `exists_deriv_of_tree_noWeaken`, `exists_refutation_of_tree_noWeaken` | `NoWeakening.lean` |
| Corollary 3(a), (b) without weakening | Refutations without weakening of size at most `2·F(m)`. | `exists_refutation_of_partition_noWeaken`, `exists_refutation_of_hitting_noWeaken` | `NoWeakening.lean` |
| Remark after Corollary 3 | A syntactic unsatisfiable hitting formula (any two clauses clash) satisfies `IsUnsatHitting`. | `isUnsatHitting_of_hitting` | `NoWeakening.lean` |
| Example (a) | Four pairwise disjoint cells on 6 variables, 3 fixed variables each, pairwise conflicts at exactly one variable, 32 of 64 points, not a partition, every variable fixed to each value once, and `q^a + q^b > 1` for every variable with `q = 4^(-1/3)`. | `example_a` | `Examples.lean` |
| Example (b) | The `n + 1` cells partition the cube, every search tree has depth `≥ n`, and one has `n + 1` leaves and depth `n`. | `example_b_partition`, `example_b_depth`, `example_b_tree` | `Examples.lean` |
| Example (c) | The five cells partition `{0,1}^3`, every variable is fixed to each value by two cells, and the least number of leaves of a search tree is 6. | `example_c` (with `minLeaves_le`) | `Examples.lean` |
| — | The Resolution system defined here is sound. | `Deriv.sound`, `Deriv.unsat_of_refutation` | `Resolution.lean` |

Every theorem in the table depends only on `propext`, `Classical.choice` and `Quot.sound`
(`Headline.lean`, `Resolution.lean`, `HittingRefutation.lean`, `Estimate.lean`,
`NoWeakening.lean` and `Examples.lean` end with `#print axioms`; `example_b_tree` uses only
`propext` and `Quot.sound`).
There is no `sorry`, no added axiom and no `native_decide`.

Not formalized (proved or quoted in the paper only): Theorem 4, which is Theorem 4.14 of
Filmus, Hirsch, Riazanov, Smal and Vinyals, "Proving Unsatisfiability with Hitting Formulas"
(ITCS 2024; arXiv:2302.06241v2) and is quoted without proof; the derivation, from
Ehrenfeucht–Haussler and Tarsi's lemma, of an `m^(O(log m))` tree for a two-colouring of the
cells; the table of small cases in Section 6 (computed by `Check.py`); and Proposition 8
(covers in which a point lies in at most `r` subcubes).

## Relation to earlier work

Corollary 3(c) is the statement in the form of the paper cited above. Its Theorem 4.2 gives
size `O(2^(2 log³ m))` from a Hitting refutation of size `m`; after the proof of its
Proposition 4.4 the authors write that they "do not know whether it can be improved to
m^{O(log m)}"; its Theorem 4.14 rules out every bound `exp(O((log m)^(2-η)))`, `η > 0`. For
the weaker task of computing a Boolean function that is constant on the cells, `m^(O(log m))`
follows from Ehrenfeucht–Haussler (1989). The bound for the search problem was not found in
the literature; Section 1 of the paper lists what was searched and what was only seen in
abstracts. That is a report of a search, not a proof of priority.

## Definitions (`Basic.lean`, `Resolution.lean`)

- `Term n := Fin n → Option Bool`: a subcube, as a partial assignment. `Sat x T`: the point
  `x` lies in it.
- `IsPartition cells`: every point of the cube lies in exactly one of the cells
  `cells : Fin m → Term n`. This forces `m ≥ 1` and makes the cells pairwise disjoint.
- `DTree n L`: binary trees whose internal nodes query one coordinate and whose leaves carry
  a label; `eval`, `leaves`, `depth`.
- Correctness of a search tree is "for every input `x`, `x` lies in the cell named by
  `t.eval x`".
- `F m`: the product over `Finset.Icc 2 m` of `(j : ℝ) ^ (1 / ((j : ℝ) - 1))`.
- `Lit n := Fin n × Bool` (`(i, true)` is `x_i`, `(i, false)` is `¬x_i`), `Clause n :=
  Finset (Lit n)`, `Satisfies x C`: some literal of `C` is true under `x`.
- `Deriv Φ C`: tree-like derivations of `C` from axioms `Φ`, as an inductive type, with rules
  axiom, weakening (`C ⊆ D`), and resolution on a variable (`C ∋ x_i`, `D ∋ ¬x_i` give
  `(C \ {x_i}) ∪ (D \ {¬x_i})`). `size` counts all nodes, including weakenings. A refutation
  is a derivation of the empty clause.
- `blocker T`: the clause falsified exactly by the points of the subcube `T`.
- `IsUnsatHitting G`: every total assignment falsifies exactly one clause of `G`.
  Tautological clauses are allowed and are never the falsified one.

Differences between the formal proofs and the text are listed in Section 7 of the paper: the
induction (`exists_tree_aux`) is for an arbitrary index type and a finite set of live cells,
and erases the queried coordinate from the surviving cells, which then partition the whole
cube again; the product measure of the split lemma appears as explicit midpoint weights; a
`DTree` may query a variable twice, and Lemma 7 covers that case.

## Files

| File | Content |
|---|---|
| `Basic.lean` | Definitions. |
| `Numeric.lean` | Facts about `F`, Lemma 6, the estimate of Section 4. |
| `Split.lean` | Lemma 5. |
| `Tree.lean` | The induction of Section 3. |
| `Headline.lean` | Theorem 1 and Proposition 2 (upper bound). |
| `Resolution.lean` | Tree-like Resolution, soundness, Lemma 7, Corollary 3(a), (b). |
| `HittingRefutation.lean` | Corollary 3(c). |
| `Estimate.lean` | Proposition 2: the lower bound and the constant 1.803. |
| `NoWeakening.lean` | Lemma 7 and Corollary 3(a), (b) without weakening; syntactic hitting formulas. |
| `Examples.lean` | The three examples of Section 6. |
| `Check.py` | Finite checks, standard library only: all 89512 partitions of `{0,1}^4` and all partitions of smaller cubes, 26000 random partitions for `5 ≤ n ≤ 7` (split lemma at every node of the tree of the proof, leaf and depth bounds, optimal trees), `F(m)` for `m ≤ 10^6`, the examples of Section 6. Floating point; not part of any proof. Run with `python Check.py` (about 20 seconds). |
| `work/` | Scratch files; not part of the build. |

## Build

In a checkout that has the shared Lean 4.36 packages:

```sh
lake --packages=../.lake/v436/local.json build
```

Elsewhere: `lake exe cache get` then `lake build` (Lean 4.36.0, Mathlib at the revision in
`lakefile.toml`).

The paper is compiled with Typst: `typst compile Paper.typ Paper.pdf`.
