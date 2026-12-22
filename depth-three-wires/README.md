# Three layers of composite modular gates need nearly quadratic wires for the word problem of A5

Paper: `Paper.typ` / `Paper.pdf`. Lean 4 / Mathlib formalization: the `.lean` files in this
directory, all in the namespace `DepthThree`.

## Results

Fix a modulus `m ≥ 2`. Circuits have at most three layers of gates that sum modulo `m`. Wires
may skip layers, the two lower layers may use arbitrary accepting sets and weights, and the
output gate tests one residue (or its complement). Size is the number of wires.

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Theorem 1 | Deciding a nonconstant property of a product of `n` elements of `A₅` needs `c·n²/(log₂ n)^α` wires, `α = 1 + 2·log_{1+√2} 2 = 2.5728…`, `c = 1/(16384·96^α·⌈log₂ m⌉)`. | `headline` | `Headline.lean` |
| Theorem 2 | The same when each input wire carries an arbitrary function of `d` letters, for all `d ≥ 1` with `2^17·576^d ≤ n`, with constant `1/(16384·96^α·localConst m d)`. | `headline_local_uniform` (fixed `d`: `headline_local`) | `Uniform.lean`, `HeadlineLocal.lean` |
| Corollary 3 | The same for every group that receives a homomorphism from `A₅` (for example `S₅`). | `headline_hom` | `HeadlineLocal.lean` |
| Theorem 4(a) | The block function `blockFnN (d+1) N` on `N` bits needs `c·N²/log₂ N` wires at depth three with input wires reading `d` bits. | `block_lower` | `BlockLower.lean` |
| Theorem 4(b) | Four layers of nonzero `MOD₆` gates compute `blockFnN 2 N` with at most `27·N` wires. | `upper_bound`, `upper_exact` | `Upper.lean` |
| Theorem 4 | Both parts for the same gate convention (`Circuit3 6` against `Circuit4 6`). | `separation` | `Separation.lean` |
| Theorem 5 | The engine: a family of inputs with row wires and party-avoiding wires, and a top residue that is nonzero exactly on the diagonal, forces `2^k ≤ (1 + Σ_{i≤a} C(k,i))·⌈log₂ m⌉·(m·M + 2)`. | `engine` | `Engine.lean` |
| Lemma 6 | Discrepancy of cylinder intersections against a masked generalized inner product. | `disc_bound`, `cylinder_labels` | `Cylinder.lean` |
| Lemma 7 | A diagonal matrix over a finite ring that is a sum of `r` products has at most `r·log₂|R|` rows. | `diagonal_bound` | `Rectangle.lean` |
| Lemma 8 | Choice of the row offset and of the dead places for `d`-local wires. | `local_core` | `Restrict.lean` |
| Lemma 9 | Conjunction words of Pell length over the five-cycles of `A₅`. | `exists_conj_word`, `goodClass_A5`, `splitTwo_A5` | `Words.lean`, `WordsLocal.lean` |
| Theorem 13(a) | The bound of Theorem 2 for every group with a label class (`GoodClass` and `SplitTwo`). | `bound_of_goodClass`, `hard_of_goodClass` | `Groups.lean` |
| Theorem 13(b) | Transfer along a homomorphism, with constants independent of the target group. | `Hard.bound_of_hom` | `Groups.lean` |
| Theorem 13(c) | From a perfect group `H` to a group in which the normal closure of the image of `H` contains every perfect normal subgroup. | `Hard.of_normalClosure` | `Groups.lean` |
| Theorem 13(d) | Lifting along a surjection with solvable kernel. | `Hard.of_solvable_kernel`, `Hard.of_abelian_kernel` | `Groups.lean` |
| Theorem 13(e) | Extensions and products of finite groups. | `Hard.of_extension`, `Hard.prod` | `Groups.lean` |
| Corollary 14 | The bound for `Aᵣ` (every nonconstant property) and `Sᵣ` (every property not constant on some coset of `Aᵣ`), `r ≥ 5`. | `headline_alternating`, `headline_perm` | `GroupsPerm.lean` |
| Theorem 15 | A finite group has the bound if every nonabelian simple quotient of every subnormal subgroup (that is, every nonabelian composition factor) has it; so every finite group has it once every nonabelian finite simple group does. | `Hard.of_compositionFactors`, `hard_of_forall_simple` | `Composition.lean` |
| Proposition 10 | Three layers of nonzero `MOD₆` gates compute `blockFnN 2 N` with `O(N^{13/4})` wires: for every `N ≥ 2` some `Circuit3 6 (Fin N)` does it with `wires ^ 4 ≤ 41^4·2^24·N^13`. | `three_layer_bound`, `three_layer_exact` | `ThreeLayer.lean` |
| Proposition 18 | For a prime power `m = p^e` and every `d`, for large `n` no circuit with `d`-local input wires computes a nonconstant function of the product of `n` letters of `A₅`, and for large `N` none computes `blockFnN (d+1) N` (digit degree over `F_p`, Lucas' theorem). | `prime_power_word`, `prime_power_block` | `PrimePower.lean`, `Degree.lean` |
| Lemma 19 | A family `Λ ⊆ {0,1}^K` shatters at least `|Λ|` sets; if `|Λ| > Σ_{i<s} C(K,i)` it shatters a set of `s` elements. | `card_le_card_shattered`, `exists_shattered` | `Shatter.lean` |
| Theorem 20 | For fixed `m ≥ 2`, `d ≥ 1` and large `n`, the bound `n²/(2^17·9^{1+γ}·ℓ'(m,d)·(log₂ n)^{1+γ})`, `1 + γ = 1 + log_{1+√2} 2 = 1.7864…`, `ℓ'(m,d) = localConst m d`. | `headline_sharp` (finite core `core_sharp`) | `Sharp.lean`, `SharpLayout.lean`, `EngineGen.lean` |
| Corollary 3 with Theorem 20 | The same bound for every group receiving a homomorphism from `A₅`. | `headline_sharp_hom` | `Sharp.lean` |
| Theorems 13(b)–(e), 15 with `1 + γ` | The transfer results for the bound with any exponent `β ≥ 0` (`HardE β m d G`). | `HardE.bound_of_hom`, `HardE.of_normalClosure`, `HardE.of_solvable_kernel`, `HardE.of_extension`, `HardE.prod`, `HardE.of_compositionFactors` | `GroupsSharp.lean` |
| Corollary 21 | A finite group each of whose nonabelian composition factors contains a copy of `A₅` has the bound with exponent `1 + γ` (also stated for `A₅`, `Aᵣ`, `Sᵣ`, `r ≥ 5`). | `hardE_sharp_of_factors`, `hardE_A5_sharp`, `hardE_alternating_sharp`, `hardE_perm_sharp` | `GroupsSharp.lean` |

`Hard m d G` (`Groups.lean`) says that the wire bound holds for every property of `G` that is not
constant on some coset of some perfect normal subgroup (`Sees`); solvable groups satisfy it
vacuously (`hard_of_isSolvable`).

Every theorem in the table depends only on `propext`, `Classical.choice` and `Quot.sound`
(`Headline.lean`, `Separation.lean`, `Uniform.lean`, `Groups.lean`, `GroupsPerm.lean`, `Composition.lean`,
`Sharp.lean`, `GroupsSharp.lean`, `ThreeLayer.lean`, `PrimePower.lean` and the other new files end with `#print axioms`). There is no `sorry`, no added axiom and no
`native_decide`.

`HardE β m d G` (`GroupsSharp.lean`) is the same statement with the exponent `β` in place of `α`;
`Hard m d G` is `HardE alpha m d G` (`hardE_alpha_iff`). Corollary 21 (`hardE_sharp_of_factors`)
assumes that every nonabelian simple quotient `B ⧸ K` of a subnormal subgroup `B` (these are the
nonabelian composition factors) receives an injective homomorphism from `A₅`.

Not formalized (proved in the paper only):

- Proposition 16 (label classes in 26 simple groups by the computation in `groups/`, in
  `PSL(2,q)` for all `q ≥ 4` by an argument with traces, and in all Suzuki groups `Sz(q)`).
- Corollary 17 (every finite group has the bound). Only the reduction from the nonabelian finite
  simple groups to all finite groups is machine-checked (`hard_of_forall_simple`, Theorem 15).
  Thompson's classification of the minimal simple groups, the passage from a simple group to a
  minimal simple section of a minimal non-solvable subgroup, and Proposition 16 are not; the two
  transfer steps used in that passage, Theorem 13(c) and (d), are formalized.
- Lemma 11 and Theorem 12 (AND/OR preprocessing of constant depth below the modular layers; the
  proof uses Theorem 2 exactly as stated in `headline_local_uniform`).
- The remark in Section 7 on output gates whose accepting set is a box or the complement of a box.

The bounds are for three modular layers. They do not give the bound for every constant depth
that would be needed to separate complexity classes.

## Models

- `Model.lean`: `Circuit m n G`, the circuits of Theorem 1. Bottom gates, middle gates, one top
  gate; an input wire reads one position and carries an arbitrary function `G → ZMod m`; a wire
  leaving a gate carries an arbitrary function `ZMod m → ZMod m` of that gate's residue; the
  output is `[top residue + offset ≠ 0]`, optionally negated; size is the number of wires.
- `Local.lean`: `GCircuit m Ω`, the same with input wires carrying arbitrary functions
  `Ω → ZMod m`, and `Local d`: every input wire depends on at most `d` positions.
  `Circuit.toG` embeds the first model in the second with `Local 1`.
- `Upper.lean`, `Standard.lean`: `ModLayer`, a layer of gates that output `1` exactly when the
  number of ones on their incoming wires (with multiplicity, plus wires from the constant one)
  is not divisible by `m`; `Circuit4` and `Circuit3` are four and three such layers, each
  reading only the previous one. `Circuit3.exists_toG` turns a `Circuit3` into a `GCircuit`
  with `Local 1`, the same output and the same number of wires.
- `BlockFn.lean`: the block function `blockFnN h N`.

Differences between the formal proofs and the text are listed in Section 9 of the paper: the
formal proof of Theorem 1 is a two-party variant with a rectangle in place of a cylinder
intersection; the formal four-layer circuit has one wireless extra gate per group; thresholds
`n₀` are not explicit; Theorem 15 is proved by induction over a maximal (not a minimal) normal
subgroup. For Theorem 20 the paid positions are runs of `ρ` slots with an
offset chosen by averaging (instead of cheap positions), the interval `I'` is a copy of `I`
(`A` is an involution), and the entropy estimate is replaced by an integer tail inequality
(`tail_product`). The formal Proposition 10 has an extra wireless gate for the empty set; the
formal Proposition 18 uses the alternating sum over the cube in place of the uniqueness of the
multilinear representation.

## Files

| File | Content |
|---|---|
| `Model.lean`, `Words.lean`, `Rectangle.lean`, `Layout.lean`, `Core.lean`, `Numeric.lean`, `Headline.lean` | Theorem 1 with its own two-party proof. |
| `Local.lean`, `Kinds.lean` | The general model, locality, kinds of positions. |
| `Cylinder.lean` | Lemma 6 and the count of labels on a cylinder intersection. |
| `Engine.lean`, `Restrict.lean` | Theorem 5 and Lemma 8. |
| `WordsLocal.lean`, `HeadlineLocal.lean`, `Uniform.lean` | The word for `d + 1` parties; Theorem 2 and Corollary 3. |
| `BlockFn.lean`, `BlockLower.lean` | The block function and Theorem 4(a). |
| `Upper.lean` | Theorem 4(b). |
| `Standard.lean`, `Separation.lean` | Three-layer circuits of standard gates; Theorem 4 in one statement; Theorem 1 re-derived from Theorem 2 (`headline_of_local`). |
| `Groups.lean`, `GroupsPerm.lean` | `Sees`, `Hard`; Theorem 13 and Corollary 14. |
| `Composition.lean` | Theorem 15. |
| `EngineGen.lean` | The engine and Lemma 8 for families of words indexed by a payload (used for Theorem 20). |
| `Shatter.lean` | Lemma 19 and the binomial tail estimates. |
| `SharpLayout.lean`, `Sharp.lean` | The cells, the switch and the programming; Theorem 20 and Corollary 3 with exponent `1 + γ`. |
| `GroupsSharp.lean` | `HardE`; Theorems 13(b)–(e) and 15 for every exponent; Corollary 21. |
| `ThreeLayer.lean` | Proposition 10. |
| `Degree.lean`, `PrimePower.lean` | Degrees of functions of bits over `F_p`, digit degree through a layer of gates; Proposition 18. |
| `work/` | Scratch files and the sanity scripts `check_upper.py`, `check_disc.py`, `check_depth3_upper.py`; not part of the build. |
| `groups/` | `label_class_search.py` with `grplib.py` and `groups_more.py`: the computation for Proposition 16(a); `search_output.txt` is its output. Not part of the build. |

## Build

In a checkout that has the shared Lean 4.36 packages:

```sh
lake --packages=../.lake/v436/local.json build
```

Elsewhere: `lake exe cache get` then `lake build` (Lean 4.36.0).

The paper is compiled with Typst: `typst compile Paper.typ Paper.pdf` (or the `typst` Python package).
