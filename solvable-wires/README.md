# One bit of a product in S4 needs nearly quadratic wires in three layers of composite modular gates

Paper: `Paper.typ` / `Paper.pdf`. Lean 4 / Mathlib formalization: the `.lean` files in this
folder. Companion of `../depth-three-wires`, whose Problem 5 it answers.

`B(g) = [g(0) ∈ {1,3}]` for `g ∈ S4`. The model is that of the companion paper: gates hold
residues in `Z_m`, an input wire carries an arbitrary `Z_m`-valued function of at most `d`
letters, a wire from a gate carries an arbitrary function of its residue, wires may skip
layers, the output is `[top residue ≠ a]` or its negation, and the size is the number of wires.

## Results

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Theorem 1 | as stated: `n` bottom and `n` middle gates, offset 0, not negated, exactly `n^2 + 3n` wires compute `B(w_1⋯w_n)` | `piBit_upper_exact` | `PaperForm.lean` |
| Theorem 1 (upper bound form) | the same with `wires ≤ n^2 + 3n` | `piBit_upper` | `OneS4Upper.lean` |
| Theorem 2 | every `m ≥ 2`, `d`, every `f` not constant on a coset of `V4`, `n ≥ n₀ = 2^((6d+40)^2) + 4⌈log₂ m⌉`: `n^2 ≤ K(m,d)·P(b)^2·wires` with `b = ⌈√(2 log₂ n)⌉` | `lower_exact` | `PaperForm.lean` |
| Theorem 2 (asymptotic form) | for every real `C > 2√2·log₂ 6` there are `c > 0`, `n₀` with `c·n^2 / 2^(C·√log₂ n) ≤ wires` for `n ≥ n₀` (`c` depends on `m`, `d`, `C`) | `lower_sharp` | `PaperForm.lean` |
| Corollary 3 (lower half) | the same for `B`, `m = 6`, `d = 1` | `piBit_lower_sharp` | `PaperForm.lean` |
| Theorem 2, weaker exponent | `c·n^2 / 2^(16·√log₂ n)`, also `d = 0` | `lower_general`, `piBit_lower` | `Headline.lean` |
| Theorem 2, remarks | `P(b) ≤ 12·b·6^b`; `K(6,1) = 2404` | `Pslots_le_six`, `Kconst_six_one` | `PaperForm.lean` |
| Proposition 4 | every `f` constant on the cosets of `V4`, every `n`: depth three over `Z_6`, 1-local, offset 0, at most `2nβ + n + (6β^2+2β+2)(2β+4)` wires, `β = ⌈√n⌉` | `prop4_ceil` | `S3Circuit.lean` |
| Proposition 4, variants | any `β` with `n ≤ β^2`; at most `250·n·√n` wires for `n ≥ 1` | `prop4`, `prop4_three_halves` | `S3Circuit.lean` |
| Lemma 5 | `F_4` by tables, `γ(u,c,s)` bijective onto `S4`, composition law, translations = `V4`, `r`, `T`, `v`, `T^2 = 1`, `T r^c T = r^(-c)`, `B(g) = π(g(0))` | `gam_bijective`, `gam_mul`, `gam_translations`, `gam_rr`, `gam_TT`, `gam_vv`, `rr_eq`, `TT_sq`, `TT_rot_TT`, `piBit_eq_fpi` | `Field4.lean` |
| Remark (d) | for `n = 2^k`, `d = 1, 2, 3`: exactly when the hypotheses of Theorem 15 hold and when the bound exceeds `n`; `K(6,2)`, `K(6,3)` | `remark_d_one`, `remark_d_two`, `remark_d_three`, `Kconst_six_two`, `Kconst_six_three` | `Range.lean` |
| Theorem 15 | fixed `n`, `b`: `n^2 ≤ K(m,d)·P(b)^2·wires` under three explicit hypotheses | `wires_lower` | `Headline.lean` |
| Theorem 15, first case | the engine applied to the lookup word | `core` | `Lower.lean` |
| Lemmas 6, 7 | conjunction block, lookup gate | `and_step`, `ev_andBlock`, `gate_step`, `ev_gate` | `S4Word.lean`, `TWord.lean` |
| Lemma 8 | translation word | `sum_tK`, `prod_kv` | `S4Word.lean` |
| Lemma 9 | orientation | `orient` | `S4Word.lean` |
| Section 3 | the word, its value and length | `ev_prog`, `length_prog`, `diag_oneHot` | `TWord.lean`, `Lower.lean` |
| Lemma 10 | phases against cylinder intersections | `phase_bound` | `Phase.lean` |
| Lemma 11 | every label on a dense cylinder intersection | `tcylinder_full` | `Phase.lean` |
| Lemma 12 | diagonal matrices | `diagonal_bound` | `Rectangle.lean` |
| Theorem 13 | engine | `tengine` | `TEngine.lean` |
| Lemma 14 + Theorem 13 | local wires | `tlocal_core` | `TRestrict.lean` |

Output of `#print axioms` at the end of `Headline.lean`, `PaperForm.lean`, `S3Circuit.lean`,
`Field4.lean` and `Range.lean`:

```
'DepthThree.wires_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.lower_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.piBit_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.piBit_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.piBit_upper_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.lower_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.lower_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.piBit_lower_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.prop4' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.prop4_ceil' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.prop4_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The Lemma 5 and Remark (d) theorems print the same three axioms or a subset of them.

There is no `sorry`, no added axiom and no `native_decide`.

**Differences from the paper.** The threshold `n₀ = 2^((6d+40)^2) + 4⌈log₂ m⌉` of
`lower_exact` and `lower_sharp` is not optimized. The older `lower_general` and `piBit_lower`
have the weaker exponent `16·√(log₂ n)` and use `b = ⌊√(2⌈log₂ n⌉)⌋ + 1`. The bound with `P(b)`
for fixed `n` is `wires_lower`, with `b` free. Group identities are checked by evaluation in
`Equiv.Perm (Fin 4)`; `F_4` appears only in `Field4.lean`, by explicit tables. The formal
circuit of Proposition 4 splits the positions into `β` blocks `⌊j/β⌋` (some possibly empty), so
its count has `β` where the paper's proof has `σ`; this is the bound as stated in Proposition 4.

**Correction to the paper (Remark (d)).** The paper said that for `m = 6`, `d = 1` the bound
`n^2/(2404·P(b)^2)` exceeds `n` "only from `n = 2^98` on". Checked in Lean (`remark_d_one`):
at `n = 2^k` it exceeds `n` exactly for `k = 98` and `k ≥ 103`, not for `99 ≤ k ≤ 102`. For
`d = 2` the hypotheses hold exactly for `k = 60` and `k ≥ 64` and the bound exceeds `n` exactly
for `108 ≤ k ≤ 112` and `k ≥ 114`; for `d = 3` exactly for `k ≥ 67` and for `k = 112`,
`k ≥ 118`. The "first" exponents 56, 98, 60, 108, 67, 112 were right. Remark (d) in
`Paper.typ` has been corrected accordingly.

**Not formalized.** Proposition 16 (prime power moduli; it uses the degree argument of the
companion's Proposition 18) and the quoted facts about groups of order at most 24. The claimed
bound for the group of order 648 mentioned in Section 7 is neither proved nor used.

## Models

`GCircuit m Ω` (`Model.lean`): a circuit of depth at most three over `ZMod m` with input wires
carrying functions `Ω → ZMod m`; `Γ.Local d` (`Local.lean`): every input wire depends on at
most `d` positions; `Γ.out`, `Γ.wires`. `S4 = Equiv.Perm (Fin 4)`, `piBit g = decide ((g 0).val % 2 = 1)`,
`V4` the explicit Klein four-group (`S4Word.lean`). A circuit computes `f` of the product when
`Γ.out w = f (List.ofFn w).prod` for all `w : Fin n → S4`.

## Files

- `Model.lean`, `Local.lean`, `Rectangle.lean`, `OneS4Upper.lean`: copied unchanged from
  `../depth-three-wires` (each says so in its first line).
- `Phase.lean`: Lemmas 10 and 11.
- `TEngine.lean`: Theorem 13 (adapted from the companion's `Engine.lean`).
- `TRestrict.lean`: Lemma 14 (adapted from the companion's `Kinds.lean`, `Core.lean`, `Restrict.lean`).
- `S4Word.lean`, `TWord.lean`: Section 3.
- `Lower.lean`, `Headline.lean`: Section 5 and the headlines.
- `PaperForm.lean`: Theorem 1 with the gate counts, Theorem 2 with `b = ⌈√(2 log₂ n)⌉` and with
  the constant `2√2·log₂ 6`.
- `Field4.lean`: Lemma 5.
- `Range.lean`: the numbers of Remark (d).
- `S3Upper.lean`, `S3Circuit.lean`: Proposition 4 (the image in `S3`, the expansion of Section 6,
  the circuit and its wire count).
- `Check.py`: finite checks (Lemma 5, the circuit of Theorem 1 for `n ≤ 11`, the circuit of
  Proposition 4, the numbers of Remark (d)). Run with `python Check.py`.

## Build

In a checkout that has the shared Lean 4.36 packages:

```sh
lake --packages=../.lake/v436/local.json build
```

Elsewhere: `lake exe cache get` then `lake build` (Lean 4.36.0).

The paper is compiled with Typst: `typst compile Paper.typ Paper.pdf`.
