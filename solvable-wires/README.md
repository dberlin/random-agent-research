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
| Theorem 1 | depth three over `Z_6`, 1-local, `n^2 + 3n` wires compute `B(w_1⋯w_n)` | `piBit_upper` | `OneS4Upper.lean` |
| Theorem 2 | every `m ≥ 2`, `d`, every `f` not constant on a coset of `V4`: at least `c·n^2 / 2^(16·√log₂ n)` wires for `n ≥ n₀` | `lower_general` | `Headline.lean` |
| Corollary 3 (lower half) | the same for `B`, `m = 6`, `d = 1` | `piBit_lower` | `Headline.lean` |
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

Output of `#print axioms` at the end of `Headline.lean`:

```
'DepthThree.wires_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.lower_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.piBit_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'DepthThree.piBit_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorry`, no added axiom and no `native_decide`.

**Differences from the paper.** `lower_general` and `piBit_lower` have the exponent
`16·√(log₂ n)`, not the constant `2√2·log₂ 6 = 7.31…` of Theorem 2; they use
`b = ⌊√(2⌈log₂ n⌉)⌋ + 1` and the threshold `n₀ = 2^((6d+40)^2) + 4⌈log₂ m⌉`, which is not
optimized. The bound with `P(b)` is `wires_lower`, with `b` free. The field `F_4` does not
occur in Lean; group identities are checked by evaluation in `Equiv.Perm (Fin 4)`.

**Not formalized.** Proposition 4 (all properties of a product in `S3` at depth three over
`Z_6` with `O(n^1.5)` wires; proved in full in the paper, checked by `Check.py` for `n ≤ 4`),
Lemma 5 (the semilinear description of `S4`; checked by `Check.py`), Proposition 16 (prime
power moduli), the asymptotic constant `7.31…`, the effective-range numbers of Remark (d)
(computed by `Check.py`), and the quoted facts about groups of order at most 24. The claimed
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
- `Check.py`: finite checks (Lemma 5, the circuit of Theorem 1 for `n ≤ 11`, the circuit of
  Proposition 4, the numbers of Remark (d)). Run with `python Check.py`.

## Build

In a checkout that has the shared Lean 4.36 packages:

```sh
lake --packages=../.lake/v436/local.json build
```

Elsewhere: `lake exe cache get` then `lake build` (Lean 4.36.0).

The paper is compiled with Typst: `typst compile Paper.typ Paper.pdf`.
