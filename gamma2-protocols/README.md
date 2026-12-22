# Leaves of γ₂ protocols: a weighted inequality, two-round protocols and a hard monotone game

Paper: `Paper.typ` / `Paper.pdf`. Lean 4 / Mathlib formalization: the `.lean` files in this
directory, all in the namespace `Gamma2Protocols`. Finite checks: `Check.py` (standard library
only, about three seconds; not part of any proof).

## Results

Setting: the γ₂ protocols of Dvořák, Loff and Sherif (arXiv:2409.04592; STACS 2026): protocol
trees whose nodes carry vectors, split orthogonally by the speaker and copied by the listener,
with leaf matrices `M_ℓ(x,y) = ⟨α_ℓ(x), β_ℓ(y)⟩`. `Γ₂L` and `Γ₂D` are the least number of leaves
and the least depth. Logarithms are base two.

- **Theorem 1.** For any real leaf weights, `γ₂(Σ_ℓ c_ℓ M_ℓ)² ≤ Σ_ℓ c_ℓ²`.
- **Theorem 2.** For a Boolean function with sign matrix `S` and `g = γ₂(S)`:
  `g² ≤ Γ₂L ≤ 2(1+⌈g²⌉)` and `2 log g ≤ Γ₂D ≤ 1+⌈log(1+⌈g²⌉)⌉`, the upper bounds by a two-round
  protocol (Alice one of `1+⌈g²⌉` messages, Bob one bit).
- **Corollary 1.** Inner product on `n` bits: `Γ₂L ≥ 2^n`, `n ≤ Γ₂D ≤ n+2`. Equality: at most 20
  leaves and depth 5. In general `Γ₂L ≤ 2(1 + rank S)`.
- **Theorem 3.** For a total relation with `q` outputs encoded in `b` bits and signed partition
  price `P` (least total γ₂ norm of matrices summing to `J` and vanishing where their label is
  illegal): `P²/q ≤ Γ₂L ≤ 2^b(1+⌈P²⌉)`, two-round upper bound; for relations depending on `x+y`
  over `F_2^n`, `P` is a minimum of total Walsh ℓ₁ norms and `Γ₂L ≥ P²`.
- **Theorem 4.** For `d ≥ 256`, `t = ⌊d/256⌋` and a suitable (nonuniform) linear code
  `F_2^d → (F_2^2)^m` with `64d ≤ m < 128d`, finding a coordinate where two codewords agree needs
  `16·9^t` leaves, even when each leaf may certify agreement in a coordinate of its own (depth `4 + 2t log 3`); so does the monotone Karchmer–Wigderson game of every
  monotone function separating the one-hot encodings (depth `Ω(m)` on `4m` bits), while the
  ordinary Karchmer–Wigderson game on the same inputs can be solved with `2 + ⌈log 4m⌉` bits.

Scope: γ₂ protocols are a relaxation of deterministic protocols; nothing here bears on the
log-rank conjecture or on ordinary communication. The code of Theorem 4 comes from a union bound
and is not explicit; the constants are crude.

## Lean formalization

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Theorem 1, (4.1) | The induction and the root statement. | `VTree.weighted_fact`, `VTree.theorem1` | `Tree.lean` |
| Lemmas 3, 4 | Conservation; energy identity (3.1). | `VTree.lsum_eq`, `VTree.energy_eq` | `Tree.lean` |
| Theorem 2 (lower bound) | `S` factors with bounds 1 and the number of leaves. | `VTree.sign_fact` | `Tree.lean` |
| Lemma 6, Corollary 1(a) | `γ₂` of the Hadamard matrix; `Γ₂L(IP_n) ≥ 2^n`. | `hadamard_fact`, `ip_leaves` | `Hadamard.lean` |
| Lemma 7 | The simplex. | `simplex_ip`, `simplex_self`, `simplex_ne`, `simplex_sum` | `TwoRound.lean` |
| Theorem 2 (upper bound) | The splits and the leaf entries; unit vectors from a factorization. | `alice_sum`, `alice_orth`, `bob_sum`, `bob_orth`, `leaf_entry`, `leaf_entry_sign`, `leaf_entry_pm`, `lam_sq_le`, `Fact.balance`, `unit_vectors` | `TwoRound.lean` |
| Lemma 8 | (6.1), positivity, zero sum. | `variance_eq`, `quad_le`, `completion_psd`, `zsum_zero` | `Completion.lean` |
| Theorem 3 (upper bound) | Bob's family and the leaf entries. | `bob_family_gram`, `bob_family_sum`, `alice_family_orth`, `alice_family_sum`, `family_leaf`, `family_leaf_value` | `Completion.lean` |
| Lemma 5 | (3.3) and the XOR factorization. | `wc_proj`, `parseval_wc`, `proj_bound`, `proj_xor`, `xor_fact` | `XorBound.lean` |
| Lemma 10 | Uniqueness of short descriptions; (7.2). | `desc_unique`, `core_prod`, `dual_bound` | `Agreement.lean` |
| Theorem 4(a) | Price bound `Σ A(W) ≥ 4·3^t`; `L ≥ 16·9^t` (conditional on the stack condition). | `agreement_price`, `VTree.agreement_leaves` | `Agreement.lean`, `XorBound.lean` |
| Corollary 1(b) | `A(1 − 2·1[z=0]) = 3 − 4/2^n`. | `wnorm_eq_sign` | `Walsh.lean` |

`Axioms.lean` prints the axioms of the main theorems: all use only `propext`, `Classical.choice`
and `Quot.sound`; there is no `sorry`, no added axiom and no `native_decide`.

Not formalized: Lemma 1 (existence of the minimum and the norm properties of γ₂) and the
existence of the minimum defining `P`; Lemma 2 (multi-way nodes) and the assembly of the two-round
protocols as trees; the square root of the positive semidefinite matrix in Theorem 3 (a
hypothesis); the grouping step of Theorem 3(a) and the minimum formula of Theorem 3(b) (its two
inequalities are formalized); the bound `γ₂(S)² ≤ rank S` of Corollary 1(c) (cited); Lemma 9 (the
random code); Theorem 4(b), (c); the logarithmic depth consequences. These proofs are given in full
in the paper.

## Building

```
lake build
```

with the Lean toolchain of `lean-toolchain` and the Mathlib revision pinned in `lakefile.toml`.
The paper compiles with Typst: `typst compile Paper.typ`.
