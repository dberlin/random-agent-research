# Walsh norms of reciprocals on the binary cube: a dual bound and the critical profile

Paper: `Paper.typ` / `Paper.pdf`. Lean 4 / Mathlib formalization: the `.lean` files in this
directory, all in the namespace `WalshInverseNorm`. Finite checks: `Check.py` (standard library
only, about two seconds; not part of any proof).

## Results

Setting: `G_n = F_2^n` with uniform averaging, Walsh coefficients `ĝ(a) = E_x g(x)(-1)^{a·x}`,
`A(g) = Σ_a |ĝ(a)|`. For nonempty `X`, `g_X(z) = |X ∩ (X+z)|/|X|` has `ĝ_X = 1̂_X²/α ≥ 0` and
`A(g_X) = 1`. For a floor `0 < δ < 1`, `M_n(δ)` is the largest `A(1/g)` over real `g ≥ δ` with
`A(g) ≤ 1`, `I_n(δ)` the largest `A(1/g_X)` over `g_X ≥ δ`, and `I_{n,P}(δ)` the same over sets
that are disjoint unions of at most `P` affine subspaces. Logarithms are base two and
`D = n / log n`.

- **Theorem 1 (dual bound).** For `0 < λ < 1/2`, `φ = (1−2λ)^{1−2λ}(2λ)^{2λ}` and
  `δ > (1−δ)φ`: `M_n(δ) ≤ 2^{λn}/(δ − (1−δ)φ)`. Consequences: `1/(2δ−1)` above one half (known);
  `8n/(3 ln(n/2))` for `δ ≥ 1/2`, `n ≥ 16`; `2^{n/4}·2/(3δ−1)` for `δ > 1/3`; and
  `M_n(1/2 − ε) ≤ 24 D exp(24 ε n / log(1/ε))` for `0 < ε ≤ 1/64`, `n ≥ 16`.
- **Theorem 3 (above one half).** For `δ = 1/2 + s`, `I_{n,4n³}`, `I_n` and `M_n` all lie
  within absolute factors of `min(D, 1/(2s))` for large `n`; they are `(1+o(1))/(2s)` when
  `sD → ∞`; and for fixed `s`, `I_n ≥ 1/(2s) − exp(−κ_s √n)`. So indicator autocorrelations
  attain Nikolski's constant `1/(2δ−1)` in the limit.
- **Theorem 4 (critical profile).** At `δ = 1/2 + c/D`, uniformly for bounded `c`,
  `M_n`, `I_n` and `I_{n,8n³}` are `(Φ(c) + o(1)) D` with `Φ(c) = (1 − e^{−2c})/(2c)`, `Φ(0) = 1`.
  In particular `M_n(1/2)` and `I_n(1/2)` are `(1 + o(1)) n / log₂ n`.
- **Theorem 5 (window below one half).** For `n ≥ n_0` and `0 < ε ≤ 1/64`, with
  `ℓ = log(1/ε)`: `c_0 D exp(c_0 ε n/ℓ) ≤ I_{n,32n³}(1/2−ε) ≤ I_n ≤ M_n ≤ 24 D exp(24 ε n/ℓ)`,
  `c_0 = 1/4096`. Hence `2^{Θ_δ(n)}` for fixed `δ < 1/2`.
- **Theorem 6 (signed piece weights).** For fixed `δ < 1/2` there is a set with `g_X ≥ δ` and a
  fixed partition into `O_δ(n)` affine pieces `D_j` such that every real family `W_j` with
  `Σ_j W_j = 1` and `supp W_j ⊆ D_j + X` has `Σ_j A(W_j) ≥ 2^{Ω_δ(n)}`.
- **Proposition 7.** For a sign `f` and `r = rank (f(x+y))_{x,y∈X}`:
  `A(f g_X) ≤ √r` and `A(f) ≤ √r · A(1/g_X)`.
- **Remark.** At the floor `1/2` an entropy argument gives `L(log L − 5) ≤ 2n` for every
  admissible `g`; Theorem 1 does not imply it (its best constant at `1/2` is `e`, against `2`), and
  Theorem 4 supersedes both asymptotically.

Known: the constant `1/(2δ−1)` above one half, the threshold `1/2` and sharpness over real
positive-definite witnesses (Nikolski 1999); uniform control above `1/2` for Fourier algebras of
compact abelian groups and measure algebras of locally compact abelian groups, and failure at
`1/2` (Ohrysko 2026). The other statements we did not find in the literature.

Scope: the constructions are probabilistic (nonuniform), with polynomially many affine pieces;
`n_0`, `κ_s` and the constants of Theorem 6 are not evaluated; convergence in Theorem 4 is slow.
Open: explicit constructions; explicit `n_0` and `κ_s`; the exponent constant for fixed
`δ < 1/2`; other groups; complex `g`. Proposition 7 is exponentially lossy below `1/2` (take
`f = 1`); it is not a statement, or a counterexample, about rank versus Fourier support.

## Lean formalization

Entries marked *(abstract form)* are stated over an arbitrary finite index type or for abstract
sequences rather than for the objects of the paper.

| Paper | Statement | Lean theorem | File |
|---|---|---|---|
| Lemma 3.1 | Orthogonality, inversion, product formula, `A(hk) ≤ A(h)A(k)`, `\|h\| ≤ A(h)`, composition with a linear map, Parseval, `A(h)² ≤ Σ h²`. | `sum_chi`, `inversion`, `wc_mul`, `wnorm_mul_le`, `abs_le_wnorm`, `wnorm_chi_sum`, `wnorm_comp_le`, `parseval`, `wnorm_sq_le` | `Walsh.lean` |
| Lemma 3.2 | `ĝ_X = 1̂_X²/α ≥ 0`, mean `α`, `A(g_X) = g_X(0) = 1`. | `wc_corr`, `ac_eq_card`, `wc_ac`, `wc_ac_nonneg`, `wc_ac_zero`, `wnorm_ac` | `Autocorr.lean` |
| Lemma 3.4 | `A(1/g) ≤ 1/(2ĝ(0) − A(g))`; `≤ 1/(2δ−1)`; elementary bound `2^{d/2}/δ`. | `wnorm_inv_le`, `wnorm_inv_le_of_floor`, `wnorm_inv_le_sqrt` | `Neumann.lean` |
| Lemma 3.3 | `δv + (1−δ)Sv = e_0`, `S` PSD, column sums `(A(g)−δ)/(1−δ)`. | `resolvent_identity`, `Smat_psd`, `Smat_colsum` | `Endpoint.lean` |
| Theorem 1 | Hölder, two-point maximum, termwise identity; the dual bound *(abstract form)* and on the cube. | `holder_two`, `two_point_max`, `rpow_split`, `dual_abstract`, `wnorm_inv_dual` | `DualBound.lean` |
| Corollary 2(b),(c) | `λ = 1/n` arithmetic and `8d/(3 ln(d/2))`; `λ = 1/4`. | `dual_half_arith`, `wnorm_inv_le_half_floor`, `wnorm_inv_quarter` | `DualBound.lean` |
| (8.2), (8.3); Prop. 4.1 Steps 1–2 | Pointwise inequality and quadratic bound *(abstract form)*; the case `δ = 1/2` *(abstract form)*. | `endpoint_quadratic`, `endpoint_half` | `Endpoint.lean` |
| Section 8.1 | Level recursion *(abstract form)*; crossing count and sum (8.4) *(abstract form)*. | `level_recursion`, `crossing_count`, `crossing_sum` | `Profile.lean` |
| (8.12) | The finite pairing identity. | `pairing_identity`, `pairing_identity_fun` | `Profile.lean` |
| Lemma 6.1 | Summation *(abstract form)*, collision sum, final algebra. | `series_lower`, `collision_sum`, `collision_le`, `above_algebra` | `Above.lean` |
| Lemma 5.2(a), Lemma 3.1(e), (9.1) | Uniqueness of short descriptions; functionals on descriptions. | `desc_unique`, `dualF_const`, `dualF_abs_le`, `dualF_pull` | `Dual.lean` |
| Lemma 9.1, Theorem 6 | Product-weight inequality; Theorem 6 on the tag-zero slice. | `core_prod`, `sub_dual_bound`, `signed_weights` | `Dual.lean` |
| Lemma 7.1 | Ratio bounds for the shell recurrence. | `shell_ratio` | `Shell.lean` |
| Lemma 7.2 and consequence | Shell transitions, the shell functional, the tapered bound, the window lower bound on the tag-zero slice (conditional on the stack condition and on the bounds of Lemma 7.1 and `3 ≤ t ≤ m`; `shell_ratio` and `window_lower_core` are not chained). | `core_shell_tag`, `core_shell_none`, `shell_tags`, `shell_functional`, `shell_lower`, `shell_taper`, `window_lower_core` | `Shell.lean` |

`Axioms.lean` prints the axioms of all 55 listed theorems: each uses only `propext`,
`Classical.choice` and `Quot.sound`; there is no `sorry`, no added axiom and no `native_decide`.

Not formalized: all limits and asymptotic estimates (the Riemann sums, the parameter choices of
Sections 6–8, Corollary 2(a) as a limit, Corollary 2(d)); Steps 3–5 of Proposition 4.1; the
probabilistic existence of the maps (union bounds, Hoeffding, the moment-generating bound, the
sampled-word count, the remainder moment bound); the collision estimate and the law of `Ĥ^j`; the
geometry of tagged masks; the facts about the flat symbol set and the Hamming ball (checked in
`Check.py`); the reduction to the tag-zero slice; Remark 9.2; Proposition 7; the quoted results of
Nikolski and Ohrysko. These proofs are given in full in the paper.

## Building

```
lake build
```

with the Lean toolchain of `lean-toolchain` and the Mathlib revision pinned in `lakefile.toml`.
The paper compiles with Typst: `typst compile Paper.typ`.
