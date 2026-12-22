# Walsh norms of reciprocals on the binary cube: a dual bound and the critical profile

Paper: `Paper.typ` / `Paper.pdf`. Lean 4 / Mathlib formalization: the `.lean` files in this
directory, all in the namespace `WalshInverseNorm`. Finite checks: `Check.py` (standard library
only, about five seconds; apart from two exact computations named below, not part of any proof).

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
  `M_n(1/2 − ε) ≤ 24 D exp(24 ε n / log(1/ε))` for `0 < ε ≤ 1/64`, `n ≥ 16`. Since `φ ≥ 1/2`,
  Theorem 1 says nothing for `δ ≤ 1/3`.
- **Theorem 1′ (improved dual bound).** With `Ψ(λ) = sup_{t≥1} ((t^{1−λ} − t^λ)/(1+t))²`:
  if `(1−δ)Ψ(λ) < δ` then `M_n(δ) ≤ 2^{λn}/(δ − (1−δ)Ψ(λ))`. `Ψ < φ`, `Ψ` decreases strictly
  from `1` to `0` on `(0, 1/2)`, so the bound applies at every floor; `Ψ(1/6) = 1/4` (equality at
  `t = 9 + 4√5`, via `u⁶ − 2u⁵ + 2u + 1 = (u² − u − 1)²(u² + 1)`) and `Ψ(1/4) = 1/8`, giving
  `M_n(δ) ≤ 2^{n/6}/(δ − (1−δ)/4)` for `δ > 1/5` and `2^{n/4}·8/(9δ−1)` for `δ > 1/9`. Near
  `1/2` there is no first-order gain (both `1−φ` and `1−Ψ` are `2λ ln(1/λ)(1+o(1))`). The key
  inequality behind it is sharp up to discreteness in its abstract form (trees, Remark 4.6).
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
- **Theorem 8 (exponents below one half).** For fixed `δ < 1/2`,
  `E_q(δ) ≤ liminf n⁻¹ log M_n(δ) ≤ limsup n⁻¹ log M_n(δ) ≤ λ*(δ)`, where `E_q` is an explicit
  variational quantity (a lifting lemma applied to random linear maps) and
  `λ*(δ) = inf{λ : (1−δ)Ψ(λ) < δ}`. In floating-point evaluation `E_q/λ*` lies in
  `[0.935, 0.975]` for `0.01 ≤ δ ≤ 0.49`, e.g. `λ*(0.4) ≈ 0.03978`, `λ*(1/5) = 1/6`,
  `λ*(0.01) ≈ 0.42459`.
- **Theorem 9 (window constant).** For `M_n` the constant in the exponent is `2` in the iterated
  limit: the liminf and the limsup as `n → ∞` of `(ℓ/(εn)) ln M_n(1/2 − ε)` both tend to `2` as
  `ε → 0`, `ℓ = log(1/ε)`; for `I_n` the constant is at least `4/3` along the floors
  `1/2 − ε_b`, `ε_b = 1/(2^{b/2+1} − 2)`, at least `2/3` in general, and at most `2`.
- **Proposition 10 (floor one half, every `n`).**
  `M_n(1/2) ≤ max(2, (2K + 2^{1+w/2})/(1 − 2^{n−Kw}))` for `K ≥ 1`, `w ≥ 2`, `Kw > n`;
  `M_1(1/2) = 2`; `I_n(1/2) = 1, 7/4, 7/4, 9/4` for `n = 1..4` (exhaustive exact computation).
  Best-found values `M_n(1/2) ≥ 5/2, 11/4, 38/13` for `n = 2, 3, 4` (only `n = 1` is proved
  optimal). Reed–Solomon certificates (exact rationals): `I_n(1/2) ≥ 4.9825, 17.0705` for
  `n = 64, 256`, and `M_n(1/2) ≥ 3.4726, 8.5334, 24.4918` for `n = 16, 64, 256`.
- **Proposition 11 (exact formula).** For `g = δ + ((1−δ)/m)·#{i : z_i = 0}` on `(F_2^b)^m`:
  `A(1/g) = ∫₀^∞ e^{−τδ}(2(1−1/B) − (1−2/B)e^{−τ(1−δ)/m})^m dτ`, `B = 2^b`.
- **Proposition 12 (rank, continued).** `A(f g_X) ≤ ‖Y‖_tr/|X| ≤ γ₂(Y) ≤ √r` (the last step is
  Linial–Mendelson–Schechtman–Shraibman); the family `X = F_2^k × S`, `f = (−1)^{a·b}` has
  `A(f g_X) = |S| = √r` and `A(f) = 2^k = √r/α`; and if `g_X > 1/2` and `r = 1` then `±f` is a
  character. At the floor `1/3` the latter fails: for the Sidon set `{0,3,4,6,8,9}` in `F_2^4`
  the 32 non-character signings give `A(f) = 3.5`, the 32 character restrictions give `1`.
- **Remark.** At the floor `1/2` an entropy argument gives `L(log L − 5) ≤ 2n` for every
  admissible `g`; Theorem 1 does not imply it (its best constant at `1/2` is `e`, against `2`), and
  Theorem 4 supersedes both asymptotically.

Known: the constant `1/(2δ−1)` above one half, the threshold `1/2` and sharpness over real
positive-definite witnesses (Nikolski 1999); uniform control above `1/2` for Fourier algebras of
compact abelian groups and measure algebras of locally compact abelian groups, and failure at
`1/2` (Ohrysko 2026); `γ₂ ≤ √rank` for sign matrices (Linial–Mendelson–Schechtman–Shraibman
2007). The other statements we did not find in the literature.

Scope: the constructions are probabilistic (nonuniform), with polynomially many affine pieces
for the sets; `n_0`, `κ_s` and the constants of Theorem 6 are not evaluated; convergence in
Theorem 4 is slow; Theorems 8 and 9 are asymptotic only (`liminf`/`limsup`; existence of the
limit is not shown). Open: explicit constructions; explicit `n_0` and `κ_s`; the exact growth
rate for fixed `δ < 1/2` (the gap of 2.5–6.5% between `E_q` and `λ*` for `M_n`, and the
exponent of `I_n`); other groups; complex `g`. Proposition 7 is exponentially lossy below `1/2`
(take `f = 1`); it is not a statement, or a counterexample, about rank versus Fourier support.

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
| Section 4.1 | Charge budget, Hölder step, pairing *(abstract form)*; `dual_abstract` is proved through them. | `charge_budget`, `sigma_lower_phi`, `dual_of_sigma` | `DualBound.lean` |
| Lemmas 4.2, 4.3, Theorem 1′ | Pointwise estimate; key inequality `Σ ≥ −Ψ` *(abstract form)*; improved dual bound *(abstract form)* and on the cube, for any `Ψ ≥ 0` with `(t^{1−λ} − t^λ)² ≤ Ψ(1+t)²` on `t ≥ 1`. | `psi_pointwise`, `sigma_lower_psi`, `dual_abstract_psi`, `wnorm_inv_dual_psi` | `DualBound.lean` |
| Lemma 4.4(e), Theorem 1′ | `Ψ(1/6) = 1/4` (identity, bound, equality at `9 + 4√5`), `Ψ(1/4) ≤ 1/8`; the bounds for `δ > 1/5` and `δ > 1/9`. | `sixth_identity`, `psi_sixth`, `psi_sixth_attained`, `wnorm_inv_sixth`, `quarter_identity`, `psi_quarter`, `wnorm_inv_quarter_psi` | `DualBound.lean` |
| (8.2), (8.3); Prop. 4.1 Steps 1–2 | Pointwise inequality and quadratic bound *(abstract form)*; the case `δ = 1/2` *(abstract form)*. | `endpoint_quadratic`, `endpoint_half` | `Endpoint.lean` |
| Section 8.1 | Level recursion *(abstract form)*; crossing count and sum (8.4) *(abstract form)*. | `level_recursion`, `crossing_count`, `crossing_sum` | `Profile.lean` |
| Proposition 10(a) | Crossing count and sum with constant one (`⌈y/w⌉ ≤ 2^{y/2}`); closing algebra *(abstract form)*. | `crossing_count_one`, `crossing_sum_one`, `half_level_final` | `Profile.lean` |
| (8.12) | The finite pairing identity. | `pairing_identity`, `pairing_identity_fun` | `Profile.lean` |
| Lemma 6.1 | Summation *(abstract form)*, collision sum, final algebra. | `series_lower`, `collision_sum`, `collision_le`, `above_algebra` | `Above.lean` |
| Lemma 5.2(a), Lemma 3.1(e), (9.1) | Uniqueness of short descriptions; functionals on descriptions. | `desc_unique`, `dualF_const`, `dualF_abs_le`, `dualF_pull` | `Dual.lean` |
| Lemma 9.1, Theorem 6 | Product-weight inequality; Theorem 6 on the tag-zero slice. | `core_prod`, `sub_dual_bound`, `signed_weights` | `Dual.lean` |
| Lemma 7.1 | Ratio bounds for the shell recurrence. | `shell_ratio` | `Shell.lean` |
| Lemma 7.2 and consequence | Shell transitions, the shell functional, the tapered bound, the window lower bound on the tag-zero slice (conditional on the stack condition and on the bounds of Lemma 7.1 and `3 ≤ t ≤ m`; `shell_ratio` and `window_lower_core` are not chained). | `core_shell_tag`, `core_shell_none`, `shell_tags`, `shell_functional`, `shell_lower`, `shell_taper`, `window_lower_core` | `Shell.lean` |

`Axioms.lean` prints the axioms of all 72 listed theorems: each uses only `propext`,
`Classical.choice` and `Quot.sound`; there is no `sorry`, no added axiom and no `native_decide`.

Not formalized: all limits and asymptotic estimates (the Riemann sums, the parameter choices of
Sections 6–8, Corollary 2(a) as a limit, Corollary 2(d)); Steps 3–5 of Proposition 4.1; the
probabilistic existence of the maps (union bounds, Hoeffding, the moment-generating bound, the
sampled-word count, the remainder moment bound); the collision estimate and the law of `Ĥ^j`; the
geometry of tagged masks; the facts about the flat symbol set and the Hamming ball (checked in
`Check.py`); the reduction to the tag-zero slice; Remark 9.2; Proposition 7; the quoted results of
Nikolski, Ohrysko and Linial–Mendelson–Schechtman–Shraibman. Of the newer results: `Ψ` as a
supremum and its properties other than `Ψ(1/6) = 1/4` and `Ψ(1/4) ≤ 1/8`; the tree configurations
(Remark 4.6); the level setup of Proposition 10(a) (it repeats Section 8.1) and Proposition 10(b),
Remark 8.1 (exact computations in `Check.py`; the exhaustive computation of `I_n(1/2)`, `n ≤ 4`,
and the exact Reed–Solomon certificate values are the two places where the script is part of a
proof); Proposition 11; all of Section 11 (lifting lemma, ratio lemma, random maps, Theorems 8
and 9, the Reed–Solomon certificates); Proposition 12 and Remarks 10.1, 10.2. These proofs are
given in full in the paper.

## Building

```
lake build
python -I Check.py
```

with the Lean toolchain of `lean-toolchain` and the Mathlib revision pinned in `lakefile.toml`.
The paper compiles with Typst: `typst compile Paper.typ`.
