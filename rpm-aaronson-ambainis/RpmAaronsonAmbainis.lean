module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Formal Verification for Random Permutation Model Aaronson–Ambainis

This file formalizes the core algebraic, combinatorial, spectral, and analytic
identities underlying the Aaronson–Ambainis simulation in the Random Permutation
Model (RPM) and on the Boolean slice:
1. Exact subscript-decoupling identity for involutions on `S_n`.
2. Forward and inverse disagreement bijections justifying combined BBBV weights.
3. Exact sign-representation cancellation for 50/50 mixed involutions.
4. Exact `k = 1, 2` character ratio bounds on `S_n`.
5. Expander mixing threshold and good-event probability lower bound (`≥ p / 8`).
6. Boundary-integral `n`-cancellation on `S_n` and the Boolean slice.
7. Greedy optional-stopping query budget evaluation (`O(T^6 k^2 / ε^6)`).
8. Boolean slice hypergeometric Chernoff split bound.
-/

namespace RpmAaronsonAmbainis

/-! ### 1. Exact Subscript-Decoupling Identity on `S_n` -/

/-- For any permutation `π` and involution `ι` (`ι * ι = 1`), applying `(π * ι)⁻¹`
to `π i` recovers `ι i`, decoupling the query subscript from `π`. -/
theorem involution_subscript_decoupling {α : Type*} (π ι : Equiv.Perm α)
    (hι : ι * ι = 1) (i : α) :
    ι i = (π * ι)⁻¹ (π i) := by
  have hι_inv : ι⁻¹ = ι := inv_eq_of_mul_eq_one_left hι
  have hπ : π⁻¹ (π i) = i := by
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  rw [mul_inv_rev, Equiv.Perm.mul_apply, hι_inv, hπ]

/-! ### 2. Forward + Inverse Disagreement Bijection -/

/-- Inverse disagreement at output `y` is equivalent to forward disagreement at `π⁻¹ y`. -/
theorem perm_inv_disagree_iff {α : Type*} (π σ : Equiv.Perm α) (y : α) :
    π⁻¹ y ≠ σ⁻¹ y ↔ π (π⁻¹ y) ≠ σ (π⁻¹ y) := by
  have hπ : π (π⁻¹ y) = y := by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  rw [hπ]
  constructor
  · intro h h_eq
    apply h
    have h1 := congrArg (fun x => σ⁻¹ x) h_eq
    have hσ : σ⁻¹ (σ (π⁻¹ y)) = π⁻¹ y := by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [hσ] at h1
    exact h1.symm
  · intro h h_eq
    apply h
    rw [h_eq, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- Forward disagreement at input `i` is equivalent to inverse disagreement at `π i`. -/
theorem perm_fwd_disagree_iff {α : Type*} (π σ : Equiv.Perm α) (i : α) :
    π i ≠ σ i ↔ π⁻¹ (π i) ≠ σ⁻¹ (π i) := by
  have hπ : π⁻¹ (π i) = i := by
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  rw [hπ]
  constructor
  · intro h h_eq
    apply h
    have h1 := congrArg (fun x => σ x) h_eq
    have hσ : σ (σ⁻¹ (π i)) = π i := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hσ] at h1
    exact h1.symm
  · intro h h_eq
    apply h
    rw [h_eq, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

/-! ### 3. 50/50 Mixed Involution Sign Cancellation -/

/-- Mixing involutions of parity `m` and `m + 1` with equal weight cancels the
sign representation `sgn` identically. -/
theorem mixed_involution_sign_zero (m : ℕ) :
    ((-1 : ℝ) ^ m + (-1 : ℝ) ^ (m + 1)) / 2 = 0 := by
  rw [pow_succ]
  ring

/-! ### 4. Exact `k = 1, 2` Character Ratios -/

/-- Exact magnitude of the `k = 1` character ratio on `S_n` for `n ≥ 4`. -/
theorem char_ratio_k1 {n : ℝ} (hn : 4 ≤ n) :
    |(-1 : ℝ) / (n - 1)| = 1 / (n - 1) := by
  have hpos : 0 < n - 1 := by linarith
  rw [abs_div, abs_neg, abs_one, abs_of_pos hpos]

/-- Exact magnitude of the `k = 2` character ratio on `S_n` for `n ≥ 4`. -/
theorem char_ratio_k2 {n : ℝ} (hn : 4 ≤ n) :
    |(n / 2 : ℝ) / (n * (n - 3) / 2)| = 1 / (n - 3) := by
  have hn_pos : 0 < n := by linarith
  have h3_pos : 0 < n - 3 := by linarith
  have h_eq : (n / 2 : ℝ) / (n * (n - 3) / 2) = 1 / (n - 3) := by
    field_simp
  rw [h_eq, abs_of_pos (by positivity)]

/-- Monotonicity between the `k = 1` and `k = 2` character ratio magnitudes for `n ≥ 4`. -/
theorem char_ratio_k1_le_k2 {n : ℝ} (hn : 4 ≤ n) :
    1 / (n - 1 : ℝ) ≤ 1 / (n - 3 : ℝ) := by
  have h3_pos : 0 < n - 3 := by linarith
  have hle : n - 3 ≤ n - 1 := by linarith
  exact one_div_le_one_div_of_le h3_pos hle

/-! ### 5. Expander Mixing Threshold & Good-Event Lower Bound -/

/-- Markov term identity: with `a = 32 * L * ξ / τ`, we have `4 * L * ξ / a = τ / 8`. -/
theorem expander_markov_term_eq {L ξ τ : ℝ} (hL : 0 < L) (hξ : 0 < ξ) (hτ : 0 < τ) :
    let a := 32 * L * ξ / τ
    4 * L * ξ / a = τ / 8 := by
  intro a
  dsimp [a]
  field_simp
  ring

/-- Spectral error term bound under the expander mixing threshold `p ≥ 16 λ^2 n L / τ`. -/
theorem expander_mixing_sqrt_term_le {L ξ τ p lam n : ℝ}
    (hL : 0 < L) (hξ : 0 < ξ) (hτ : 0 < τ) (hp : 0 < p) (hlam : 0 < lam) (hn : 0 < n)
    (hp_thresh : 16 * lam ^ 2 * n * L / τ ≤ p) :
    let a := 32 * L * ξ / τ
    2 * lam * Real.sqrt n * L * Real.sqrt p * Real.sqrt (2 * ξ / a) ≤ (τ / 8) * p := by
  intro a
  have ha_pos : 0 < a := by positivity
  have h_ratio : 2 * ξ / a = τ / (16 * L) := by
    dsimp [a]
    field_simp
    ring
  rw [h_ratio]
  have h_lhs_nonneg : 0 ≤ 2 * lam * Real.sqrt n * L * Real.sqrt p * Real.sqrt (τ / (16 * L)) := by
    positivity
  have h_rhs_nonneg : 0 ≤ (τ / 8) * p := by positivity
  rw [← sq_le_sq₀ h_lhs_nonneg h_rhs_nonneg]
  have h_lhs_sq :
      (2 * lam * Real.sqrt n * L * Real.sqrt p * Real.sqrt (τ / (16 * L))) ^ 2 =
        (1 / 4) * lam ^ 2 * n * L * τ * p := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (le_of_lt hn), Real.sq_sqrt (le_of_lt hp),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ τ / (16 * L))]
    field_simp
    ring
  rw [h_lhs_sq]
  have h_mul : 16 * lam ^ 2 * n * L ≤ τ * p := by
    have h' : 16 * lam ^ 2 * n * L ≤ p * τ := (div_le_iff₀ hτ).mp hp_thresh
    linarith
  have h_scale : (1 / 64 : ℝ) * (τ * p) * (16 * lam ^ 2 * n * L) ≤
      (1 / 64 : ℝ) * (τ * p) * (τ * p) := by
    exact mul_le_mul_of_nonneg_left h_mul (by positivity)
  linarith

/-- Combined expander mixing error bound: Markov + spectral terms are at most `(τ / 4) * p`. -/
theorem expander_mixing_error_le {L ξ τ p lam n : ℝ}
    (hL : 0 < L) (hξ : 0 < ξ) (hτ : 0 < τ) (hp : 0 < p) (hlam : 0 < lam) (hn : 0 < n)
    (hp_thresh : 16 * lam ^ 2 * n * L / τ ≤ p) :
    let a := 32 * L * ξ / τ
    4 * L * ξ / a * p +
      2 * lam * Real.sqrt n * L * Real.sqrt p * Real.sqrt (2 * ξ / a) ≤ (τ / 4) * p := by
  intro a
  have h1 : 4 * L * ξ / a = τ / 8 := expander_markov_term_eq hL hξ hτ
  have h2 : 2 * lam * Real.sqrt n * L * Real.sqrt p * Real.sqrt (2 * ξ / a) ≤ (τ / 8) * p :=
    expander_mixing_sqrt_term_le hL hξ hτ hp hlam hn hp_thresh
  rw [h1]
  linarith

/-- Good-event probability lower bound: if `p ≥ 32 λ^2`, then
`(1 / 2) * p - λ * √(p / 2) ≥ (3 / 8) * p` and subtracting `(1 / 4) * p` leaves `≥ (1 / 8) * p`. -/
theorem good_event_prob_ge_one_eighth {p lam : ℝ}
    (hp : 0 < p) (hlam : 0 ≤ lam) (hp_thresh : 32 * lam ^ 2 ≤ p) :
    (3 / 8) * p ≤ (1 / 2) * p - lam * Real.sqrt (p / 2) ∧
    (3 / 8) * p - (1 / 4) * p = (1 / 8) * p ∧
    (1 / 8) * p ≤ ((1 / 2) * p - lam * Real.sqrt (p / 2)) - (1 / 4) * p := by
  have h_sqrt_le : lam * Real.sqrt (p / 2) ≤ (1 / 8) * p := by
    have h_lhs_nonneg : 0 ≤ lam * Real.sqrt (p / 2) := by positivity
    have h_rhs_nonneg : 0 ≤ (1 / 8) * p := by positivity
    rw [← sq_le_sq₀ h_lhs_nonneg h_rhs_nonneg]
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p / 2)]
    have h_mul : 32 * lam ^ 2 * p ≤ p * p :=
      mul_le_mul_of_nonneg_right hp_thresh (le_of_lt hp)
    linarith
  refine ⟨by linarith, by ring, by linarith⟩

/-! ### 6. Boundary-Integral `n`-Cancellation -/

/-- Exact cancellation of `n` in the RPM boundary integral `(n / 2) * (2 * L / n) = L`. -/
theorem rpm_boundary_cancel {n L : ℝ} (hn : 0 < n) :
    (n / 2 : ℝ) * (2 * L / n) = L := by
  field_simp

/-- On the Boolean slice `binom([n], k)` (`0 < k < n`), the matching edge probability
ratio `(k * (n - k) / n) / (k * (n - k))` simplifies to `1 / n`. -/
theorem slice_matching_edge_prob {n k : ℝ} (hk : 0 < k) (hkn : k < n) :
    (k * (n - k) / n : ℝ) / (k * (n - k)) = 1 / n := by
  have hn : 0 < n := by linarith
  have hnk : 0 < n - k := by linarith
  field_simp

/-! ### 7. Greedy Optional-Stopping Query Budget -/

/-- Optional-stopping upper bound: if `Q * ξ ≤ L` with `ξ > 0`, then `Q ≤ L / ξ`. -/
theorem greedy_expected_queries_le {Q ξ L : ℝ} (hξ : 0 < ξ) (hQ : Q * ξ ≤ L) :
    Q ≤ L / ξ := by
  rwa [le_div_iff₀ hξ]

/-- Plugging `L = 4 T^2` and `ξ = c ε^6 / (k^2 L^2)` into `L / ξ` yields
`(64 / c) * T^6 * k^2 / ε^6`. -/
theorem greedy_query_budget_eval {T c ε k : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hε : 0 < ε) (hk : 0 < k) :
    let L := 4 * T ^ 2
    let ξ := c * ε ^ 6 / (k ^ 2 * L ^ 2)
    L / ξ = (64 / c) * T ^ 6 * k ^ 2 / ε ^ 6 := by
  intro L ξ
  dsimp [L, ξ]
  field_simp
  ring

/-! ### 8. Boolean Slice Hypergeometric Chernoff Floor -/

/-- Splitting the hypergeometric Chernoff error budget evenly into two `τ / (8 * L)`
halves (where `C₀` is the truncation-threshold multiplier `a = 2 * C₀ * ξ`)
yields a total error of at most `τ / 4` after multiplying by `L`. -/
theorem slice_chernoff_split_le {p C₀ τ L e_tail : ℝ} (hL : 0 < L)
    (h_var : 3 / (p * (1 - p) * C₀) ≤ τ / (8 * L))
    (h_tail : e_tail ≤ τ / (8 * L)) :
    L * (3 / (p * (1 - p) * C₀) + e_tail) ≤ τ / 4 := by
  have h_half : τ / (8 * L) + τ / (8 * L) = τ / (4 * L) := by
    field_simp
    ring
  have h_sum : 3 / (p * (1 - p) * C₀) + e_tail ≤ τ / (4 * L) := by
    linarith
  have h_mul : L * (3 / (p * (1 - p) * C₀) + e_tail) ≤ L * (τ / (4 * L)) :=
    mul_le_mul_of_nonneg_left h_sum (le_of_lt hL)
  have h_eq : L * (τ / (4 * L)) = τ / 4 := by
    field_simp
  linarith

end RpmAaronsonAmbainis
