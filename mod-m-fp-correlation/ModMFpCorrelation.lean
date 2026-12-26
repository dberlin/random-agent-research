module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace ModMFpCorrelation

/-!
# Correlation Bounds for Mod-$m$ Predicates against $\mathbb{F}_p$-Polynomials (PEER37)

Machine-checked formalization of the core algebraic, number-theoretic, and analytic
lemmas underlying the correlation bounds for $\mathrm{MOD}_m$ against low-degree
$\mathbb{F}_p$-polynomials and $\mathrm{AC}^0[p]$ circuits.
-/

/-! ## Section 1: Diagonal Conjugation Rank Invariance -/

/-- Multiplying a matrix on the left and right by invertible matrices preserves its rank. -/
theorem diag_conj_rank_eq {K : Type*} [Field K]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (D₁ : (Matrix α α K)ˣ) (D₂ : (Matrix β β K)ˣ) (W : Matrix α β K) :
    ((D₁ : Matrix α α K) * W * (D₂ : Matrix β β K)).rank = W.rank := by
  apply le_antisymm
  · calc
      ((D₁ : Matrix α α K) * W * (D₂ : Matrix β β K)).rank
          ≤ ((D₁ : Matrix α α K) * W).rank := Matrix.rank_mul_le_left _ _
      _ ≤ W.rank := Matrix.rank_mul_le_right _ _
  · have hW : W = ((D₁⁻¹ : (Matrix α α K)ˣ) : Matrix α α K) *
        ((D₁ : Matrix α α K) * W * (D₂ : Matrix β β K)) *
        ((D₂⁻¹ : (Matrix β β K)ˣ) : Matrix β β K) := by
      simp [Matrix.mul_assoc]
    conv_lhs => rw [hW]
    calc
      (((D₁⁻¹ : (Matrix α α K)ˣ) : Matrix α α K) *
          ((D₁ : Matrix α α K) * W * (D₂ : Matrix β β K)) *
          ((D₂⁻¹ : (Matrix β β K)ˣ) : Matrix β β K)).rank
          ≤ (((D₁⁻¹ : (Matrix α α K)ˣ) : Matrix α α K) *
              ((D₁ : Matrix α α K) * W * (D₂ : Matrix β β K))).rank :=
            Matrix.rank_mul_le_left _ _
      _ ≤ ((D₁ : Matrix α α K) * W * (D₂ : Matrix β β K)).rank :=
            Matrix.rank_mul_le_right _ _

/-- Over a field, a diagonal matrix with all nonzero diagonal entries is invertible. -/
theorem diag_matrix_isUnit_of_ne_zero {K : Type*} [Field K]
    {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → K) (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.diagonal d) := by
  refine isUnit_iff_exists.mpr ⟨Matrix.diagonal (fun i => (d i)⁻¹), ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (hd i)]
    · simp [hij]
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (hd i)]
    · simp [hij]

/-- Diagonal scaling on both sides by nonzero weights preserves matrix rank. -/
theorem diag_conj_rank_eq_of_ne_zero {K : Type*} [Field K]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (d₁ : α → K) (d₂ : β → K) (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ j, d₂ j ≠ 0)
    (W : Matrix α β K) :
    (Matrix.diagonal d₁ * W * Matrix.diagonal d₂).rank = W.rank := by
  obtain ⟨U₁, hU₁⟩ := diag_matrix_isUnit_of_ne_zero d₁ hd₁
  obtain ⟨U₂, hU₂⟩ := diag_matrix_isUnit_of_ne_zero d₂ hd₂
  rw [← hU₁, ← hU₂]
  exact diag_conj_rank_eq U₁ U₂ W

/-! ## Section 2: Lucas Criterion for Wilson's Rank Set $A_p$ & White-Stripe Periodicity -/

/-- The base-$p$ digit criterion for Wilson's rank set:
$t \bmod (pQ) < (p - 1)Q$ if and only if $\lfloor t / Q \rfloor \bmod p \neq p - 1$. -/
theorem lucas_base_p_digit_condition {p Q t : ℕ} (hp : 2 ≤ p) (hQ : 0 < Q) :
    t % (p * Q) < (p - 1) * Q ↔ (t / Q) % p ≠ p - 1 := by
  have h1 : t % (p * Q) = Q * ((t / Q) % p) + t % Q := by
    rw [mul_comm p Q, Nat.mod_mul, add_comm]
  have hmodQ : t % Q < Q := Nat.mod_lt t hQ
  have hmodp : (t / Q) % p < p := Nat.mod_lt (t / Q) (by omega)
  rw [h1]
  constructor
  · intro hlt heq
    rw [heq, mul_comm Q (p - 1)] at hlt
    omega
  · intro hne
    have hle : (t / Q) % p ≤ p - 2 := by omega
    have hmul : Q * ((t / Q) % p) ≤ Q * (p - 2) := Nat.mul_le_mul_left Q hle
    have hsub : (p - 1) * Q = Q * (p - 2) + Q := by
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this, add_mul, one_mul, mul_comm]
    omega

/-- The white stripe predicate at scale $Q$ and shift $m + 1$. -/
def whiteStripe (p Q m w : ℕ) : Prop :=
  (w + p * Q - ((m + 1) % (p * Q))) % (p * Q) < Q

/-- The white stripe predicate is $pQ$-periodic. -/
theorem white_stripe_periodic {p Q m w : ℕ} (hp : 0 < p) (hQ : 0 < Q) :
    whiteStripe p Q m (w + p * Q) ↔ whiteStripe p Q m w := by
  unfold whiteStripe
  have hpQ : 0 < p * Q := Nat.mul_pos hp hQ
  have hle : (m + 1) % (p * Q) ≤ p * Q := le_of_lt (Nat.mod_lt _ hpQ)
  have hEq : w + p * Q + p * Q - (m + 1) % (p * Q) =
      (w + p * Q - (m + 1) % (p * Q)) + p * Q := by omega
  rw [hEq, Nat.add_mod_right]

/-- On every white stripe, the $Q$-block base-$p$ digit $\sigma_Q(w) = \lfloor w/Q \rfloor \bmod p$
agrees with a $Q$-periodic function of $w$. -/
theorem white_stripe_digit_agrees {p Q m w : ℕ} (hp : 0 < p) (hQ : 0 < Q)
    (hw : whiteStripe p Q m w) :
    (w / Q) % p = ((m + 1 + (w + Q - (m + 1) % Q) % Q) / Q) % p := by
  unfold whiteStripe at hw
  set N := p * Q with hN_def
  have hN : 0 < N := Nat.mul_pos hp hQ
  set r := (w + N - (m + 1) % N) % N with hr_def
  have hr_lt : r < Q := hw
  have hleN : (m + 1) % N ≤ N := le_of_lt (Nat.mod_lt _ hN)
  have hmodN : (m + 1 + r) % N = w % N := by
    have h1 : (m + 1 + r) % N = ((m + 1) % N + (w + N - (m + 1) % N)) % N := by
      rw [Nat.add_mod, hr_def, Nat.mod_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    have h2 : (m + 1) % N + (w + N - (m + 1) % N) = w + N := by omega
    rw [h1, h2, Nat.add_mod_right]
  have hr_eq : r = (w + Q - (m + 1) % Q) % Q := by
    have hQN : Q ∣ N := ⟨p, by rw [hN_def, mul_comm]⟩
    have hmodQ : (m + 1 + r) % Q = w % Q := by
      have := congrArg (· % Q) hmodN
      simpa [Nat.mod_mod_of_dvd _ hQN] using this
    have hleQ : (m + 1) % Q ≤ Q := le_of_lt (Nat.mod_lt _ hQ)
    have h3 : (w + Q - (m + 1) % Q) % Q = (w % Q + Q - (m + 1) % Q) % Q := by
      have h4 : w + Q - (m + 1) % Q = Q * (w / Q) + (w % Q + Q - (m + 1) % Q) := by
        have := Nat.div_add_mod w Q
        omega
      rw [h4, Nat.mul_add_mod]
    rw [h3, ← hmodQ]
    have h5 : ((m + 1 + r) % Q + Q - (m + 1) % Q) % Q = r % Q := by
      have h6 : (m + 1 + r) % Q = ((m + 1) % Q + r) % Q := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hr_lt]
      rw [h6]
      by_cases hsum : (m + 1) % Q + r < Q
      · rw [Nat.mod_eq_of_lt hsum]
        have h7 : (m + 1) % Q + r + Q - (m + 1) % Q = r + Q := by omega
        rw [h7, Nat.add_mod_right]
      · have hlt2 : (m + 1) % Q + r < 2 * Q := by
          have := Nat.mod_lt (m + 1) hQ
          omega
        have hsub : ((m + 1) % Q + r) % Q = (m + 1) % Q + r - Q := by
          have h8 : (m + 1) % Q + r = ((m + 1) % Q + r - Q) + Q := by omega
          conv_lhs => rw [h8]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
        have h9 : (m + 1) % Q + r - Q + Q - (m + 1) % Q = r := by omega
        rw [h9]
    rw [h5, Nat.mod_eq_of_lt hr_lt]
  rw [← hr_eq]
  have hdiv : ∀ n : ℕ, (n / Q) % p = (n % N) / Q := by
    intro n
    rw [hN_def, mul_comm p Q, Nat.mod_mul]
    rw [Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt (Nat.mod_lt n hQ), zero_add]
  rw [hdiv w, hdiv (m + 1 + r), hmodN]

/-! ## Section 3: Exponential Sum Bound from Max Fiber Probability -/

/-- The sum of all $p$-th roots of unity vanishes for $p \ge 2$. -/
theorem root_of_unity_sum_zero {p : ℕ} (hp : 2 ≤ p) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    ∑ a : Fin p, ζ ^ (a : ℕ) = 0 := by
  intro ζ
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hζ_pow : ζ ^ p = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hp_ne]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    have hζ_re : ζ.re = Real.cos (2 * Real.pi / (p : ℝ)) := by
      change (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))).re = _
      rw [show (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) =
          ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    rw [hζ_re, Complex.one_re] at hre
    have hlt_pi : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hp_pos]
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      nlinarith [Real.pi_pos]
    have hpos_arg : 0 < 2 * Real.pi / (p : ℝ) := by positivity
    have hlt := Real.strictAntiOn_cos
      (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt hpos_arg, hlt_pi⟩ hpos_arg
    rw [Real.cos_zero] at hlt
    linarith
  have hsum : ∑ a : Fin p, ζ ^ (a : ℕ) = ∑ a ∈ Finset.range p, ζ ^ a := by
    rw [Fin.sum_univ_eq_sum_range]
  rw [hsum]
  have hmul := geom_sum_mul ζ p
  rw [hζ_pow, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Bounding a $p$-th root-of-unity exponential sum from the maximum fiber probability $M$:
$\|\sum_{a \in \mathbb{Z}_p} \mu(a) \zeta^a\| \le pM - 1$. -/
theorem fiber_max_to_exp_sum_bound {p : ℕ} (hp : 2 ≤ p) (μ : Fin p → ℝ) (M : ℝ)
    (hsum : ∑ a : Fin p, μ a = 1) (hle : ∀ a : Fin p, μ a ≤ M) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    ‖∑ a : Fin p, (μ a : ℂ) * ζ ^ (a : ℕ)‖ ≤ (p : ℝ) * M - 1 := by
  intro ζ
  have hzero : ∑ a : Fin p, ζ ^ (a : ℕ) = 0 := root_of_unity_sum_zero hp
  have hshift : ∑ a : Fin p, (μ a : ℂ) * ζ ^ (a : ℕ) =
      ∑ a : Fin p, ((μ a - M : ℝ) : ℂ) * ζ ^ (a : ℕ) := by
    have hM : ∑ a : Fin p, (M : ℂ) * ζ ^ (a : ℕ) = 0 := by
      rw [← Finset.mul_sum, hzero, mul_zero]
    calc
      ∑ a : Fin p, (μ a : ℂ) * ζ ^ (a : ℕ)
          = ∑ a : Fin p, (μ a : ℂ) * ζ ^ (a : ℕ) - ∑ a : Fin p, (M : ℂ) * ζ ^ (a : ℕ) := by
            rw [hM, sub_zero]
      _ = ∑ a : Fin p, ((μ a - M : ℝ) : ℂ) * ζ ^ (a : ℕ) := by
            rw [← Finset.sum_sub_distrib]
            congr 1; ext a; push_cast; ring
  have hnorm_ζ : ∀ a : Fin p, ‖ζ ^ (a : ℕ)‖ = 1 := by
    intro a
    rw [norm_pow]
    have hζ1 : ‖ζ‖ = 1 := by
      change ‖Complex.exp (2 * Real.pi * Complex.I / p)‖ = 1
      rw [show (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) =
          ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hζ1, one_pow]
  rw [hshift]
  calc
    ‖∑ a : Fin p, ((μ a - M : ℝ) : ℂ) * ζ ^ (a : ℕ)‖
        ≤ ∑ a : Fin p, ‖((μ a - M : ℝ) : ℂ) * ζ ^ (a : ℕ)‖ := norm_sum_le _ _
    _ = ∑ a : Fin p, (M - μ a) := by
          congr 1; ext a
          rw [norm_mul, hnorm_ζ a, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.mpr (hle a)), neg_sub]
    _ = (p : ℝ) * M - 1 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hsum]

/-! ## Section 4: Two-Case Frequency Blending & Analytic Inequalities -/

/-- On $[0, \pi/2]$, $\cos x \le \exp(-x^2/2)$. -/
theorem cos_le_exp_neg_half_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  have hsin_ge : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), t * Real.cos t ≤ Real.sin t := by
    let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
    have hg_mono : MonotoneOn g (Set.Icc 0 (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
      · intro t _
        exact ((Real.hasDerivAt_sin t).sub
          ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt g (t * Real.sin t) t := by
          have h1 := (Real.hasDerivAt_sin t).sub
            ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
          have hfn : Real.sin - id * Real.cos = g := rfl
          have hval : Real.cos t - (1 * Real.cos t + id t * -Real.sin t) = t * Real.sin t := by
            simp [id]
          rwa [hfn, hval] at h1
        rw [hd.deriv]
        have hsin_nn : 0 ≤ Real.sin t :=
          Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt ht.1) (by linarith [ht.2, Real.pi_pos])
        exact mul_nonneg (le_of_lt ht.1) hsin_nn
    intro t ht
    have h0 := hg_mono (Set.left_mem_Icc.mpr (by linarith [Real.pi_pos])) ht ht.1
    simp only [g, Real.sin_zero, zero_mul, sub_zero] at h0
    linarith
  let f : ℝ → ℝ := fun t => Real.exp (t ^ 2 / 2) * Real.cos t
  have hf_anti : AntitoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
    · exact ((Real.continuous_exp.comp ((continuous_pow 2).div_const 2)).mul
        Real.continuous_cos).continuousOn
    · intro t _
      have hd1 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2))
          (Real.exp (t ^ 2 / 2) * t) t := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        simpa [mul_comm] using hsq.exp
      exact (hd1.mul (Real.hasDerivAt_cos t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt f (Real.exp (t ^ 2 / 2) * (t * Real.cos t - Real.sin t)) t := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        have hd1 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2))
            (Real.exp (t ^ 2 / 2) * t) t := by
          simpa [mul_comm] using hsq.exp
        convert hd1.mul (Real.hasDerivAt_cos t) using 1
        ring
      rw [hd.deriv]
      have hle := hsin_ge t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr hle)
  have hf_le : f x ≤ f 0 :=
    hf_anti (Set.left_mem_Icc.mpr (by linarith [Real.pi_pos])) ⟨hx0, hx1⟩ hx0
  simp only [f, zero_pow two_ne_zero, zero_div, Real.exp_zero, Real.cos_zero, mul_one] at hf_le
  have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  rw [Real.exp_neg, ← one_div, le_div_iff₀ hpos]
  linarith [show Real.cos x * Real.exp (x ^ 2 / 2) = Real.exp (x ^ 2 / 2) * Real.cos x by ring]

/-- Case 1 frequency blending identity: for $0 \le \delta \le \tau < 1/2$, there exist
nonnegative weights $a, b \ge 0$ with $a + b = \cos(\pi\delta)/\cos(\pi\tau)$ such that
$a e^{i\pi\tau} + b e^{-i\pi\tau} = e^{i\pi\delta}$. -/
theorem case1_blend_cos_ratio {δ τ : ℝ} (hδ0 : 0 ≤ δ) (hδτ : δ ≤ τ) (hτ0 : 0 < τ)
    (hτ1 : τ < 1 / 2) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a + b = Real.cos (Real.pi * δ) / Real.cos (Real.pi * τ) ∧
      (a : ℂ) * Complex.exp (Complex.I * (Real.pi * τ)) +
        (b : ℂ) * Complex.exp (-(Complex.I * (Real.pi * τ))) =
        Complex.exp (Complex.I * (Real.pi * δ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin2_pos : 0 < Real.sin (2 * Real.pi * τ) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have hcosτ_pos : 0 < Real.cos (Real.pi * τ) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hsinτ_pos : 0 < Real.sin (Real.pi * τ) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  refine ⟨Real.sin (Real.pi * (τ + δ)) / Real.sin (2 * Real.pi * τ),
    Real.sin (Real.pi * (τ - δ)) / Real.sin (2 * Real.pi * τ), ?_, ?_, ?_, ?_⟩
  · exact div_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))
      (le_of_lt hsin2_pos)
  · exact div_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))
      (le_of_lt hsin2_pos)
  · rw [← add_div]
    have hadd : Real.sin (Real.pi * (τ + δ)) + Real.sin (Real.pi * (τ - δ)) =
        2 * Real.sin (Real.pi * τ) * Real.cos (Real.pi * δ) := by
      rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]
      ring
    have h2 : Real.sin (2 * Real.pi * τ) = 2 * Real.sin (Real.pi * τ) * Real.cos (Real.pi * τ) := by
      rw [show 2 * Real.pi * τ = 2 * (Real.pi * τ) by ring, Real.sin_two_mul]
    rw [hadd, h2]
    field_simp [ne_of_gt hsinτ_pos, ne_of_gt hcosτ_pos]
  · apply Complex.ext
    · have hadd : Real.sin (Real.pi * (τ + δ)) + Real.sin (Real.pi * (τ - δ)) =
          2 * Real.sin (Real.pi * τ) * Real.cos (Real.pi * δ) := by
        rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]; ring
      have h2 : Real.sin (2 * Real.pi * τ) = 2 * Real.sin (Real.pi * τ) * Real.cos (Real.pi * τ) := by
        rw [show 2 * Real.pi * τ = 2 * (Real.pi * τ) by ring, Real.sin_two_mul]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [show Complex.I * (Real.pi * τ : ℂ) = ((Real.pi * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -(((Real.pi * τ : ℝ) : ℂ) * Complex.I) = ((-(Real.pi * τ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * (Real.pi * δ : ℂ) = ((Real.pi * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg]
      have hgoal : (Real.sin (Real.pi * (τ + δ)) + Real.sin (Real.pi * (τ - δ))) /
          Real.sin (2 * Real.pi * τ) * Real.cos (Real.pi * τ) = Real.cos (Real.pi * δ) := by
        rw [hadd, h2]; field_simp [ne_of_gt hsinτ_pos, ne_of_gt hcosτ_pos]
      rw [← add_mul, ← add_div, hgoal]
    · have hsub : Real.sin (Real.pi * (τ + δ)) - Real.sin (Real.pi * (τ - δ)) =
          2 * Real.cos (Real.pi * τ) * Real.sin (Real.pi * δ) := by
        rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]; ring
      have h2 : Real.sin (2 * Real.pi * τ) = 2 * Real.sin (Real.pi * τ) * Real.cos (Real.pi * τ) := by
        rw [show 2 * Real.pi * τ = 2 * (Real.pi * τ) by ring, Real.sin_two_mul]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      rw [show Complex.I * (Real.pi * τ : ℂ) = ((Real.pi * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -(((Real.pi * τ : ℝ) : ℂ) * Complex.I) = ((-(Real.pi * τ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * (Real.pi * δ : ℂ) = ((Real.pi * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg]
      have hgoal : (Real.sin (Real.pi * (τ + δ)) - Real.sin (Real.pi * (τ - δ))) /
          Real.sin (2 * Real.pi * τ) * Real.sin (Real.pi * τ) = Real.sin (Real.pi * δ) := by
        rw [hsub, h2]; field_simp [ne_of_gt hsinτ_pos, ne_of_gt hcosτ_pos]
      rw [mul_neg, ← sub_eq_add_neg, ← sub_mul, ← sub_div, hgoal]

/-- Case 2 analytic cosine-ratio bound: for $u \in [0, \pi/6]$,
$\log(\cos(2u)/\cos u) \le -\frac{3}{2} u^2$ and $\cos(2u)/\cos u \le \exp(-\frac{3}{2} u^2)$. -/
theorem case2_log_cos_ratio_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 6) :
    Real.log (Real.cos (2 * u) / Real.cos u) ≤ -(3 / 2) * u ^ 2 ∧
    Real.cos (2 * u) / Real.cos u ≤ Real.exp (-(3 / 2) * u ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 6), 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcos2_pos : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 6), 0 < Real.cos (2 * t) := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htan_deriv : ∀ t : ℝ, Real.cos t ≠ 0 → HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := by
    intro t hc
    have h := (Real.hasDerivAt_sin t).div (Real.hasDerivAt_cos t) hc
    have hfn : Real.sin / Real.cos = Real.tan := funext (fun s => (Real.tan_eq_sin_div_cos s).symm)
    rw [hfn] at h
    have hval : (Real.cos t * Real.cos t - Real.sin t * -Real.sin t) / Real.cos t ^ 2 =
        1 / Real.cos t ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq t
      have hnum : Real.cos t * Real.cos t - Real.sin t * -Real.sin t = 1 := by nlinarith
      rw [hnum]
    rwa [hval] at h
  have htan2_deriv : ∀ t : ℝ, Real.cos (2 * t) ≠ 0 →
      HasDerivAt (fun s => Real.tan (2 * s)) (2 / Real.cos (2 * t) ^ 2) t := by
    intro t hc2
    have h := (htan_deriv (2 * t) hc2).comp t ((hasDerivAt_id t).const_mul 2)
    have hval : 1 / Real.cos (2 * t) ^ 2 * (2 * 1) = 2 / Real.cos (2 * t) ^ 2 := by ring
    rw [hval] at h
    exact h
  let q' : ℝ → ℝ := fun t => -2 * Real.tan (2 * t) + Real.tan t + 3 * t
  have hq'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 6),
      HasDerivAt q' (-4 / Real.cos (2 * t) ^ 2 + 1 / Real.cos t ^ 2 + 3) t := by
    intro t ht
    have hc1 : Real.cos t ≠ 0 := ne_of_gt (hcos_pos t ht)
    have hc2 : Real.cos (2 * t) ≠ 0 := ne_of_gt (hcos2_pos t ht)
    have h := (((htan2_deriv t hc2).const_mul (-2)).add (htan_deriv t hc1)).add
      ((hasDerivAt_id t).const_mul 3)
    have hval : -2 * (2 / Real.cos (2 * t) ^ 2) + 1 / Real.cos t ^ 2 + 3 * 1 =
        -4 / Real.cos (2 * t) ^ 2 + 1 / Real.cos t ^ 2 + 3 := by ring
    rw [hval] at h
    exact h
  have hq'_anti : AntitoneOn q' (Set.Icc 0 (Real.pi / 6)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 6))
    · intro t ht; exact (hq'_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hq'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc 0 (Real.pi / 6) := interior_subset ht
      have hc1 : Real.cos t ≠ 0 := ne_of_gt (hcos_pos t ht')
      have hc2 : Real.cos (2 * t) ≠ 0 := ne_of_gt (hcos2_pos t ht')
      rw [(hq'_deriv t ht').deriv]
      have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos t := by
        rw [← Real.cos_pi_div_six]
        exact Real.cos_le_cos_of_nonneg_of_le_pi ht'.1 (by linarith) ht'.2
      have hc_le : Real.cos t ≤ 1 := Real.cos_le_one t
      set c2 := Real.cos t ^ 2
      have hc2_ge : 3 / 4 ≤ c2 := by
        have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ c2 := by
          nlinarith [Real.sqrt_nonneg 3]
        have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        linarith
      have hc2_le : c2 ≤ 1 := by nlinarith [hcos_pos t ht']
      have hcos2_eq : Real.cos (2 * t) = 2 * c2 - 1 := by
        rw [Real.cos_two_mul]
      have hcos2_sq_pos : 0 < Real.cos (2 * t) ^ 2 := sq_pos_of_ne_zero hc2
      have hc2_pos : 0 < c2 := sq_pos_of_ne_zero hc1
      have hnum : (1 + 3 * c2) * (2 * c2 - 1) ^ 2 - 4 * c2 ≤ 0 := by
        have hfac : (1 + 3 * c2) * (2 * c2 - 1) ^ 2 - 4 * c2 =
            (c2 - 1) * (12 * c2 ^ 2 + 4 * c2 - 1) := by ring
        rw [hfac]
        nlinarith
      rw [show -4 / Real.cos (2 * t) ^ 2 + 1 / c2 + 3 =
          ((1 + 3 * c2) * Real.cos (2 * t) ^ 2 - 4 * c2) / (Real.cos (2 * t) ^ 2 * c2) by
        field_simp [ne_of_gt hcos2_sq_pos, ne_of_gt hc2_pos]; ring]
      rw [hcos2_eq] at hcos2_sq_pos ⊢
      exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt (mul_pos hcos2_sq_pos hc2_pos))
  let q : ℝ → ℝ := fun t => Real.log (Real.cos (2 * t)) - Real.log (Real.cos t) + (3 / 2) * t ^ 2
  have hq_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 6), HasDerivAt q (q' t) t := by
    intro t ht
    have hc1 : Real.cos t ≠ 0 := ne_of_gt (hcos_pos t ht)
    have hc2 : Real.cos (2 * t) ≠ 0 := ne_of_gt (hcos2_pos t ht)
    have h1 : HasDerivAt (fun s => Real.log (Real.cos (2 * s))) (-2 * Real.tan (2 * t)) t := by
      have hcos2d : HasDerivAt (fun s => Real.cos (2 * s)) (-2 * Real.sin (2 * t)) t := by
        have h := (Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
        have hval : -Real.sin (2 * t) * (2 * 1) = -2 * Real.sin (2 * t) := by ring
        rw [hval] at h
        exact h
      have h := hcos2d.log hc2
      have hval : -2 * Real.sin (2 * t) / Real.cos (2 * t) = -2 * Real.tan (2 * t) := by
        rw [Real.tan_eq_sin_div_cos]; ring
      rw [hval] at h
      exact h
    have h2 : HasDerivAt (fun s => Real.log (Real.cos s)) (-Real.tan t) t := by
      have := (Real.hasDerivAt_cos t).log hc1
      convert this using 1
      rw [Real.tan_eq_sin_div_cos]; ring
    have h3 : HasDerivAt (fun s => (3 / 2 : ℝ) * s ^ 2) (3 * t) t := by
      have := (hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ)
      convert this using 1; ring
    convert (h1.sub h2).add h3 using 1
    simp only [q']; ring
  have hq_anti : AntitoneOn q (Set.Icc 0 (Real.pi / 6)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 6))
    · intro t ht; exact (hq_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hq_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc 0 (Real.pi / 6) := interior_subset ht
      rw [(hq_deriv t ht').deriv]
      have hle := hq'_anti (Set.left_mem_Icc.mpr (by linarith)) ht' ht'.1
      simp only [q', mul_zero, Real.tan_zero, add_zero] at hle
      exact hle
  have hq_le : q u ≤ q 0 := hq_anti (Set.left_mem_Icc.mpr (by linarith)) ⟨hu0, hu1⟩ hu0
  simp only [q, mul_zero, Real.cos_zero, Real.log_one, sub_self, sq, zero_add] at hq_le
  have hlog : Real.log (Real.cos (2 * u) / Real.cos u) ≤ -(3 / 2) * u ^ 2 := by
    rw [Real.log_div (ne_of_gt (hcos2_pos u ⟨hu0, hu1⟩)) (ne_of_gt (hcos_pos u ⟨hu0, hu1⟩))]
    linarith
  refine ⟨hlog, ?_⟩
  have hratio_pos : 0 < Real.cos (2 * u) / Real.cos u :=
    div_pos (hcos2_pos u ⟨hu0, hu1⟩) (hcos_pos u ⟨hu0, hu1⟩)
  rw [← Real.exp_log hratio_pos]
  exact Real.exp_le_exp.mpr hlog

/-- For an odd prime $p \ge 3$ and $1 \le k \le (p-1)/2$, neither $pj + k$ nor $pj + k + 1$
is divisible by $p$. -/
theorem case2_coprime_numerators {p j k : ℕ} (hp : 3 ≤ p) (hk1 : 1 ≤ k)
    (hk2 : k ≤ (p - 1) / 2) :
    ¬ (p ∣ p * j + k) ∧ ¬ (p ∣ p * j + k + 1) := by
  constructor
  · rw [Nat.dvd_add_right (dvd_mul_right p j)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · rw [add_assoc, Nat.dvd_add_right (dvd_mul_right p j)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- Diophantine separation between $a/m$ and $k/Q$ when $p \nmid m$ and $Q = p^r$. -/
theorem mod_m_min_dist {p m a r : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m)
    (ha1 : 1 ≤ a) (ha2 : a < m) (k : ℤ) :
    let Q := p ^ r
    1 / ((m : ℝ) * (Q : ℝ)) ≤ |(a : ℝ) / (m : ℝ) - (k : ℝ) / (Q : ℝ)| := by
  intro Q
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (pow_pos hp.pos r)
  have hcop : Nat.Coprime m Q := (hp.coprime_iff_not_dvd.mpr hpm).symm.pow_right r
  have hne : (a : ℤ) * (Q : ℤ) - k * (m : ℤ) ≠ 0 := by
    intro h0
    have heq : (a : ℤ) * (Q : ℤ) = k * (m : ℤ) := sub_eq_zero.mp h0
    have hdvd_z : (m : ℤ) ∣ (a : ℤ) * (Q : ℤ) := ⟨k, by linarith⟩
    have hdvd_a_z : (m : ℤ) ∣ (a : ℤ) := (hcop.isCoprime.dvd_of_dvd_mul_right hdvd_z)
    have hdvd_a : m ∣ a := Int.natCast_dvd_natCast.mp hdvd_a_z
    exact Nat.not_dvd_of_pos_of_lt (by omega) ha2 hdvd_a
  have habs_ge : (1 : ℝ) ≤ |((a : ℤ) * (Q : ℤ) - k * (m : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(a : ℤ) * (Q : ℤ) - k * (m : ℤ)| :=
      Int.one_le_abs hne
    exact_mod_cast h1
  have hdiff : (a : ℝ) / (m : ℝ) - (k : ℝ) / (Q : ℝ) =
      ((a : ℤ) * (Q : ℤ) - k * (m : ℤ) : ℝ) / ((m : ℝ) * (Q : ℝ)) := by
    push_cast
    field_simp [ne_of_gt hm_pos, ne_of_gt hQ_pos]
  rw [hdiff, abs_div, abs_of_pos (mul_pos hm_pos hQ_pos)]
  exact div_le_div_of_nonneg_right habs_ge (le_of_lt (mul_pos hm_pos hQ_pos))

/-- Unified lower bound combining $\delta \ge 1/(mQ)$ with $1/(pQ)$ via $\max(p, m)$. -/
theorem unified_min_bound {p m Q : ℕ} {δ : ℝ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hQ : 1 ≤ Q)
    (hδ : 1 / ((m : ℝ) * (Q : ℝ)) ≤ δ) :
    1 / ((max p m : ℝ) * (Q : ℝ)) ≤ min δ (1 / ((p : ℝ) * (Q : ℝ))) ∧
    1 / ((max p m : ℝ) ^ 2 * (Q : ℝ) ^ 2) ≤ (min δ (1 / ((p : ℝ) * (Q : ℝ)))) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hmax_pos : (0 : ℝ) < (max p m : ℝ) := by
    have : (p : ℝ) ≤ (max p m : ℝ) := by exact_mod_cast le_max_left p m
    linarith
  have h1 : 1 / ((max p m : ℝ) * (Q : ℝ)) ≤ min δ (1 / ((p : ℝ) * (Q : ℝ))) := by
    apply le_min
    · calc
        1 / ((max p m : ℝ) * (Q : ℝ)) ≤ 1 / ((m : ℝ) * (Q : ℝ)) := by
          apply one_div_le_one_div_of_le (mul_pos hm_pos hQ_pos)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right p m) (le_of_lt hQ_pos)
        _ ≤ δ := hδ
    · apply one_div_le_one_div_of_le (mul_pos hp_pos hQ_pos)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left p m) (le_of_lt hQ_pos)
  refine ⟨h1, ?_⟩
  have hnonneg : 0 ≤ 1 / ((max p m : ℝ) * (Q : ℝ)) := by positivity
  have hsq := sq_le_sq' (by linarith) h1
  simpa [div_pow, mul_pow] using hsq

/-! ## Section 5: Odd-$p$ Cosine-Lift Phase Identity & Strictly $\{0,1\}$-Valued Smolensky -/

/-- By Fermat's Little Theorem, $z^{p-1} \in \{0, 1\}$ for every $z \in \mathbb{F}_p$,
so every Smolensky gate output is strictly $\{0, 1\}$-valued even on error events. -/
theorem fermat_pow_boolean {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    z ^ (p - 1) = 0 ∨ z ^ (p - 1) = 1 := by
  by_cases hz : z = 0
  · left
    rw [hz, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)]
  · right
    exact ZMod.pow_card_sub_one_eq_one hz

/-- Odd-$p$ cosine-lift phase identity mapping $b \in \{0, 1\}$ to $(-1)^b \in \{+1, -1\}$. -/
theorem odd_p_sign_phase_identity {p b : ℕ} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hb : b = 0 ∨ b = 1) :
    let a : ℕ := (p - 1) / 2
    let γ : ℝ := Real.pi / (2 * (p : ℝ))
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
    (Complex.exp (Complex.I * γ) * ζ ^ (a * b) +
      Complex.exp (-(Complex.I * γ)) * ζ ^ (-(a * b : ℤ))) / (2 * (Real.cos γ : ℂ)) =
      if b = 0 then (1 : ℂ) else -1 := by
  intro a γ ζ
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt : γ < Real.pi / 2 := by
    change Real.pi / (2 * (p : ℝ)) < Real.pi / 2
    have h1 : (2 : ℝ) < 2 * (p : ℝ) := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      linarith
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) h1
  have hcos_ne : (2 * (Real.cos γ : ℂ)) ≠ 0 := by
    have hpos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ_lt⟩
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))
  have h2cos : Complex.exp (Complex.I * γ) + Complex.exp (-(Complex.I * γ)) =
      2 * (Real.cos γ : ℂ) := by
    rw [show (Real.cos γ : ℂ) = Complex.cos γ by rw [Complex.ofReal_cos],
      Complex.cos, mul_div_cancel₀ _ two_ne_zero]
    congr 1 <;> ring_nf
  rcases hb with rfl | rfl
  · simp only [mul_zero, pow_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one, ↓reduceIte]
    rw [h2cos, div_self hcos_ne]
  · simp only [mul_one, one_ne_zero, ↓reduceIte, Nat.cast_one]
    have h2a : (2 : ℂ) * (a : ℂ) = (p : ℂ) - 1 := by
      have hnat : 2 * a + 1 = p := by omega
      have hcast : (2 * a + 1 : ℂ) = (p : ℂ) := by exact_mod_cast hnat
      linear_combination hcast
    have hterm1 : Complex.exp (Complex.I * γ) * ζ ^ a = -Complex.exp (-(Complex.I * γ)) := by
      change Complex.exp (Complex.I * γ) *
          (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ a =
          -Complex.exp (-(Complex.I * γ))
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      have harg : Complex.I * (γ : ℂ) + (a : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) =
          -(Complex.I * (γ : ℂ)) + Real.pi * Complex.I := by
        change Complex.I * ((Real.pi / (2 * (p : ℝ)) : ℝ) : ℂ) +
            (a : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) =
            -(Complex.I * ((Real.pi / (2 * (p : ℝ)) : ℝ) : ℂ)) + Real.pi * Complex.I
        push_cast
        field_simp [hp_ne]
        have hp_eq : (p : ℂ) = 2 * (a : ℂ) + 1 := by linear_combination -h2a
        rw [hp_eq]
        ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    have hterm2 : Complex.exp (-(Complex.I * γ)) * ζ ^ (-(a : ℤ)) =
        -Complex.exp (Complex.I * γ) := by
      change Complex.exp (-(Complex.I * γ)) *
          (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ (-(a : ℤ)) =
          -Complex.exp (Complex.I * γ)
      rw [← Complex.exp_int_mul, ← Complex.exp_add]
      have harg : -(Complex.I * (γ : ℂ)) + ((-(a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) =
          Complex.I * (γ : ℂ) - Real.pi * Complex.I := by
        change -(Complex.I * ((Real.pi / (2 * (p : ℝ)) : ℝ) : ℂ)) +
            ((-(a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) =
            Complex.I * ((Real.pi / (2 * (p : ℝ)) : ℝ) : ℂ) - Real.pi * Complex.I
        push_cast
        field_simp [hp_ne]
        have hp_eq : (p : ℂ) = 2 * (a : ℂ) + 1 := by linear_combination -h2a
        rw [hp_eq]
        ring
      rw [harg, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    rw [hterm1, hterm2]
    have hnum : -Complex.exp (-(Complex.I * γ)) + -Complex.exp (Complex.I * γ) =
        -(2 * (Real.cos γ : ℂ)) := by
      linear_combination -h2cos
    rw [hnum, neg_div, div_self hcos_ne]

/-- For every odd prime $p \ge 3$, the $\ell_1$ norm $1/\cos(\pi/(2p))$ of the cosine-lift
phase decomposition is at most $2/\sqrt{3}$. -/
theorem odd_p_phase_l1_norm_le {p : ℕ} (hp3 : 3 ≤ p) :
    1 / Real.cos (Real.pi / (2 * (p : ℝ))) ≤ 2 / Real.sqrt 3 := by
  have hp_ge : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hle : Real.pi / (2 * (p : ℝ)) ≤ Real.pi / 6 := by
    apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by linarith)
  have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos (Real.pi / (2 * (p : ℝ))) := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hle
  have hpos : 0 < Real.sqrt 3 / 2 := by positivity
  calc
    1 / Real.cos (Real.pi / (2 * (p : ℝ))) ≤ 1 / (Real.sqrt 3 / 2) :=
      one_div_le_one_div_of_le hpos hcos_ge
    _ = 2 / Real.sqrt 3 := by field_simp

/-- Converting a Smolensky agreement bound $|G| \ge 7/8$ (with $|G| \le 1$) into
$0 \le 1 - G^2 \le 15/64 < 1/4$. -/
theorem smolensky_error_to_G_sq {G : ℝ} (hG1 : 7 / 8 ≤ |G|) (hG2 : |G| ≤ 1) :
    0 ≤ 1 - G ^ 2 ∧ 1 - G ^ 2 ≤ 15 / 64 ∧ (15 / 64 : ℝ) < 1 / 4 := by
  have hsq : G ^ 2 = |G| ^ 2 := (sq_abs G).symm
  rw [hsq]
  refine ⟨by nlinarith, by nlinarith, by norm_num⟩

/-- Explicit numerical upper bound on the geometric-mean series prefactor:
$\sqrt{2/\sqrt{3}} / (1 - \sqrt{7/12}) < 5$. -/
theorem geometric_mean_series_bound :
    Real.sqrt (2 / Real.sqrt 3) / (1 - Real.sqrt (7 / 12)) < 5 := by
  have hsqrt3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hnum : Real.sqrt (2 / Real.sqrt 3) < 11 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have h1 : 2 / Real.sqrt 3 < 2 / (17 / 10 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt3
    linarith [show (2 : ℝ) / (17 / 10) < (11 / 10) ^ 2 by norm_num]
  have hsqrt712 : Real.sqrt (7 / 12) < 77 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden_pos : 0 < 1 - Real.sqrt (7 / 12) := by linarith
  have hden_gt : (23 / 100 : ℝ) < 1 - Real.sqrt (7 / 12) := by linarith
  rw [div_lt_iff₀ hden_pos]
  nlinarith

/-! ## Section 6: Wave-to-Predicate Bias Conversion -/

/-- Converting uniform bounds $\|W(a)\| \le B$ on the nontrivial Fourier waves
$a \in \{1, \dots, m - 1\}$ into a predicate-bias bound $\frac{m-1}{m} B$. -/
theorem predicate_bias_from_wave_bound {m : ℕ} (hm : 1 ≤ m) (W c : ℕ → ℂ) (B : ℝ)
    (hW : ∀ a ∈ Finset.Ico 1 m, ‖W a‖ ≤ B)
    (hc : ∀ a ∈ Finset.Ico 1 m, ‖c a‖ = 1) :
    ‖(1 / (m : ℂ)) * ∑ a ∈ Finset.Ico 1 m, c a * W a‖ ≤ ((m - 1 : ℝ) / (m : ℝ)) * B := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc
    (1 / (m : ℝ)) * ‖∑ a ∈ Finset.Ico 1 m, c a * W a‖
        ≤ (1 / (m : ℝ)) * ∑ a ∈ Finset.Ico 1 m, ‖c a * W a‖ := by
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (m : ℝ)) * ∑ _a ∈ Finset.Ico 1 m, B := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro a ha
          rw [norm_mul, hc a ha, one_mul]
          exact hW a ha
    _ = ((m - 1 : ℝ) / (m : ℝ)) * B := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          rw [Nat.cast_sub hm, Nat.cast_one]
          ring

end ModMFpCorrelation
