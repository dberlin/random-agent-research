module

public import Fourier
public import Taylor
public import Machin
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Floor

@[expose] public section

namespace ThresholdCounting

/-- Reduction in `ℚ` works for negative turns as well. -/
lemma turn_fract_rat (x : ℚ) : turn ((Int.fract x : ℚ) : ℝ) = turn x := by
  rw [Rat.cast_fract, ← turn_period _ ⌊(x : ℝ)⌋, Int.fract_add_floor]

private lemma exp_imag_dist (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x-y| := by
  have e : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      (Complex.exp (Complex.I * ((x-y : ℝ) : ℂ)) - 1) * Complex.exp (Complex.I * y) := by
    rw [sub_one_mul, ← Complex.exp_add, ← mul_add, Complex.ofReal_sub, sub_add_cancel]
  rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := Real.abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

def rationalAngle (p : ℕ) (x : ℚ) : ℚ := 2 * machin p * Int.fract x

lemma rationalAngle_spec (p : ℕ) (x : ℚ) :
    |(rationalAngle p x : ℝ)| ≤ 7 ∧
    ‖turn x - Complex.exp (Complex.I * rationalAngle p x)‖ ≤ (1/2 : ℝ)^(p+4) := by
  let t : ℝ := ↑(Int.fract x)
  have ht : |t| ≤ 1 := by
    unfold t; rw [Rat.cast_fract, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have ha : (rationalAngle p x : ℝ) = 2 * (machin p : ℝ) * t := by
    unfold rationalAngle t; push_cast; rfl
  have h := machin_error p
  constructor
  · have hm : |(machin p : ℝ)| ≤ 7 / 2 := by
      have hp := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := p)
      rw [abs_le, pow_add] at h
      rw [abs_le]; constructor <;> linarith [Real.pi_lt_d2, Real.pi_pos]
    rw [ha, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)) ht
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · have e : turn x = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
      rw [← turn_fract_rat, turn]
      unfold t; push_cast; ring_nf
    rw [e, ← Complex.ofReal_ratCast]
    refine (exp_imag_dist _ _).trans ?_
    rw [ha, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_sub_comm Real.pi,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) ht
      (abs_nonneg _) (by positivity)).trans_eq (by rw [pow_succ]; ring)

/-- A rational approximation before the final scaling. -/
def rawTurn (p : ℕ) (x : ℚ) := imagTaylor p (rationalAngle p x)

lemma rawTurn_error (p : ℕ) (x : ℚ) :
    ‖turn x - phaseValue (rawTurn p x)‖ ≤ (1/2 : ℝ)^p / 4 := by
  obtain ⟨hx, he⟩ := rationalAngle_spec p x
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he (imagTaylor_error p _ hx)).trans ?_)
  rw [pow_add]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1/2) p]

/-- Scaling is rational and does not require evaluating a square root. -/
def shrinkPhase (δ : ℚ) (z : ℚ × ℚ) : ℚ × ℚ :=
  (z.1 / (1+δ), z.2 / (1+δ))

lemma shrinkPhase_spec {δ : ℚ} (hδ : 0 ≤ δ) (z : ℚ × ℚ) (u : ℂ) (hu : ‖u‖ = 1)
    (hz : ‖u - phaseValue z‖ ≤ δ) :
    ‖phaseValue (shrinkPhase δ z)‖ ≤ 1 ∧ ‖u - phaseValue (shrinkPhase δ z)‖ ≤ 2 * δ := by
  have hd : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hp : (0 : ℝ) < 1 + δ := by positivity
  have e : phaseValue (shrinkPhase δ z) = phaseValue z / ↑(1+δ : ℝ) := by
    simp only [phaseValue, shrinkPhase]; push_cast; ring
  have hb : ‖phaseValue (shrinkPhase δ z)‖ ≤ 1 := by
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_le_iff₀ hp]
    rw [norm_sub_rev] at hz
    linarith [norm_le_norm_sub_add (phaseValue z) u]
  refine ⟨hb, (norm_sub_le_norm_sub_add_norm_sub _ (phaseValue z) _).trans ?_⟩
  have hdiff : phaseValue z - phaseValue (shrinkPhase δ z) =
      (δ : ℂ) * phaseValue (shrinkPhase δ z) := by
    rw [sub_eq_iff_eq_add, ← add_one_mul, add_comm (δ : ℂ), e,
      ← Complex.ofReal_ratCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  rw [hdiff, norm_mul, Complex.norm_ratCast, abs_of_nonneg hd, two_mul]
  exact add_le_add hz (mul_le_of_le_one_right hd hb)

/-- A complex rational contraction for an arbitrary rational number of turns. -/
def rationalTurn (p : ℕ) (x : ℚ) : ℚ × ℚ :=
  shrinkPhase ((1/2)^p / 4) (rawTurn p x)

theorem rationalTurn_spec (p : ℕ) (x : ℚ) :
    ‖phaseValue (rationalTurn p x)‖ ≤ 1 ∧
    ‖turn x - phaseValue (rationalTurn p x)‖ ≤ (1/2 : ℝ)^p := by
  obtain ⟨hb, he⟩ := shrinkPhase_spec (δ := (1/2)^p / 4) (by positivity) (rawTurn p x)
    (turn x) (norm_turn _) (by push_cast; exact rawTurn_error p x)
  refine ⟨hb, he.trans ?_⟩
  push_cast; linarith [pow_pos (by norm_num : (0 : ℝ) < 1/2) p]

/-- One more than the binary logarithm of the rounded-up reciprocal. -/
def phasePrecision (δ : ℚ) : ℕ := Nat.log 2 ⌈1 / δ⌉₊ + 1

lemma phasePrecision_le {δ : ℚ} (hδ : 0 < δ) :
    (1 / 2 : ℝ) ^ phasePrecision δ ≤ δ := by
  have h : 1 / δ ≤ (2 : ℚ) ^ phasePrecision δ :=
    (Nat.le_ceil _).trans (by
      unfold phasePrecision
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌈1 / δ⌉₊).le)
  have h' : (1 / 2 : ℚ) ^ phasePrecision δ ≤ δ := by
    rw [div_pow, one_pow, div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hδ).mp h
  simpa using (Rat.cast_le (K := ℝ)).mpr h'

theorem rationalTurn_precision {δ : ℚ} (hδ : 0 < δ) (x : ℚ) :
    ‖phaseValue (rationalTurn (phasePrecision δ) x)‖ ≤ 1 ∧
    ‖turn x - phaseValue (rationalTurn (phasePrecision δ) x)‖ ≤ δ := by
  obtain ⟨hb, he⟩ := rationalTurn_spec (phasePrecision δ) x
  exact ⟨hb, he.trans (phasePrecision_le hδ)⟩

end ThresholdCounting
