module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Growth of the common coarse clock in Theorem 7. The exponent is fixed,
not the rank or the reciprocal precision. -/
@[expose] public section
namespace ThresholdCounting.Gcost
open Filter Real

/-- Applies to either guarded algorithm with the exponent in `rational_list_clock`
or `sparse_list_clock`. The two small-o hypotheses use natural logarithms. -/
theorem subexponential (N r : ℕ → ℕ) (ε : ℕ → ℚ) (p k E : ℕ)
    (hp : ∀ᶠ v in atTop, N v ≤ v ^ p)
    (he : ∀ᶠ v in atTop, 0 < ε v ∧ ε v ≤ 1)
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ v in atTop, (r v : ℝ) * log v ≤ δ * v)
    (hprec : ∀ δ : ℝ, 0 < δ → ∀ᶠ v in atTop, log ((1 / ε v : ℚ) : ℝ) ≤ δ * v)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ v in atTop, (((N v ^ (r v + k) + ⌈1 / ε v⌉₊) ^ E : ℕ) : ℝ) ≤ exp (η * v) := by
  let C : ℝ := (p : ℝ) + k * p + 2
  let δ := η / ((E : ℝ) * C + 1)
  have hc : 0 < C := by unfold C; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hl := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def hd
  filter_upwards [hp, he, hr δ hd, hprec δ hd, hl, eventually_ge_atTop 3]
    with v hn hε hrv hpr hlog hv
  have hv3 : (3 : ℝ) ≤ v := by exact_mod_cast hv
  have hv1 : (1 : ℝ) ≤ v := by linarith
  have hv0 : (0 : ℝ) < v := by linarith
  have hvlog : log (v : ℝ) ≤ δ * v := by
    have hh : |log (v : ℝ)| ≤ δ * |(v : ℝ)| := hlog
    rw [abs_of_nonneg (log_nonneg hv1), abs_of_pos hv0] at hh
    exact hh
  have h3 := (Real.log_le_log (by norm_num : (0:ℝ) < 3) hv3).trans hvlog
  let x : ℝ := ((1 / ε v : ℚ) : ℝ)
  have hx : 1 ≤ x := by
    unfold x
    exact_mod_cast (one_le_div hε.1).mpr hε.2
  have hx0 : 0 < x := by linarith
  have hceil : (⌈1 / ε v⌉₊ : ℝ) ≤ x + 1 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 1 / ε v from div_nonneg zero_le_one hε.1.le)).le
    unfold x
    exact_mod_cast this
  let y := ((v : ℝ) ^ p) ^ (r v + k)
  have hy : 1 ≤ y := one_le_pow₀ (one_le_pow₀ hv1)
  have hy0 : 0 < y := by linarith
  have hsum : ((N v ^ (r v + k) + ⌈1 / ε v⌉₊ : ℕ) : ℝ) ≤ 3 * y * x := by
    rw [Nat.cast_add]
    have hny : ((N v ^ (r v + k) : ℕ) : ℝ) ≤ y := by
      unfold y
      exact_mod_cast Nat.pow_le_pow_left hn (r v + k)
    nlinarith [le_mul_of_one_le_right hy0.le hx, le_mul_of_one_le_left hx0.le hy]
  have hbase : log (3 * y * x) ≤ C * (δ * v) := by
    rw [log_mul (by positivity) hx0.ne', log_mul (by norm_num) hy0.ne']
    change log x ≤ _ at hpr
    unfold y C
    rw [log_pow, log_pow, Nat.cast_add]
    linarith only [h3, hpr, mul_le_mul_of_nonneg_left hrv (Nat.cast_nonneg p),
      mul_le_mul_of_nonneg_left hvlog (show 0 ≤ (k : ℝ) * p by positivity)]
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hsum E).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (exp_pos _), log_pow, log_exp]
  have heq : ((E : ℝ) * C + 1) * δ = η := by unfold δ; field_simp
  linarith only [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg E),
    congrArg (fun z : ℝ => z * v) heq, mul_pos hd hv0]

#print axioms subexponential
end ThresholdCounting.Gcost
