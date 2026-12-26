module

public import Mathlib

@[expose] public section

namespace PachSelection

open Filter Topology MeasureTheory Real

/-- The volume of the closed Euclidean unit ball in dimension `k`. -/
noncomputable def ballKappa (k : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal

theorem ballKappa_eq {k : ℕ} (hk : 0 < k) :
    ballKappa k = √π ^ k / Gamma ((k : ℝ) / 2 + 1) := by
  let : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  simp only [ballKappa, EuclideanSpace.volume_closedBall, Fintype.card_fin,
    ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

theorem ballKappa_pos {k : ℕ} (hk : 0 < k) : 0 < ballKappa k := by
  rw [ballKappa_eq hk]
  positivity

/-- A two-dimensional step avoids separate asymptotics for the two parities. -/
theorem ballKappa_step {k : ℕ} (hk : 0 < k) :
    ballKappa (k + 2) * ((k : ℝ) + 2) = 2 * π * ballKappa k := by
  rw [ballKappa_eq (by omega : 0 < k + 2), ballKappa_eq hk, pow_add, sq_sqrt pi_nonneg]
  push_cast
  rw [show ((k : ℝ) + 2) / 2 = (k : ℝ) / 2 + 1 by ring,
    Gamma_add_one (by positivity : (k : ℝ) / 2 + 1 ≠ 0)]
  have hg : 0 < Gamma ((k : ℝ) / 2 + 1) := by positivity
  field_simp

private noncomputable def den (k : ℕ) := (k.factorial : ℝ) * ballKappa k

private theorem den_pos {k : ℕ} (hk : 0 < k) : 0 < den k :=
  mul_pos (by exact_mod_cast Nat.factorial_pos k) (ballKappa_pos hk)

private theorem den_step {k : ℕ} (hk : 0 < k) :
    den (k + 2) = den k * (2 * π) * ((k : ℝ) + 1) := by
  unfold den
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  linear_combination ((k : ℝ) + 1) * (k.factorial : ℝ) * ballKappa_step hk

private noncomputable def mainLog (x : ℝ) := x / 2 * (1 - log (2 * π) - log x)

private theorem log_increment {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    x * (log (x+h) - log x) ≤ h ∧ h ≤ (x+h) * (log (x+h) - log x) := by
  have hp := add_pos hx hh
  rw [← log_div hp.ne' hx.ne']
  constructor
  · calc
      _ ≤ x * ((x+h)/x - 1) := mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (div_pos hp hx)) hx.le
      _ = h := by field_simp; ring
  · calc
      h = (x+h) * (1 - ((x+h)/x)⁻¹) := by rw [inv_div]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos hp hx)) hp.le

private noncomputable def errorTerm (k : ℕ) := log (den k) + mainLog k

private theorem error_step {k : ℕ} (hk : 0 < k) :
    |errorTerm (k+2) - errorTerm k| ≤ log ((k : ℝ) + 2) - log k := by
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  have ha := log_increment hx (by norm_num : (0 : ℝ) < 2)
  have hb := Real.log_le_log hx (by linarith : (k : ℝ) ≤ k + 1)
  have hc := Real.log_le_log (by positivity : (0 : ℝ) < k + 1) (by linarith : (k : ℝ) + 1 ≤ k + 2)
  unfold errorTerm mainLog
  rw [den_step hk, log_mul (mul_pos (den_pos hk) (by positivity : 0 < 2 * π)).ne' (by positivity),
    log_mul (den_pos hk).ne' (by positivity)]
  push_cast
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2, hb, hc]

/-- Logarithmic remainder for the actual factorial times unit-ball volume. -/
theorem factorial_ball_log_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
    |log ((k.factorial : ℝ) * ballKappa k) +
      (k : ℝ) / 2 * (1 - log (2 * π) - log k)| ≤ C + log k := by
  let C := |errorTerm 1| + |errorTerm 2|
  refine ⟨C, by unfold C; positivity, ?_⟩
  suffices h : ∀ n : ℕ, |errorTerm (n+1)| ≤ C + log ((n+1 : ℕ) : ℝ) by
    rintro (_ | k) hk
    · omega
    · exact h k
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [C]
  | one =>
    have hl : 0 ≤ log ((2 : ℕ) : ℝ) := log_nonneg (by norm_num)
    exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_right hl)
  | more n ih _ =>
    have hs := error_step (Nat.succ_pos n)
    have ht := abs_add_le (errorTerm (n+1+2) - errorTerm (n+1)) (errorTerm (n+1))
    rw [sub_add_cancel] at ht
    change |errorTerm (n+1+2)| ≤ C + log ((n+1+2 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [ht, hs, ih]

/-- Turn a power saving for the logarithm into convergence of the normalized root. -/
theorem normalized_root_limit {c : ℕ → ℝ} {ν C : ℝ} (hν : 0 < ν)
    (hc : ∀ᶠ k in atTop, 0 < c k)
    (herr : ∀ᶠ k : ℕ in atTop,
      |log (c k) - (k : ℝ) / 2 * log (exp 1 / (2 * π * k))| ≤ C * (k : ℝ) ^ (1 - ν)) :
    Tendsto (fun k : ℕ => √(k : ℝ) * c k ^ (1 / (k : ℝ))) atTop
      (𝓝 (√(exp 1 / (2 * π)))) := by
  let e (k : ℕ) := (log (c k) - (k : ℝ) / 2 * log (exp 1 / (2 * π * k))) / k
  have hz : Tendsto (fun k : ℕ => C * (k : ℝ) ^ (-ν)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hν).comp tendsto_natCast_atTop_atTop).const_mul C
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hz.neg) hz
    all_goals
      filter_upwards [herr, eventually_gt_atTop 0] with k h hk
      have hx : (0 : ℝ) < k := by exact_mod_cast hk
      have hd := div_le_div_of_nonneg_right h hx.le
      rw [mul_div_assoc, ← rpow_sub_one hx.ne', show 1 - ν - 1 = -ν by ring] at hd
      have ha : |e k| ≤ C * (k : ℝ) ^ (-ν) := by
        unfold e
        rwa [abs_div, abs_of_pos hx]
      first | exact (abs_le.mp ha).1 | exact (abs_le.mp ha).2
  have ht := (he.add_const (log (exp 1 / (2 * π)) / 2)).rexp
  rw [zero_add, exp_half, exp_log (by positivity)] at ht
  apply ht.congr'
  filter_upwards [hc, eventually_gt_atTop 0] with k hp hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  change exp (e k + log (exp 1 / (2 * π)) / 2) = _
  rw [← exp_log (by positivity : 0 < √(k : ℝ) * c k ^ (1 / (k : ℝ))),
    log_mul (by positivity) (by positivity), log_sqrt hx.le, log_rpow hp]
  congr 1
  unfold e
  rw [div_mul_eq_div_div (exp 1) (2 * π) (k : ℝ), log_div (by positivity) hx.ne']
  field_simp
  ring

private theorem mainLog_eq {k : ℕ} (hk : 0 < k) :
    mainLog k = (k : ℝ) / 2 * log (exp 1 / (2 * π * k)) := by
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  rw [log_div (by positivity) (by positivity), log_exp, log_mul (by positivity) hx.ne']
  unfold mainLog
  ring

/-- From the geometric estimates of Theorems 2 and 7 to the logarithmic error in
Theorem 1. The two ball volumes here are in *different* dimensions. -/
theorem log_rate_of_selection_bounds {c : ℕ → ℝ} {ν A : ℝ} (hν : ν < 1) (hA : 0 ≤ A)
    (hl : ∀ᶠ k : ℕ in atTop, exp (-(A * ((k : ℝ) + 1) ^ (1 - ν))) /
      ((k.factorial : ℝ) * ballKappa (k+1)) ≤ c k)
    (hu : ∀ᶠ k : ℕ in atTop, c k ≤ √((k : ℝ) + 1) /
      ((k.factorial : ℝ) * ballKappa k) * ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2)) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      |log (c k) - (k : ℝ) / 2 * log (exp 1 / (2 * π * k))| ≤ C * (k : ℝ) ^ (1 - ν) := by
  obtain ⟨D, hD, hd⟩ := factorial_ball_log_bound
  let r := 1 - ν
  have hr : 0 < r := sub_pos.mpr hν
  refine ⟨A * 2 ^ r + D + |log (2 * π)| + 4, ?_⟩
  have hlog := ((isLittleO_log_rpow_atTop hr).def (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hl, hu, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually hlog] with k hlo hup hk hlogk
  have hx : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  have hkp : 0 < k := hk
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ r := one_le_rpow hx hr.le
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (log_nonneg hx),
    abs_of_nonneg (rpow_nonneg hp.le r)] at hlogk
  have hi := (log_increment hp (by norm_num : (0 : ℝ) < 1)).1
  have hm := Real.log_le_log hp (show (k : ℝ) ≤ k + 1 by linarith)
  have hj : log ((k : ℝ) + 1) ≤ log k + 1 := by
    nlinarith only [hi, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hm)]
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hb := ballKappa_pos hkp
  have hb' := ballKappa_pos (Nat.succ_pos k)
  have hsmall := Real.log_le_log (div_pos (exp_pos _) (mul_pos hf hb')) hlo
  rw [log_div (by positivity) (by positivity), log_exp] at hsmall
  have hlarge := Real.log_le_log (lt_of_lt_of_le (div_pos (exp_pos _) (mul_pos hf hb')) hlo)
    (hup.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
        (by positivity))))
  rw [log_div (by positivity) (by positivity), log_sqrt (by positivity)] at hlarge
  have hnext := (abs_le.mp (hd (k+1) (Nat.succ_pos k))).2
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc,
    log_mul (by positivity) (by positivity)] at hnext
  have hpow : A * ((k : ℝ) + 1) ^ r ≤ A * 2 ^ r * (k : ℝ) ^ r := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hp.le]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by linarith) hr.le) hA
  have hcost := mul_le_mul_of_nonneg_left h1 (add_nonneg hD (abs_nonneg (log (2 * π))))
  have hnow := (abs_le.mp (hd k hkp)).1
  rw [← mainLog_eq hkp, abs_le]
  unfold mainLog
  change -(A * ((k : ℝ) + 1) ^ r) - _ ≤ _ at hsmall
  change -(_ * (k : ℝ) ^ r) ≤ _ ∧ _ ≤ _ * (k : ℝ) ^ r
  constructor
  · linarith only [hnext, hsmall, hi, hj, hpow, hcost, hlogk, h1,
      le_abs_self (log (2 * π)), abs_nonneg (log (2 * π))]
  · have hnon := mul_nonneg (mul_nonneg hA (by positivity : (0 : ℝ) ≤ 2 ^ r))
      (rpow_nonneg hp.le r)
    linarith only [hnow, hlarge, hj, hcost, hlogk, h1, hnon, abs_nonneg (log (2 * π))]

/-- The unrestricted normalized-root conclusion once the two geometric bounds
hold eventually. No a priori positivity of the candidate sequence is assumed. -/
theorem limit_of_selection_bounds {c : ℕ → ℝ} {ν A : ℝ} (hν : 0 < ν) (hν' : ν < 1)
    (hA : 0 ≤ A)
    (hl : ∀ᶠ k : ℕ in atTop, exp (-(A * ((k : ℝ) + 1) ^ (1 - ν))) /
      ((k.factorial : ℝ) * ballKappa (k+1)) ≤ c k)
    (hu : ∀ᶠ k : ℕ in atTop, c k ≤ √((k : ℝ) + 1) /
      ((k.factorial : ℝ) * ballKappa k) * ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2)) :
    Tendsto (fun k : ℕ => √(k : ℝ) * c k ^ (1 / (k : ℝ))) atTop
      (𝓝 (√(exp 1 / (2 * π)))) := by
  obtain ⟨_, herr⟩ := log_rate_of_selection_bounds hν' hA hl hu
  refine normalized_root_limit hν ?_ herr
  filter_upwards [hl] with k hk
  exact lt_of_lt_of_le (div_pos (exp_pos _) (mul_pos
    (by exact_mod_cast Nat.factorial_pos k) (ballKappa_pos (Nat.succ_pos k)))) hk

end PachSelection
