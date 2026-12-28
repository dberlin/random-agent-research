module

public import Parameters
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! The numerical conclusions of Theorems 1 and 3, including zero leakage. -/
namespace LeakyCovers
open Real

private lemma scaleOne {A : ℝ} (hA : 1 ≤ A) : 1 ≤ logb 2 (2+A) := by
  simpa using logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) ≤ 2+A by linarith)

private lemma logTwoHalf : 1/2 < log 2 := by linarith [Real.log_two_gt_d9]

/-- The integer number of draws, with the reciprocal logarithm interpreted as zero
at zero leakage as in Theorem 1. -/
theorem drawRates {A ρ : ℝ} (hA : 1 ≤ A) (hρ : 0 ≤ ρ ∧ ρ ≤ 1/2) :
    1 ≤ (draws A ρ : ℝ) ∧ (draws A ρ : ℝ) ≤ 49 * logb 2 (2+A) ∧
    (draws A ρ : ℝ) ≤ 1 + 192 * logb 2 (2+A) / logb 2 (1/ρ) := by
  let L := logb 2 (2+A)
  have hL : 1 ≤ L := scaleOne hA
  have l2 : 0 < log 2 := by linarith [logTwoHalf]
  have lp : 0 < log (24*A) := log_pos (by linarith)
  have big : log (24*A) ≤ 4 * L * log 2 := by
    have hq : 24*A ≤ (2+A)^4 := by
      have sq : 6*A ≤ (2+A)^2 := by nlinarith [sq_nonneg (A-1)]
      nlinarith [show 4 ≤ (2+A)^2 by nlinarith, show 0 ≤ (2+A)^2 by positivity]
    have hh := log_le_log (by linarith : 0 < 24*A) hq
    rw [log_pow] at hh
    dsimp [L, logb]
    rw [mul_assoc, div_mul_cancel₀ _ l2.ne']
    norm_num at hh ⊢
    exact hh
  have ceil (x : ℝ) (hx : 0 < x) : 1 ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) ≤ x+1 := by
    exact ⟨by exact_mod_cast (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hx)), (Nat.ceil_lt_add_one hx.le).le⟩
  by_cases zero : ρ = 0
  · simp [draws, zero, logb_zero]
    linarith [scaleOne hA]
  have pos := lt_of_le_of_ne hρ.1 (Ne.symm zero)
  have inv : 2 ≤ 1/ρ := (le_div_iff₀ pos).mpr (by linarith [hρ.2])
  have den : 1 ≤ logb 2 (1/ρ) := by
    simpa using logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) inv
  have dp : 0 < logb 2 (1/ρ) := by linarith
  by_cases small : ρ ≤ 1/16
  · simp only [draws, zero, small, ↓reduceIte]
    have q : 4 ≤ 1/(4*ρ) := (le_div_iff₀ (by positivity : 0 < 4*ρ)).mpr (by linarith)
    have eq : log (1/ρ) = log (1/(4*ρ)) + log 4 := by
      rw [← log_mul (by positivity) (by norm_num), show 1/(4*ρ)*4 = 1/ρ by field_simp]
    have lo := log_le_log (by norm_num : (0:ℝ) < 4) q
    have qp := log_pos (show 1 < 1/(4*ρ) by linarith)
    have c := ceil _ (div_pos lp qp)
    have bound : log (24*A) / log (1/(4*ρ)) * logb 2 (1/ρ) ≤ 8*L := by
      rw [logb, div_mul_div_comm, div_le_iff₀ (by positivity)]
      calc
        _ ≤ (4 * L * log 2) * (2 * log (1/(4*ρ))) :=
          mul_le_mul big (by linarith) (log_pos (by linarith : 1 < 1/ρ)).le (by linarith)
        _ = _ := by ring
    have b := (le_mul_of_one_le_right (div_pos lp qp).le den).trans bound
    refine ⟨c.1, by change _ ≤ 49 * L; linarith [c.2], ?_⟩
    rw [← sub_le_iff_le_add', le_div_iff₀ dp]
    change _ ≤ 192 * L
    linarith [mul_le_mul_of_nonneg_right c.2 dp.le]
  · simp only [draws, zero, small, ↓reduceIte]
    have c := ceil _ (show 0 < 12 * log (24*A) by positivity)
    have up : (⌈12 * log (24*A)⌉₊ : ℝ) ≤ 48*L+1 := by
      have := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
        (show 0 ≤ 4*L by linarith)
      linarith [c.2]
    have top : logb 2 (1/ρ) ≤ 4 := by
      have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by linarith : 0 < 1/ρ)
        (show 1/ρ ≤ (2:ℝ)^4 by rw [div_le_iff₀ pos]; linarith)
      simpa [logb_pow] using h
    refine ⟨c.1, by change _ ≤ 49 * L; linarith, ?_⟩
    apply up.trans
    rw [add_comm, add_le_add_iff_left, le_div_iff₀ dp]
    change _ ≤ 192 * L
    linarith [mul_le_mul_of_nonneg_left top (show 0 ≤ L by linarith)]

theorem logLeafBound (A ρ : ℝ) (r M : ℕ) (hA : 1 ≤ A) (hρ : 0 ≤ ρ ∧ ρ ≤ 1/2)
    (hr : (r : ℝ) ≤ 2*A^2) (hm : 0 < M)
    (hs : (M : ℝ) ≤ A ^ exponentD A ρ * (((r : ℝ)+1) * (17/16 : ℝ)^exponentD A ρ)^budgetB A) :
    logb 2 M ≤ 95 * (draws A ρ : ℝ) * (logb 2 (2+A))^2 := by
  let L := logb 2 (2+A)
  let k := (draws A ρ : ℝ)
  let D := exponentD A ρ
  have hl : 1 ≤ L := scaleOne hA
  have hk : 1 ≤ k := (drawRates hA hρ).1
  have lp : 0 < L := by linarith
  have ap : 0 < A := by linarith
  have ha := log_nonneg hA
  have two := logTwoHalf
  have h2 : 0 < log 2 := by linarith
  have a : logb 2 A ≤ L := logb_le_logb_of_le (by norm_num) ap (by linarith)
  have d : D ≤ 32*k*L := by
    have uu := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity : 0 < 4*A)
      (show 4*A ≤ (2+A)^2 by nlinarith)
    rw [logb_pow] at uu
    norm_num at uu
    rw [show D = 16*k*logb 2 (4*A) by unfold D exponentD k logb; ring]
    change _ ≤ 32*k*logb 2 (2+A)
    linarith [mul_le_mul_of_nonneg_left uu (show 0 ≤ k by linarith)]
  have dp : 0 ≤ D := by
    have := log_nonneg (show 1 ≤ 4*A by linarith)
    unfold D exponentD
    positivity
  have small := log_le_sub_one_of_pos (show (0:ℝ) < 17/16 by norm_num)
  have gap : 0 < log 2/4 - log (17/16) := by linarith
  have bb : (budgetB A : ℝ) ≤ 9*L := by
    have bound : log A / (log 2/4 - log (17/16)) ≤ 8*L := by
      have haL : log A ≤ L * log 2 := (div_le_iff₀ h2).mp a
      rw [div_le_iff₀ gap]
      linarith [mul_le_mul_of_nonneg_left
        (show log 2 ≤ 8 * (log 2/4 - log (17/16)) by linarith) lp.le]
    unfold budgetB
    push_cast
    linarith [Nat.floor_le (div_nonneg ha gap.le)]
  have rb : logb 2 ((r : ℝ)+1) ≤ 3*L := by
    have r' : (r:ℝ)+1 ≤ (2+A)^3 := by nlinarith [show 0 ≤ A^3 by positivity]
    have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) r'
    rw [logb_pow] at h
    norm_num at h
    exact h
  have step : logb 2 (17/16) ≤ 1/8 := (div_le_iff₀ h2).mpr (by linarith)
  have cost := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hs
  rw [logb_mul (by positivity) (by positivity), logb_rpow_eq_mul_logb_of_pos ap,
    logb_pow, logb_mul (by positivity) (by positivity),
    logb_rpow_eq_mul_logb_of_pos (by norm_num : (0:ℝ) < 17/16)] at cost
  apply cost.trans
  have x : D * logb 2 A ≤ 32*k*L*L :=
    (mul_le_mul_of_nonneg_left a dp).trans (mul_le_mul_of_nonneg_right d lp.le)
  have y : logb 2 ((r:ℝ)+1) + D * logb 2 (17/16) ≤ 7*k*L := by
    linarith [mul_le_mul_of_nonneg_left step dp, mul_le_mul_of_nonneg_right hk lp.le]
  apply (add_le_add x ((mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (budgetB A))).trans
    (mul_le_mul_of_nonneg_right bb (by positivity)))).trans
  change _ ≤ 95*k*L^2
  exact le_of_eq (by ring)

theorem expectedRate (s : ℝ) (M : ℕ) (hs : 1 ≤ 3/2*s)
    (h : logb 2 M ≤ 95 * (draws (3/2*s) (1/2) : ℝ) * (logb 2 (2+3/2*s))^2) :
    logb 2 M ≤ 4655 * (logb 2 (2+3/2*s))^3 ∧ logb 2 M ≤ 37240 * (logb 2 (2+s))^3 := by
  have rate := (drawRates hs (show (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 ≤ 1/2 by norm_num)).2.1
  have first := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left rate (by norm_num : (0:ℝ) ≤ 95)) (sq_nonneg _))
  have hh : logb 2 M ≤ 4655 * (logb 2 (2+3/2*s))^3 := first.trans_eq (by ring)
  have scale := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by linarith : 0 < 2+3/2*s)
    (show 2+3/2*s ≤ (2+s)^2 by nlinarith)
  rw [logb_pow] at scale
  norm_num at scale
  have low : 0 ≤ logb 2 (2+3/2*s) := by linarith [scaleOne hs]
  exact ⟨hh, hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low scale 3)
    (by norm_num : (0:ℝ) ≤ 4655)).trans_eq (by ring))⟩

end LeakyCovers
