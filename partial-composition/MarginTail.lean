module

public import MarginWalk

@[expose] public section
noncomputable section
namespace PartialComposition.MarginWalk

/-- A tilt by (1+t)^(-z) contracts by exactly 1-t²/2 per step.
    The same tilt works at t=0 and at the degenerate law t=1. -/
lemma tilted {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (n : ℕ) (z : ℤ) :
    1 - walk n z t ≤ 2*(1-t^2/2)^n * (1+t)^(-z) := by
  induction n generalizing z with
  | zero =>
    rw [walk,pow_zero,mul_one]
    by_cases hz : 0 < z
    · rw [verdict,ite_eq_left hz,sub_self]; positivity
    have h : 1 ≤ (1+t)^(-z) := one_le_zpow₀ (by linarith) (by omega)
    rw [verdict,ite_eq_right hz]
    split <;> linarith
  | succ n ih =>
    have nz : 1+t ≠ 0 := by positivity
    have u := mul_le_mul_of_nonneg_left (ih (z+1)) (by linarith : 0 ≤ (1+t)/2)
    have v := mul_le_mul_of_nonneg_left (ih (z-1)) (by linarith : 0 ≤ (1-t)/2)
    rw [show -(z+1) = -z-1 by omega,zpow_sub_one₀ nz,← div_eq_mul_inv] at u
    rw [show -(z-1) = -z+1 by omega,zpow_add_one₀ nz] at v
    rw [walk,pow_succ]
    have eq : (1+t)/2 * (2*(1-t^2/2)^n * ((1+t)^(-z)/(1+t))) =
        (1-t^2/2)^n * (1+t)^(-z) := by field_simp
    rw [eq] at u
    linarith only [u,v]

lemma tail {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (n : ℕ) :
    |1 - majority n t| ≤ 2*(1-t^2/2)^n := by
  have h := (abs_le.mp (bounded n 0 (show |t| ≤ 1 by rwa [abs_of_nonneg lo]))).2
  rw [majority,abs_of_nonneg (sub_nonneg.mpr h)]
  simpa only [neg_zero,zpow_zero,mul_one] using tilted lo hi n 0

/-- The general majority conversion of Section 1, with the stated
    threshold on the number of votes. -/
lemma sufficient {a t : ℝ} (ha : 0 < a) (lo : a ≤ t) (hi : t ≤ 1) {n : ℕ}
    (hn : 3/a^2 ≤ n) : 1/3 ≤ majority n t := by
  have hp := ha.trans_le lo
  have m : 3 ≤ (n:ℝ)*t^2 := ((div_le_iff₀ (by positivity : 0 < a^2)).mp hn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le lo _) (by positivity))
  have h : (1-t^2/2)^n ≤ (1:ℝ)/3 := by
    calc
      _ ≤ (Real.exp (-(t^2/2)))^n := pow_le_pow_left₀ (by nlinarith)
        (by linarith only [Real.add_one_le_exp (-(t^2/2))]) _
      _ = Real.exp (-((n:ℝ)*t^2/2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
        rw [Real.exp_neg,← one_div,one_div_le_one_div (Real.exp_pos _) (by norm_num)]
        refine le_trans (b:=Real.exp (3*(1/2))) ?_ (Real.exp_le_exp.mpr (by linarith))
        have h3 := Real.exp_nat_mul (1/2:ℝ) 3
        push_cast at h3
        rw [h3]
        exact le_trans (b:=((1:ℝ)/2+1)^3) (by norm_num)
          (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _)
  linarith only [h,(abs_le.mp (tail hp.le hi n)).2]

end PartialComposition.MarginWalk
