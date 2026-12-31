module

public import EntropySeries

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Series
open Filter

variable {s t u η : ℝ}

private theorem tiny_log (he : 0 < η) {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ η*y + 1/η := by
  have scaled := Real.log_le_sub_one_of_pos (mul_pos he hy)
  rw [Real.log_mul he.ne' hy.ne'] at scaled
  have inv := Real.log_le_sub_one_of_pos (one_div_pos.mpr he)
  rw [one_div,Real.log_inv] at inv
  rw [one_div]
  linarith

private theorem tiny_root (he : 0 < η) {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt y ≤ η*y + 1/η := by
  apply le_of_mul_le_mul_left _ he
  rw [mul_add,mul_one_div_cancel he.ne']
  nlinarith [sq_nonneg (η*Real.sqrt y-1),
    congrArg (fun z => η^2*z) (Real.sq_sqrt hy),mul_nonneg he.le (Real.sqrt_nonneg y)]

theorem log_two : 1/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

/-- One estimate covers the secondary terms in both counting bounds.
    In particular u need only be small relative to s, not bounded by a
    fixed, preselected function of s. -/
theorem remainder (he : 0 < η) (small : η ≤ 1) (size : 1/η ≤ η*s)
    (ht : 1 ≤ t) (up : t ≤ 2*s) (hu : 1 ≤ u) (arity : u ≤ η^2*s) :
    u*(2+Real.log ((t+u)/u)) ≤ 6*(η*s) ∧
    Real.log u+Real.log t+Real.log (t+1)+1+2*Real.sqrt (2*t) ≤ 23*(η*s) := by
  have sp : 0 < s := by linarith
  have tp : 0 < t := by linarith
  have uv : 0 < u := by linarith
  have paid : u ≤ η*s := arity.trans (mul_le_mul_of_nonneg_right (by nlinarith) sp.le)
  have us := paid.trans (mul_le_of_le_one_left sp.le small)
  have cutoff : 1 ≤ η*s := hu.trans paid
  have tiny {y : ℝ} (py : 0 < y) (lim : y ≤ 3*s) : Real.log y ≤ 4*(η*s) := by
    linarith only [tiny_log he py,size,mul_le_mul_of_nonneg_left lim he.le]
  constructor
  · have main := mul_le_mul_of_nonneg_left (tiny_log he (show 0 < (t+u)/u by positivity)) uv.le
    rw [mul_add,mul_left_comm u η,mul_div_cancel₀ _ uv.ne',mul_one_div] at main
    have rest : u/η ≤ η*s := (div_le_iff₀ he).mpr (arity.trans_eq (by ring))
    linarith only [main,rest,paid,mul_le_mul_of_nonneg_left (show t+u ≤ 3*s by linarith) he.le]
  · have c : 1 ≤ s := hu.trans us
    linarith only [tiny uv (by linarith),tiny tp (by linarith),
      tiny (show 0 < t+1 by positivity) (by linarith),cutoff,tiny_root he (show 0 ≤ 2*t by positivity),
      mul_le_mul_of_nonneg_left up he.le,size]

def budget (c : ℝ) (s : ℕ) := ⌊(s:ℝ) + c*s/Real.log s⌋₊

/-- The floor is taken after the correction c*s/log s, also for c<0. -/
theorem moving_budget (c : ℝ) (he : 0 < η) (small : η ≤ 1/2) :
    ∀ᶠ s : ℕ in atTop, 1 ≤ budget c s ∧ (budget c s:ℝ) ≤ 2*s ∧
      (budget c s:ℝ)*Real.log (budget c s)+(Real.log 4-1)*budget c s ≤
      (s:ℝ)*Real.log s + (Real.log 4-1+c)*s + 5*(η*s) := by
  have growth : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [growth.eventually_gt_atTop (|c|/η),eventually_ge_atTop 4] with n high big
  let s : ℝ := n
  let t : ℝ := budget c n
  have large : 4 ≤ s := by
    change 4 ≤ (n : ℝ)
    exact_mod_cast big
  have sp : 0 < s := by linarith
  have lp : 0 < Real.log s := lt_of_le_of_lt (by positivity) high
  have gap : |c| < Real.log s * η := (div_lt_iff₀ he).mp high
  have upper : c*s/Real.log s ≤ η*s := (div_le_iff₀ lp).mpr (by
    linarith only [mul_le_mul_of_nonneg_right ((le_abs_self c).trans gap.le) sp.le])
  have lower : -(η*s) ≤ c*s/Real.log s := (le_div_iff₀ lp).mpr (by
    linarith only [mul_le_mul_of_nonneg_right (neg_le.mp ((neg_le_abs c).trans gap.le)) sp.le])
  have ok : 1 ≤ s+c*s/Real.log s := by nlinarith
  have floor : t ≤ s+c*s/Real.log s := Nat.floor_le (by linarith)
  have one : 1 ≤ budget c n := Nat.le_floor (by simpa using ok)
  have tp : 0 < t := Nat.cast_pos.mpr one
  have cap : t ≤ 2*s := by nlinarith
  have ratio : t/s ≤ 1+η := (div_le_iff₀ sp).mpr (by linarith)
  have lt : Real.log t ≤ Real.log s+η := by
    have h := Real.log_le_sub_one_of_pos (div_pos tp sp)
    rw [Real.log_div tp.ne' sp.ne'] at h
    linarith
  have main := mul_le_mul_of_nonneg_right floor lp.le
  rw [add_mul,div_mul_cancel₀ _ lp.ne'] at main
  have four : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have fixed : (Real.log 4-1)*t ≤ (Real.log 4-1)*s + 3*(η*s) := by
    have step := mul_le_mul_of_nonneg_left (show t ≤ s+η*s by linarith)
      (show 0 ≤ Real.log 4-1 by linarith [log_two])
    have bound := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith only [step,mul_le_mul_of_nonneg_right (show Real.log 4-1 ≤ 3 by linarith)
      (mul_nonneg he.le sp.le)]
  refine ⟨one,cap,?_⟩
  change t*Real.log t+(Real.log 4-1)*t ≤ s*Real.log s+(Real.log 4-1+c)*s+5*(η*s)
  linarith only [main,fixed,mul_le_mul_of_nonneg_left lt tp.le,mul_le_mul_of_nonneg_left cap he.le]

end Multi.UnorderedGap.Series
