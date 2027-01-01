module

public import FaceCutCDF

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.ChiThree
open Real Set MeasureTheory Spherical

def slope := 2*(√(2*π))⁻¹
lemma slope_pos : 0 < slope := by unfold slope; positivity
lemma slope_sq : slope^2 = 2/π := by
  rw [slope,mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

lemma success_tail {x : ℝ} (hx : x ≤ 0) : success x ≤ exp (-(x^2)/2)/2 := by
  let f := (Ioi (-x)).indicator normal
  let g := (Ioi (0:ℝ)).indicator normal
  have hf : success x = ∫ t, f (t+(-x)) := by
    rw [integral_add_right_eq_self f,cdf_mass]
    exact (integral_indicator measurableSet_Ioi).symm
  have hg : (∫ t, g t) = 1/2 := by
    rw [← success_zero,cdf_mass,neg_zero]
    exact integral_indicator measurableSet_Ioi
  rw [hf,div_eq_mul_one_div,← hg,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun t => ?_)
    ((show Integrable g from normal_int.indicator measurableSet_Ioi).const_mul _) (.of_forall fun t => ?_)
  · change 0 ≤ (Ioi (-x)).indicator normal (t+(-x))
    by_cases h : t+(-x) ∈ Ioi (-x)
    · rw [indicator_of_mem h]
      rw [normal_eq]
      positivity
    rw [indicator_of_notMem h]
  have he : t+(-x) ∈ Ioi (-x) ↔ t ∈ Ioi (0:ℝ) := by simp [mem_Ioi]
  by_cases h : t ∈ Ioi (0:ℝ)
  · change f (t + -x) ≤ exp (-(x^2)/2)*g t
    rw [show f (t + -x) = normal (t + -x) from indicator_of_mem (he.mpr h) _,
      show g t = normal t from indicator_of_mem h _,normal_eq,normal_eq,mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [mul_nonpos_of_nonneg_of_nonpos (le_of_lt (show 0 < t from h)) hx])) (by positivity)
  simp [f,g,h,he]

def tangentGap (y : ℝ) := exp (slope*y)/2-success y

lemma tangent_deriv (y : ℝ) : HasDerivAt tangentGap
    ((√(2*π))⁻¹*(exp (slope*y)-exp (-(y^2)/2))) y := by
  have hh := ((((hasDerivAt_id' y).const_mul slope).exp).div_const 2).sub (cdf_deriv y)
  refine hh.congr_deriv ?_
  rw [normal_eq,slope]; ring

theorem success_support (x : ℝ) : success x ≤ exp (slope*x)/2 := by
  have hz : tangentGap 0 = 0 := by simp [tangentGap,success_zero]
  rcases le_total 0 x with h|h
  · have hh : tangentGap 0 ≤ tangentGap x := by
      apply endpoint_comparison h
      intro y hy
      refine ⟨_,?_,tangent_deriv y⟩
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (exp_le_exp.mpr (by
        linarith only [sq_nonneg y,mul_nonneg slope_pos.le hy.1])))
    rw [hz] at hh
    exact sub_nonneg.mp hh
  rcases le_total x (-2*slope) with ht|ht
  · exact (success_tail h).trans (div_le_div_of_nonneg_right (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonpos_right ht h])) (by norm_num))
  have hh : -tangentGap x ≤ -tangentGap 0 := by
    apply endpoint_comparison (f := fun y => -tangentGap y) h
    intro y hy
    refine ⟨_,neg_nonneg.mpr ?_,(tangent_deriv y).neg⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonpos_right (ht.trans hy.1) hy.2])))
  rw [hz,neg_le_neg_iff] at hh
  exact sub_nonneg.mp hh

end PachSelection.Orthant.ChiThree
