module

public import CountDefinitions
public import TiltRadiusComparison

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace GaussianOrthoplex.Count

variable {u t : ℝ}

private theorem pdf_deriv (t : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
  have hd := (hasDerivAt_tiltWeight 0 t).const_mul (gaussianPDFReal 0 1 0)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall standard_pdf_exp)
  rw [standard_pdf_exp t]
  unfold tiltWeight
  ring

theorem p_deriv (ht : 0 < t) :
    HasDerivAt p (p t * ((1 - p t) / t - t)) t := by
  have hq : 0 < q t := standard_mass_pos t ht
  have hd : HasDerivAt q (2 * gaussianPDFReal 0 1 t) t := standard_mass_hasDerivAt t ht
  have hn := ((hasDerivAt_id' t).const_mul 2).fun_mul (pdf_deriv t)
  refine (hn.fun_div hd hq.ne').congr_deriv ?_
  unfold p
  field_simp
  ring

theorem w_deriv (ht : 0 < t) :
    HasDerivAt w (p t * ((1 - p t) / t - t) * (1 - 2 * p t)) t := by
  have hp := p_deriv ht
  exact (hp.fun_mul (hp.const_sub 1)).congr_deriv (by ring)

theorem p_pos (ht : 0 < t) : 0 < p t :=
  div_pos (mul_pos (mul_pos zero_lt_two ht) (gaussianPDFReal_pos 0 1 t one_ne_zero))
    (standard_mass_pos t ht)

theorem one_sub_p (ht : 0 < t) : 1 - p t = tiltMean t 0 (fun x => x ^ 2) := by
  rw [tiltMean_zero_sq_boundary ht, p, q, standard_mass_exp ht, standard_pdf_exp t]
  change 1 - 2 * t * (gaussianPDFReal 0 1 0 * tiltWeight 0 t) /
    (gaussianPDFReal 0 1 0 * tiltIntegral t 0 (fun _ => 1)) = _
  have hg := gaussianPDFReal_pos 0 1 0 one_ne_zero
  rw [mul_left_comm (2 * t) (gaussianPDFReal 0 1 0), mul_div_mul_left _ _ hg.ne']

theorem p_lt_one (ht : 0 < t) : p t < 1 := by
  rw [← sub_pos, one_sub_p ht]
  exact tiltMean_zero_sq_pos ht

theorem w_pos (ht : 0 < t) : 0 < w t := mul_pos (p_pos ht) (sub_pos.mpr (p_lt_one ht))

theorem w_le_quarter (t : ℝ) : w t ≤ 1 / 4 := by
  unfold w
  nlinarith only [sq_nonneg (p t - 1 / 2)]

theorem root_pos (hu : -1 < u) (ht : 0 < t) : 0 < 1 + 4 * u * w t := by
  nlinarith only [w_le_quarter t, mul_lt_mul_of_pos_right hu (w_pos ht)]

theorem b_gt_half (hu : -1 < u) (ht : 0 < t) : -1 / 2 < b u t := by
  unfold b
  linarith only [Real.sqrt_pos.2 (root_pos hu ht)]

theorem b_root (hu : -1 < u) (ht : 0 < t) : b u t + b u t ^ 2 = u * w t := by
  unfold b
  linear_combination (Real.sq_sqrt (root_pos hu ht).le) / 4

theorem b_deriv (hu : -1 < u) (ht : 0 < t) :
    HasDerivAt (b u) (u * (p t * ((1 - p t) / t - t) * (1 - 2 * p t)) /
      Real.sqrt (1 + 4 * u * w t)) t := by
  have hd := ((w_deriv ht).const_mul (4 * u)).const_add 1
  refine (((hd.sqrt (root_pos hu ht).ne').sub_const 1).div_const 2).congr_deriv ?_
  ring

theorem abs_b_le (hu : -1 < u) (ht : 0 < t) : |b u t| ≤ 2 * |u| * w t := by
  have he : |b u t| * (1 + b u t) = |u| * w t := by
    have h : b u t * (1 + b u t) = u * w t := by
      rw [← b_root hu ht]
      ring
    simpa only [abs_mul, abs_of_pos (w_pos ht),
      abs_of_pos (show 0 < 1 + b u t by linarith only [b_gt_half hu ht])] using congrArg abs h
  nlinarith only [he, mul_le_mul_of_nonneg_left (b_gt_half hu ht).le (abs_nonneg (b u t))]

end GaussianOrthoplex.Count
