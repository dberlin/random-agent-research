module

public import ExteriorConeRegions

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real MeasureTheory Set Filter ConeTransfer

variable {s : Strip} {n : ℕ} {x K : ℝ}

private lemma shifted_power_integral {a : ℝ} (ha : a < -1) :
    (∫ y in Ioi (0:ℝ), (1+y)^a) = -1/(a+1) := by
  have h := integral_add_left_eq_self (μ := volume) ((Ioi (1:ℝ)).indicator fun y => y^a) 1
  rw [integral_indicator measurableSet_Ioi,integral_Ioi_rpow_of_lt ha one_pos,one_rpow] at h
  rw [← h,← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [indicator]

/-- Drop the quadratic term in the kernel denominator and integrate the resulting power. -/
theorem mass_upper (hn : 2 < (n:ℝ)) (hx : 0 < x) :
    angularM n x ≤ 1/((1-2/(n:ℝ))*x) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hd : 0 < 1-2/(n:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr hn)
  have ha : -(n:ℝ)/2 < -1 := by linarith
  let g (y : ℝ) := (1+2*x/(n:ℝ)*y)^(-(n:ℝ)/2)
  have he : (∫ y in Ioi (0:ℝ), g y) = 1/((1-2/(n:ℝ))*x) := by
    have h := integral_comp_mul_left_Ioi (fun y : ℝ => (1+y)^(-(n:ℝ)/2)) 0
      (by positivity : 0 < 2*x/(n:ℝ))
    rw [mul_zero,shifted_power_integral ha,smul_eq_mul] at h
    refine h.trans ?_
    rw [inv_mul_eq_div,div_div,
      show (-(n:ℝ)/2+1)*(2*x/n) = -((1-2/n)*x) by field_simp; ring,neg_div_neg_eq]
  have hi : IntegrableOn g (Ioi 0) := Integrable.of_integral_ne_zero (by rw [he]; positivity)
  rw [angularM,← he]
  apply integral_mono_of_nonneg _ hi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    unfold g angularKernel
    apply rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    rw [div_mul_eq_mul_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg y)) hp.le)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  change 0 ≤ angularKernel n x y
  unfold angularKernel
  positivity

lemma exp_le_G (hn : 41 ≤ (n:ℝ)) (hx : x ∈ SignedTangent.band n) :
    exp (0.48*x^2) ≤ angularG₀ n x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hv : 0 < 1-x^2/(n:ℝ) := sub_pos.mpr
    ((div_lt_one hp).mpr (sub_pos.mp (SignedTangent.rad_pos hp hx)))
  have hc : 0.48 ≤ ((n:ℝ)-1)/(2*n) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [angularG₀,rpow_def_of_pos hv,exp_le_exp]
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg x)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonpos_right (log_le_sub_one_of_pos hv)
    (by linarith : -((n:ℝ)-1)/2 ≤ 0))
  ring

/-- Tail price before rounding its coefficient down to a constant on each strip. -/
theorem tangent_exp_lower (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n)
    (hx₀ : 0 < x) (hl : 0 ≤ L s n K) :
    L s n K*(1-2/(n:ℝ))*exp (0.48*x^2)*x ≤ tangentValue n (centerPrice s n K) x := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hn' : 1 < n := by exact_mod_cast (show 1 < (n:ℝ) by linarith)
  have hd : 0 < 1-2/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hm := (le_div_iff₀ (mul_pos hd hx₀)).mp (mass_upper (by linarith) hx₀)
  have hc : centerPrice s n K*(2*angularM n 0) = L s n K := by
    have := angularM_zero_pos hn'
    exact div_mul_cancel₀ _ (by positivity)
  apply (mul_le_mul_iff_right₀ (mass_pos_ray hn hx)).mp
  rw [Diagonal.tangent_exact hn hx,hc]
  calc
    _ = (angularM n x*((1-2/(n:ℝ))*x))*(L s n K*exp (0.48*x^2)) := by ring
    _ ≤ L s n K*exp (0.48*x^2) := mul_le_of_le_one_left (by positivity) hm
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_G hs.1 hx) hl

def tailL : Strip → ℝ
  | .first => 0.64
  | .second => 0.195
  | .third => 0.055

def tailSlope : Strip → ℝ
  | .first => 4
  | .second => 4.95
  | .third => 8

private lemma slope_le (s : Strip) : tailSlope s ≤ tailL s*0.95*exp (0.48*(rightCut s)^2) := by
  have hl : 0 ≤ tailL s := by cases s <;> norm_num [tailL]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg
    (by positivity : 0 ≤ 0.48*(rightCut s)^2) 10) (by positivity : 0 ≤ tailL s*0.95))
  cases s <;> norm_num [tailSlope,rightCut,tailL,Finset.sum_range_succ,Nat.factorial]

theorem tangent_lower (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n)
    (hx₀ : rightCut s ≤ x) (hl : tailL s ≤ L s n K) :
    tailSlope s*x ≤ tangentValue n (centerPrice s n K) x := by
  have ha : 0 < rightCut s := by cases s <;> norm_num [rightCut]
  have hb : 0 ≤ tailL s := by cases s <;> norm_num [tailL]
  have hp : 0 < (n:ℝ) := by linarith [hs.1]
  have hd : 0.95 ≤ 1-2/(n:ℝ) := by
    have : 2/(n:ℝ) ≤ 0.05 := (div_le_iff₀ hp).mpr (by linarith [hs.1])
    linarith
  have hl' := hb.trans hl
  have hx' := ha.trans_le hx₀
  refine le_trans (mul_le_mul_of_nonneg_right ((slope_le s).trans ?_) hx'.le)
    (tangent_exp_lower hs hx hx' hl')
  exact mul_le_mul (mul_le_mul hl hd (by norm_num) hl')
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hx₀ 2) (by norm_num)))
    (exp_pos _).le (mul_nonneg hl' (by linarith))

end SphericalCovering.AngularLoss.Exterior.C16.Cone
