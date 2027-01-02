module

public import ExteriorConeRegions
public import ExteriorConeMass

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real MeasureTheory Set SignedTangent ConeTransfer

variable {n : ℕ} {x : ℝ}

theorem negative_second (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (hx₀ : x ≤ 0) :
    (∫ z in x..√(n:ℝ), z^2*f n (n-1) z) ≤ q n (n-1) x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  rw [second_integral hp hm hx,sub_add_cancel,div_le_iff₀ hp]
  linarith only [mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (n:ℝ)-1) hx₀) (J_pos hp hm hx).le]

theorem negative_tilt (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (hx₀ : x ≤ 0) :
    ((n:ℝ)-1)*q n (n-1) x ≤ √(n:ℝ)*q n n x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  have hc := f_cont (n:ℝ) hm
  have hc' := f_cont (n:ℝ) (by linarith : 2 < (n:ℝ))
  have hs := negative_second hn hx hx₀
  refine le_trans (b := n*q n (n-1) x - (∫ z in x..√(n:ℝ), z^2*f n (n-1) z))
    (by linarith only [hs]) ?_
  rw [q,q,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((continuous_const.fun_mul hc).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun z => z^2*f n (n-1) z)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on hx.2.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro z hz
  have hr : 0 ≤ rad n z := by
    have ha : |z| ≤ √(n:ℝ) := abs_le.mpr ⟨hx.1.le.trans hz.1,hz.2⟩
    have hz₂ := pow_le_pow_left₀ (abs_nonneg z) ha 2
    rw [sq_abs,sq_sqrt hp.le] at hz₂
    exact sub_nonneg.mpr hz₂
  rw [tilt hn hr,← sub_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hr _)
  change rad n z ≤ _
  exact (mul_self_sqrt hr).symm.le.trans (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt (sub_le_self _ (sq_nonneg z))) (sqrt_nonneg _))

theorem negative_ratio (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (hx₀ : x ≤ -2) :
    1 ≤ (1-1/(n:ℝ))/√(1-x^2/n) ∧
    (1-1/(n:ℝ))/√(1-x^2/n) ≤ angularN n x / angularM n x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hr := rad_pos hp hx
  have hrad : 1-x^2/n = rad n x/n := by unfold rad; field_simp
  have hd : 0 < 1-x^2/n := hrad.symm ▸ div_pos hr hp
  constructor
  · rw [one_le_div (sqrt_pos.mpr hd),sqrt_le_iff]
    refine ⟨sub_nonneg.mpr ((div_le_one hp).mpr (by linarith)),?_⟩
    have hxx : 4 ≤ x^2 := by nlinarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hxx hp.le]
  have hm := mass_pos_ray hn hx
  have hw : 0 < angularTailWeight n x := mul_pos (div_pos hr hp) (f_pos hp hx)
  have hJ : J n n x = angularTailWeight n x * √(rad n x) := by
    rw [J,tilt hn hr.le,angularTailWeight]; ring
  rw [hrad,sqrt_div hr.le,Axis.retained_eq hn hx,SignedTangent.R,hJ,div_div_eq_mul_div,div_div,
    div_le_div_iff₀ (sqrt_pos.mpr hr) (mul_pos (mul_pos hw (sqrt_pos.mpr hr)) hm)]
  have h := negative_tilt hn hx (by linarith)
  rw [← angular_tail_mass hn hx] at h
  apply (mul_le_mul_iff_right₀ (sqrt_pos.mpr hp)).mp
  rw [show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by field_simp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (sqrt_nonneg (n:ℝ)),
    congrArg (fun u => u*q n n x) (sq_sqrt hp.le)]

private lemma J_decay (hn : 41 ≤ (n:ℝ)) (hx : x ∈ band n) (hx₀ : x ≤ -2) :
    6*J n (n-1) x ≤ J n (n-1) 0 := by
  have h₃ : 3 < (n:ℝ) := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  have h₀ : (0:ℝ) ∈ band n := ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩
  have hg : 6 ≤ angularG₀ n x := by
    refine le_trans ?_ (exp_le_G hn hx)
    refine le_trans ?_ (exp_le_exp.mpr (show 1.92 ≤ 0.48*x^2 by nlinarith))
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.92) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have he : angularTailWeight n x * angularG₀ n x = angularTailWeight n 0 := by
    apply mul_right_cancel₀ (mul_pos two_pos (mass_pos_ray h₃ h₀)).ne'
    linarith only [angular_tail_price h₃ hx,angular_tail_mass h₃ h₀]
  have hw : 0 < angularTailWeight n x := mul_pos (div_pos (rad_pos hp hx) hp) (f_pos hp hx)
  have hj (z : ℝ) : J n (n-1) z = angularTailWeight n z * (n/((n:ℝ)-1)) := by
    unfold J angularTailWeight
    field_simp
  rw [hj,hj,← he,← mul_assoc,mul_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hw.le)
    (div_nonneg hp.le (by linarith))

theorem reflected_mass (hn : 3 < (n:ℝ)) (x : ℝ) :
    q n (n-1) x + q n (n-1) (-x) = 2*q n (n-1) 0 := by
  have hc := f_cont (n:ℝ) (by linarith : 2 < (n:ℝ)-1)
  have h := intervalIntegral.integral_comp_neg (f n (n-1)) (a := 0) (b := -x)
  simp only [f,rad,neg_sq,neg_zero,neg_neg] at h
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable x 0) (hc.intervalIntegrable 0 √(n:ℝ))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (-x)) (hc.intervalIntegrable (-x) √(n:ℝ))
  unfold q
  unfold f rad at h₁ h₂ ⊢
  linarith only [h,h₁,h₂]

theorem negative_mass (hn : 41 ≤ (n:ℝ)) (hx : x ∈ band n) (hx₀ : x ≤ -2) :
    1.5*q n (n-1) 0 ≤ q n (n-1) x ∧ 0 < SignedTangent.H n x ∧ SignedTangent.H n x ≤ 0.09 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  have h₀ : (0:ℝ) ∈ band n := ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩
  have hy : -x ∈ band n := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hc := f_cont (n:ℝ) hm
  have he := reflected_mass (by linarith : 3 < (n:ℝ)) x
  have hb : 2*q n (n-1) (-x) ≤ J n (n-1) x := by
    have ha := A_pos hp hm hy
    rw [SignedTangent.A,show J n (n-1) (-x) = J n (n-1) x by simp [J,f,rad]] at ha
    linarith only [ha,mul_le_mul_of_nonneg_right (show 2 ≤ -x by linarith) (q_pos hp hm hy).le]
  have hv := variance hp hm h₀ 1
  rw [sub_add_cancel,mul_zero,zero_mul,add_zero,mul_div_cancel_left₀ _ hp.ne'] at hv
  have hd := J_decay hn hx hx₀
  refine ⟨by linarith only [he,hb,hv,hd,(J_pos hp hm hx)],H_pos (by linarith) hx,?_⟩
  rw [SignedTangent.H,div_le_iff₀ (q_pos hp hm hx)]
  linarith only [he,hb,hv,hd,(J_pos hp hm hx)]

end SphericalCovering.AngularLoss.Exterior.C16.Cone
