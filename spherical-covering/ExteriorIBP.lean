module

public import ExteriorDiagonal

@[expose] public section

/-! Integration by parts at the center of the diagonal expansion (C14).
The two initial entries are `Diagonal.base` and `Diagonal.retained`. -/
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C14
open Diagonal Real SignedTangent ConeTransfer MeasureTheory Set Filter Topology

variable {n m j : ℕ}

private def w (n : ℕ) (r y : ℝ) := (1+y^2/(n:ℝ)) ^ (-r/2)

private lemma w_eq (hn : 0 < (n:ℝ)) (m : ℕ) (y : ℝ) :
    w n (n+m:ℝ) y = angularZ n 0 y ^ m * angularKernel n 0 y := by
  have hv : 0 < 1+y^2/(n:ℝ) := by positivity
  simp only [w,angularZ,angularKernel,mul_zero,zero_mul,zero_add]
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hv.le,← Real.rpow_mul_natCast hv.le,
    ← Real.rpow_add hv]
  congr 1
  ring

private lemma moment_eq (hn : 0 < (n:ℝ)) (m j : ℕ) :
    moment n 0 m j = ∫ y in Ioi (0:ℝ), y^j*w n (n+m:ℝ) y := by
  simp only [moment,w_eq hn,mul_assoc]

lemma q_integrable (hn : 3 < (n:ℝ)) (hj : j ≤ m) :
    IntegrableOn (fun y => y^j * angularZ n 0 y ^ m * angularKernel n 0 y) (Ioi 0) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hx : 0 ∈ band n := ⟨neg_lt_zero.mpr (sqrt_pos.mpr hp),sqrt_pos.mpr hp⟩
  have h := Diagonal.integrable hn hx (f := fun z => z.2^j*z.1^(m-j)) (by fun_prop)
  refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
  dsimp only
  rw [mul_pow,mul_assoc (y^j),← pow_add,Nat.add_sub_of_le hj]

private lemma w_int (hn : 3 < (n:ℝ)) (hj : j ≤ m) :
    IntegrableOn (fun y => y^j*w n (n+m:ℝ) y) (Ioi 0) := by
  simpa only [w_eq (by linarith : 0 < (n:ℝ)),mul_assoc] using q_integrable hn hj

private lemma w_deriv (hn : 0 < (n:ℝ)) (r y : ℝ) :
    HasDerivAt (w n r) (-(r/n)*(y*w n (r+2) y)) y := by
  have hv : 0 < 1+y^2/(n:ℝ) := by positivity
  have hd : HasDerivAt (fun t : ℝ => 1+t^2/(n:ℝ)) (2*y/n) y := by
    simpa using ((((hasDerivAt_id' y).pow 2).div_const (n:ℝ)).const_add 1)
  refine (hd.rpow_const (p := -r/2) (.inl hv.ne')).congr_deriv ?_
  rw [w,show -r/2-1 = -(r+2)/2 by ring]
  ring

private lemma w_decay (hn : 0 < (n:ℝ)) {r : ℝ} (hr : (j:ℝ) < r) :
    Tendsto (fun y => y^j*w n r y) atTop (𝓝 0) := by
  have ht : Tendsto (fun y : ℝ => 1+y^2/(n:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop (n:ℝ)] with y hy
    change y ≤ _
    field_simp
    nlinarith
  have hl := ((tendsto_rpow_atTop (show 0 < (r-j)/2 by linarith)).comp ht).inv_tendsto_atTop
  have hb := hl.const_mul (√n ^ j)
  rw [mul_zero] at hb
  apply squeeze_zero_norm (fun y => ?_) hb
  have hv : 0 < 1+y^2/(n:ℝ) := by positivity
  have hy : |y| ≤ √n * √(1+y^2/(n:ℝ)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sq_sqrt hn.le,sq_sqrt hv.le,mul_add,mul_div_cancel₀ _ hn.ne']
    linarith
  simp only [w,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Real.rpow_pos_of_pos hv _),
    Pi.inv_apply,Function.comp_apply]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy j)
    (Real.rpow_pos_of_pos hv _).le).trans_eq ?_
  rw [mul_pow,mul_assoc,Real.sqrt_eq_rpow (1+y^2/(n:ℝ)),← Real.rpow_mul_natCast hv.le,
    ← Real.rpow_add hv,← Real.rpow_neg hv.le,show 1/2*(j:ℝ)+ -r/2 = -((r-j)/2) by ring]

lemma q_pair (hn : 3 < (n:ℝ)) (hj : j ≤ m) :
    moment n 0 (m+2) (j+2) = ((j:ℝ)+1)*moment n 0 m j/(1+(m:ℝ)/n) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hj' : (j:ℝ) ≤ m := by exact_mod_cast hj
  have hd (y : ℝ) : HasDerivAt (fun t => t^(j+1)*w n (n+m:ℝ) t)
      (((j:ℝ)+1)*(y^j*w n (n+m:ℝ) y) -
        (1+(m:ℝ)/n)*(y^(j+2)*w n ((n:ℝ)+↑(m+2:ℕ)) y)) y := by
    refine (((hasDerivAt_id' y).pow (j+1)).fun_mul (w_deriv hp (n+m:ℝ) y)).congr_deriv ?_
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel,Pi.pow_apply,
      pow_succ,add_assoc (n:ℝ)]
    field_simp
    ring
  have h₁ := (w_int hn hj).const_mul ((j:ℝ)+1)
  have h₂ := (w_int hn (Nat.add_le_add_right hj 2)).const_mul (1+(m:ℝ)/n)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (fun y _ => hd y)
    (h₁.sub h₂) (w_decay hp (j := j+1) (r := (n:ℝ)+m) (by push_cast;linarith))
  rw [integral_sub h₁ h₂,integral_const_mul,integral_const_mul,zero_pow (by omega : j+1 ≠ 0),
    zero_mul,sub_zero] at he
  rw [moment_eq hp,moment_eq hp,eq_div_iff (by positivity : 1+(m:ℝ)/n ≠ 0),mul_comm]
  exact (sub_eq_zero.mp he).symm

/-- The boundary at zero contributes one, including when `m = 0`:
the primitive then has exponent `n-1`, not `n`. -/
lemma q_one (hn : 3 < (n:ℝ)) (m : ℕ) :
    moment n 0 (m+1) 1 = 1/(1+((m:ℝ)-1)/n) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hd (y : ℝ) : HasDerivAt (w n ((n:ℝ)+m-1))
      (-(1+((m:ℝ)-1)/n)*(y^1*w n ((n:ℝ)+↑(m+1:ℕ)) y)) y := by
    refine (w_deriv hp ((n:ℝ)+m-1) y).congr_deriv ?_
    rw [pow_one,Nat.cast_add,Nat.cast_one,show (n:ℝ)+m-1+2 = n+(m+1:ℝ) by ring]
    field_simp
    ring
  have hl := w_decay hp (j := 0) (r := (n:ℝ)+m-1) (by push_cast;linarith)
  simp only [pow_zero,one_mul] at hl
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (fun y _ => hd y)
    ((w_int hn (by omega : 1 ≤ m+1)).const_mul _) hl
  rw [integral_const_mul,show w n ((n:ℝ)+m-1) 0 = 1 by simp [w],zero_sub,neg_mul,neg_inj] at he
  have hc : 0 < 1+((m:ℝ)-1)/n := by field_simp;linarith
  rw [moment_eq hp,eq_div_iff hc.ne',mul_comm]
  exact he

lemma q_zero (hn : 3 < (n:ℝ)) (m : ℕ) :
    moment n 0 (m+2) 0 = (1+((m:ℝ)-1)/n)*moment n 0 m 0/(1+(m:ℝ)/n) := by
  have hp : 0 < (n:ℝ) := by linarith
  have h : moment n 0 m 0 = moment n 0 (m+2) 0 + (1/(n:ℝ))*moment n 0 (m+2) 2 := by
    rw [moment_eq hp,moment_eq hp,moment_eq hp,← integral_const_mul,
      ← integral_add (w_int hn (Nat.zero_le (m+2)))
        ((w_int hn (by omega : 2 ≤ m+2)).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hv : 0 < 1+y^2/(n:ℝ) := by positivity
    simp only [w,pow_zero,one_mul,Nat.cast_add,Nat.cast_ofNat]
    rw [show -((n:ℝ)+m)/2 = -((n:ℝ)+(m+2))/2+1 by ring,Real.rpow_add hv,Real.rpow_one]
    ring
  rw [q_pair hn (Nat.zero_le m),Nat.cast_zero] at h
  rw [show moment n 0 (m+2) 0 = _ from eq_sub_of_add_eq h.symm]
  field_simp
  ring

end SphericalCovering.AngularLoss.Exterior.C14
