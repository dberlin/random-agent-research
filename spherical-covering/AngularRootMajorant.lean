module

public import ExteriorConeNegative
import ExteriorConeCellPrice

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set MeasureTheory SignedTangent ConeTransfer Exterior.C16.Cone

variable {x : ℝ}

private lemma guide_upper (hx : x^2 ≤ 3.5^2) : angularG₀ 46 x ≤ 1500 := by
  have he : 0.73 ≤ 1-x^2/46 := by linarith
  rw [angularG₀,Nat.cast_ofNat]
  refine (rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 0.73) he (by norm_num)).trans ?_
  apply le_of_sq_le_sq _ (by norm_num)
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 0.73),
    show -((46:ℝ)-1)/2*((2:ℕ):ℝ) = -((45:ℕ):ℝ) by norm_num,
    rpow_neg (by norm_num : (0:ℝ) ≤ 0.73),rpow_natCast]
  norm_num

/-- Reflecting the missing half-line bounds the mass by its full-line
value. Completing the square then bounds the additional tilted factor. -/
theorem mass_majorant (hx : x ∈ Icc (-3.5:ℝ) 3.5) :
    |angularM 46 x| ≤ 6000 ∧ |angularN 46 x| ≤ 6000 := by
  have hn : 3 < ((46:ℕ):ℝ) := by norm_num
  have hp : 0 < ((46:ℕ):ℝ) := by norm_num
  have hx₂ : x^2 ≤ 3.5^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
  have hs : 3.5 < √((46:ℕ):ℝ) := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hb : x ∈ band 46 := ⟨by linarith [hx.1],hx.2.trans_lt hs⟩
  have hb' : -x ∈ band 46 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hm := mass_pos_ray hn hb
  have hu : angularM 46 x ≤ 4500 := by
    have hw : 0 < angularTailWeight 46 x := mul_pos (div_pos (rad_pos hp hb) hp) (f_pos hp hb)
    have hg : 0 ≤ angularG₀ 46 x := rpow_nonneg (by push_cast; linarith) _
    calc
      _ ≤ 2 * angularM 46 0 * angularG₀ 46 x := by
        apply le_of_mul_le_mul_left _ hw
        rw [angular_tail_mass hn hb,angular_tail_price hn hb,← reflected_mass hn x]
        exact le_add_of_nonneg_right (q_pos hp (by norm_num) hb').le
      _ ≤ 3 * 1500 := mul_le_mul (by linarith only [Left.mass (n := 46) (by norm_num)])
        (guide_upper hx₂) hg (by norm_num)
      _ = 4500 := by norm_num
  have hs' (y : ℝ) : (3/4:ℝ)^2 ≤ 1 + (2*x*y + y^2) / ((46:ℕ):ℝ) := by
    push_cast
    linarith only [sq_nonneg (x+y),hx₂]
  have hk (y : ℝ) : 0 ≤ angularKernel 46 x y := rpow_nonneg ((sq_nonneg _).trans (hs' y)) _
  have hz (y : ℝ) : angularZ 46 x y ≤ 4/3 := by
    rw [angularZ,show (4/3:ℝ) = (3/4:ℝ)⁻¹ by norm_num]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) (le_sqrt_of_sq_le (hs' y))
  have hv : 0 ≤ angularN 46 x := integral_nonneg fun y =>
    mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (hk y)
  rw [abs_of_pos hm,abs_of_nonneg hv]
  refine ⟨by linarith only [hu],le_trans (b := 4/3*angularM 46 x) ?_ (by linarith only [hu])⟩
  have hi : IntegrableOn (angularKernel 46 x) (Ioi 0) := Integrable.of_integral_ne_zero hm.ne'
  have hi' : IntegrableOn (fun y => angularZ 46 x y * angularKernel 46 x y) (Ioi 0) :=
    Exterior.Diagonal.integrable hn hb (f := Prod.fst) continuous_fst
  rw [angularN,angularM,← integral_const_mul]
  exact integral_mono hi' (hi.const_mul _) fun y => mul_le_mul_of_nonneg_right (hz y) (hk y)

end SphericalCovering.AngularLoss.AngularRoot.Cell
