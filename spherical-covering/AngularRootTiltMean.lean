module

public import ExteriorConeLeftPrice
import all ExteriorConeConvex
import all ExteriorConeIntegrate

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real MeasureTheory Set SignedTangent ConeTransfer Exterior Exterior.C16.Cone

variable {n : ℕ} {x K T a b : ℝ} {U : ℝ → ℝ}

private lemma constant (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (c : ℝ) :
    ZIntegrable n x (fun _ => c) :=
  Diagonal.integrable hn hx (f := fun z => z.1*c) (by fun_prop)

/-- Interval bounds need only hold on the actual positive ray. -/
theorem zMean_mem (hn : 3 < (n:ℝ)) (hx : x ∈ band n)
    (hz : 0 < angularN n x / angularM n x) (hU : ZIntegrable n x U)
    (hp : ∀ y, 0 < y → U y ∈ Icc a b) : zMean n x U ∈ Icc a b := by
  constructor
  · simpa only [one_mul,zero_mul,add_zero,zMean_const hz] using
      zMean_linear_le (a := 1) (b := 0) (c := 1) hn hx hz hU hU (constant hn hx a)
        (fun y hy => by simpa using (hp y hy).1)
  · simpa only [one_mul,zero_mul,add_zero,zMean_const hz] using
      zMean_linear_le (a := 1) (b := 0) (c := 1) hn hx hz (constant hn hx b) hU hU
        (fun y hy => by simpa using (hp y hy).2)

private lemma square (hn : 3 < (n:ℝ)) (hx : x ∈ band n) :
    ZIntegrable n x (angularZ n x) :=
  Diagonal.integrable hn hx (f := fun z => z.1*z.1) (by fun_prop)

/-- Relative to the tilted law, the first moment of `Z` is at least
one whenever the original first moment is at least one. -/
theorem zMean_Z (hn : 3 < (n:ℝ)) (hx : x ∈ band n)
    (hz : 1 ≤ angularN n x / angularM n x) : 1 ≤ zMean n x (angularZ n x) := by
  have hm := mass_pos_ray hn hx
  have h₀ : IntegrableOn (angularKernel n x) (Ioi 0) := Integrable.of_integral_ne_zero hm.ne'
  have h₁ : IntegrableOn (fun y => angularZ n x y*angularKernel n x y) (Ioi 0) :=
    Diagonal.integrable hn hx continuous_fst
  have h₂ := square hn hx
  unfold ZIntegrable at h₂
  have h := integral_mono_ae ((h₁.const_mul 2).sub h₀) h₂ (by
    filter_upwards with y
    have hxx := sub_pos.mp (rad_pos (by linarith) hx)
    have hw : 0 ≤ angularKernel n x y := rpow_nonneg (radicand_pos hxx y).le _
    simp only [Pi.sub_apply]
    linarith only [mul_nonneg (sq_nonneg (angularZ n x y-1)) hw])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (h₁.const_mul _) h₀,integral_const_mul] at h
  change 2*angularN n x-angularM n x ≤ _ at h
  rw [zMean,le_div_iff₀ (zero_lt_one.trans_le hz),one_mul,rayAverage]
  apply div_le_div_of_nonneg_right _ hm.le
  exact le_trans (by linarith only [(le_div_iff₀ hm).mp hz]) h

/-- Transfer a rising affine minorant through the tilted expectation.
The feasible physical interval suffices; no global field bound is used. -/
theorem zMean_ray_lower (hn : 3 < (n:ℝ)) (hx : x ∈ band n)
    (hz : 1 ≤ angularN n x / angularM n x) (ht : 0 ≤ T) (hb : 0 ≤ b)
    (hU : Continuous U) (hS : ∀ y, 0 < y → rayS n K T x y ∈ Icc (0:ℝ) 1)
    (hp : ∀ s ∈ Icc (0:ℝ) 1, a+b*s ≤ U s) :
    a+b*T ≤ zMean n x (fun y => U (rayS n K T x y)) := by
  have hz' := zero_lt_one.trans_le hz
  have hi : ZIntegrable n x (fun y => U (rayS n K T x y)) := .rayS hn hx hU
  have h := zMean_linear_le (a := 1) (b := -1) (c := b*T) hn hx hz' hi (constant hn hx a)
    (square hn hx) (fun y hy => by
      have hs : T*angularZ n x y ≤ rayS n K T x y := le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (mul_nonneg (sqrt_nonneg _) hy.le)
          (inv_nonneg.mpr (sqrt_nonneg _))) (Nat.cast_nonneg _))
      linarith only [hp _ (hS y hy),mul_le_mul_of_nonneg_left hs hb])
  rw [zMean_const hz'] at h
  linarith only [h,mul_le_mul_of_nonneg_left (zMean_Z hn hx hz) (mul_nonneg hb ht)]

end SphericalCovering.AngularLoss.AngularRoot.Cell
