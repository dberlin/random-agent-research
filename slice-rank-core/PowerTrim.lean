module

public import PowerCurvature
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Nonlinear trimming of a power cover. The threshold may be budgeted
against a partial demand, as for the active coordinates of a weighted list. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Finset

variable {s x y h : ℝ}

def trim (s h x : ℝ) : ℝ := 2 * (x * (max (1 - h / x) 0) ^ (2 / s))

theorem trim_nonneg (s h : ℝ) (hx : 0 ≤ x) : 0 ≤ trim s h x :=
  mul_nonneg (by norm_num) (mul_nonneg hx (Real.rpow_nonneg (le_max_right ..) _))

theorem trim_of_le (hs : 1 < s) (hx : 0 ≤ x) (hxh : x ≤ h) : trim s h x = 0 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [trim]
  have hq : 0 < 2 / s := by positivity
  rw [trim, max_eq_right (sub_nonpos.mpr ((one_le_div hx).mpr hxh)), Real.zero_rpow hq.ne']
  ring

private theorem trim_power (hs : 1 < s) (hx : 0 < x) (hxh : h < x) :
    trim s h x ^ s = (2 : ℝ) ^ s * x ^ (s - 2) * (x - h) ^ 2 := by
  have hz : 0 ≤ 1 - h / x := sub_nonneg.mpr ((div_le_one hx).mpr hxh.le)
  rw [trim, max_eq_left hz, Real.mul_rpow (by norm_num) (by positivity),
    Real.mul_rpow hx.le (Real.rpow_nonneg hz _), ← Real.rpow_mul hz,
    div_mul_cancel₀ _ (by linarith : s ≠ 0), Real.rpow_two,
    Real.rpow_sub hx, Real.rpow_two]
  field_simp

/-- Only surviving reference coordinates are compared; the other directions
were annihilated. The assembled weight may fall on either side of the reference. -/
theorem trim_payment (hs : 1 < s) (hs' : s ≤ 2) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyh : y ≤ h) :
    s * (s - 1) * trim s h x ^ s ≤
      8 * (2 : ℝ) ^ s * ((x ^ s + y ^ s) / 2 - ((x + y) / 2) ^ s) := by
  rcases le_or_gt x h with low | high
  · have hc := (convexOn_rpow hs.le).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, show (1 : ℝ)/2*x + 1/2*y = (x+y)/2 by ring] at hc
    rw [trim_of_le hs hx low, Real.zero_rpow (by linarith : s ≠ 0), mul_zero]
    exact mul_nonneg (by positivity) (by linarith only [hc])
  · have xpos := lt_of_le_of_lt (hy.trans hyh) high
    have gap := midpoint_gap hs hs' hy (hyh.trans high.le)
    have sq : (x - h) ^ 2 ≤ (x - y) ^ 2 := by gcongr
    have weighted := mul_le_mul_of_nonneg_left sq
      (show 0 ≤ s * (s - 1) / 8 * x ^ (s - 2) by
        have : 0 ≤ s - 1 := by linarith
        positivity)
    rw [trim_power hs xpos high]
    linarith only [mul_le_mul_of_nonneg_left (weighted.trans gap)
      (show 0 ≤ (2 : ℝ) ^ s by positivity)]

/-- Jensen with weights proportional to the original cover, so that zero
coordinates need neither a positivity assumption nor a separate convention. -/
theorem trim_sum {ι : Type*} (a : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ a, 0 ≤ w i)
    (hs : 1 < s) (hs' : s ≤ 2) (hh : 0 ≤ h) {b : ℝ} (hb : 0 ≤ b)
    (budget : a.card * h ≤ (∑ i ∈ a, w i) * (1 - b))
    (scale : 1 ≤ 2 * ((∑ i ∈ a, w i) * b ^ (2 / s))) :
    1 ≤ ∑ i ∈ a, trim s h (w i) := by
  let W := ∑ i ∈ a, w i
  let z := fun i => max (1 - h / w i) 0
  have hW : 0 < W := by
    refine (sum_nonneg hw).lt_of_ne ?_
    intro he
    rw [← he] at scale
    norm_num at scale
  have hz (i : ι) : 0 ≤ z i := le_max_right ..
  have avg : b ≤ ∑ i ∈ a, (w i / W) * z i := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    apply (le_div_iff₀ hW).mpr
    calc b * W ≤ ∑ i ∈ a, (w i - h) := by
            rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
            dsimp [W]
            linarith only [budget]
         _ ≤ ∑ i ∈ a, w i * z i := by
            refine sum_le_sum fun i hi => ?_
            rcases (hw i hi).eq_or_lt with he | he
            · rw [← he]; simp [hh]
            · have m := mul_le_mul_of_nonneg_left (le_max_left (1 - h / w i) 0) he.le
              rw [mul_sub, mul_one, mul_div_cancel₀ _ he.ne'] at m
              exact m
  have hq : 1 ≤ 2 / s := (one_le_div (by linarith : 0 < s)).mpr hs'
  have j := Real.rpow_arith_mean_le_arith_mean_rpow a (fun i => w i / W) z
    (fun i hi => div_nonneg (hw i hi) hW.le)
    (by rw [← Finset.sum_div]; exact div_self hW.ne') (fun i _ => hz i) hq
  have he := (Real.rpow_le_rpow hb avg (zero_le_one.trans hq)).trans j
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div] at he
  have hp := (le_div_iff₀ hW).mp he
  unfold trim
  rw [← Finset.mul_sum]
  apply scale.trans
  exact mul_le_mul_of_nonneg_left ((mul_comm W _).le.trans hp) (by norm_num)

#print axioms trim_nonneg
#print axioms trim_of_le
#print axioms trim_payment
#print axioms trim_sum
end SliceCore.TensorTransport.Power
