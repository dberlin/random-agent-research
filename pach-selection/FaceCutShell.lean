module

public import FaceCutCDF

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.ChiThree
open Real MeasureTheory Spherical Filter
open scoped Topology

def bell (c t : ℝ) := exp (-(c/2)*t^2)

def shell (t : ℝ) := t^2*bell 1 t

def cubic (c t : ℝ) := t^3*bell c t

lemma bell_pos (c t : ℝ) : 0 < bell c t := exp_pos _

lemma bell_cont (c : ℝ) : Continuous (bell c) := by unfold bell; fun_prop

lemma bell_int {c : ℝ} (hc : 0 < c) : Integrable (bell c) volume :=
  integrable_exp_neg_mul_sq (half_pos hc)

lemma bell_slope (c t : ℝ) : HasDerivAt (bell c) (-c*t*bell c t) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_mul (-(c/2))).exp
  convert h using 1
  · rfl
  unfold bell; norm_num [Pi.pow_apply]; ring

lemma bell_tail {c : ℝ} (hc : 0 < c) : Tendsto (bell c) atTop (𝓝 0) := by
  have h₂ : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by decide)
  have h := h₂.const_mul_atTop (half_pos hc)
  exact tendsto_exp_atBot.comp (show Tendsto (fun t : ℝ => -(c/2)*t^2) atTop atBot from by
    simp only [neg_mul]; exact tendsto_neg_atTop_atBot.comp h)

lemma damp {c : ℝ} (hc : 0 < c) (t : ℝ) : t^2*bell c t ≤ (4/c)*bell (c/2) t := by
  have h := Flux.absorb (v := t^2) hc
  unfold bell
  rw [show c/2/2 = c/4 by ring]
  exact h

lemma square_int {c : ℝ} (hc : 0 < c) : Integrable (fun t => t^2*bell c t) volume := by
  refine ((bell_int (half_pos hc)).const_mul (4/c)).mono'
    ((continuous_id'.pow 2).mul (bell_cont c)).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [norm_of_nonneg (mul_nonneg (sq_nonneg _) (bell_pos _ _).le)]
  exact damp hc t

lemma square_tail {c : ℝ} (hc : 0 < c) : Tendsto (fun t => t^2*bell c t) atTop (𝓝 0) := by
  have hg := (bell_tail (half_pos hc)).const_mul (4/c)
  rw [mul_zero] at hg
  exact squeeze_zero (fun t => mul_nonneg (sq_nonneg _) (bell_pos _ _).le) (damp hc) hg

lemma first_tail : Tendsto (fun t : ℝ => t*bell 1 t) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (square_tail zero_lt_one)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact mul_nonneg ht (bell_pos _ _).le
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  exact mul_le_mul_of_nonneg_right (by nlinarith only [ht]) (bell_pos _ _).le

lemma cubic_int {c : ℝ} (hc : 0 < c) : Integrable (cubic c) volume := by
  have hg := ((bell_int (half_pos hc)).add (square_int (half_pos hc))).const_mul (4/c)
  have hs : Continuous (cubic c) := by unfold cubic; exact (continuous_id'.pow 3).mul (bell_cont c)
  refine hg.mono' hs.aestronglyMeasurable (.of_forall fun t => ?_)
  change ‖t^3*bell c t‖ ≤ 4/c*(bell (c/2) t+t^2*bell (c/2) t)
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (bell_pos _ _),pow_succ,sq_abs,mul_right_comm]
  have hh : |t| ≤ 1+t^2 := by nlinarith only [sq_nonneg (|t|-1),sq_abs t,sq_nonneg t]
  have h := mul_le_mul (damp hc t) hh (abs_nonneg _) (mul_nonneg (by positivity) (bell_pos _ _).le)
  linarith only [h]

end PachSelection.Orthant.ChiThree
