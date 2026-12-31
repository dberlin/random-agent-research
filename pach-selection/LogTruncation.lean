module

public import ApexGapReduction
public import PachBrunn

@[expose] public section
noncomputable section
namespace PachSelection.LogLift
open ApexGap ApexSlope.Bary MeasureTheory Filter Topology Real Metric Finset
variable {k : ℕ}

def height (n : ℕ) (x : Chart k) := 1 + (∑ i, x i)/(n:ℝ)

def factor (n : ℕ) : Chart k → ℝ :=
  (closedBall 0 (n:ℝ)).indicator (fun x => (max 0 (height n x))^n)

def trunc (K : Set (Chart k)) (n : ℕ) := ∫ x in K, factor n x

lemma height_continuous (n : ℕ) : Continuous (height (k:=k) n) := by
  unfold height
  fun_prop

lemma factor_measurable (n : ℕ) : Measurable (factor (k:=k) n) :=
  ((continuous_const.max (height_continuous n)).pow n).measurable.indicator isClosed_closedBall.measurableSet

lemma factor_bound {n : ℕ} (hn : 0 < n) (x : Chart k) : ‖factor n x‖ ≤ density x := by
  unfold factor density
  by_cases h : x ∈ closedBall (0 : Chart k) (n:ℝ)
  · rw [Set.indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (le_max_left _ _) _)]
    let t := (∑ i, x i)/(n:ℝ)
    have hi : max 0 (height n x) ≤ exp t := by
      refine max_le (exp_pos _).le ?_
      change 1+t ≤ exp t
      rw [add_comm]
      exact add_one_le_exp _
    refine (pow_le_pow_left₀ (le_max_left _ _) hi n).trans_eq ?_
    rw [← exp_nat_mul,show (n:ℝ)*t = ∑ i, x i by unfold t; exact mul_div_cancel₀ _ (by positivity)]
  rw [Set.indicator_of_notMem h,norm_zero]
  exact (exp_pos _).le

lemma factor_limit (x : Chart k) : Tendsto (fun n => factor n x) atTop (𝓝 (density x)) := by
  apply (Real.tendsto_one_add_div_pow_exp (∑ i, x i)).congr'
  have hi : Tendsto (fun n : ℕ => height n x) atTop (𝓝 1) := by
    simpa only [height,add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_const_nhds (x:=∑ i, x i)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop ‖x‖)] with n hp hx
  have mem : x ∈ closedBall (0:Chart k) (n:ℝ) := by rwa [mem_closedBall,dist_zero_right]
  rw [factor,Set.indicator_of_mem mem,max_eq_right hp.le]
  rfl

lemma trunc_limit {K : Set (Chart k)} (h : IntegrableOn density K) :
    Tendsto (trunc K) atTop (𝓝 (weight K)) := by
  apply tendsto_integral_filter_of_dominated_convergence (F:=fun n => factor n) density
  · exact Eventually.of_forall fun n => (factor_measurable n).aestronglyMeasurable
  · exact (eventually_gt_atTop 0).mono fun n hn => ae_of_all _ (factor_bound hn)
  · exact h
  exact ae_of_all _ factor_limit

end PachSelection.LogLift
