module

public import LogBody

@[expose] public section
noncomputable section
namespace PachSelection.LogLift
open ApexSlope.Bary MeasureTheory Metric Module
open scoped Classical
variable {k n : ℕ}

lemma section_ball (hn : 0 < n) (r : ℝ) :
    volume.real {y : Fiber n | ‖y‖ ≤ r} = ballKappa n * (max 0 r)^n := by
  rcases le_total 0 r with h|h
  · have e : {y : Fiber n | ‖y‖ ≤ r} = closedBall 0 r := by
      ext y; simp only [mem_closedBall,dist_zero_right,Set.mem_ofPred_eq]
    rw [e,max_eq_right h,Measure.addHaar_real_closedBall' volume _ h,
      finrank_euclideanSpace_fin,mul_comm]
    rfl
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have s : {y : Fiber n | ‖y‖ ≤ r} ⊆ {(0 : Fiber n)} :=
    fun y hy => Set.mem_singleton_iff.mpr (norm_eq_zero.mp (le_antisymm (le_trans hy h) (norm_nonneg y)))
  rw [max_eq_left h,zero_pow hn.ne',mul_zero,Measure.real,measure_mono_null s (measure_singleton _),
    ENNReal.toReal_zero]

lemma section_volume (K : Set (Chart k)) (hn : 0 < n) (x : Chart k) :
    volume.real {y : Fiber n | (x,y) ∈ body K n} = ballKappa n * K.indicator (factor n) x := by
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx,factor]
    by_cases hx' : x ∈ closedBall (0:Chart k) (n:ℝ)
    · rw [Set.indicator_of_mem hx']
      simpa only [body,Set.mem_ofPred_eq,hx,hx',true_and] using section_ball hn (height n x)
    have e : {y : Fiber n | (x,y) ∈ body K n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hy => hx' hy.2.1
    rw [e,Set.indicator_of_notMem hx',measureReal_empty,mul_zero]
  have e : {y : Fiber n | (x,y) ∈ body K n} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hy => hx hy.1
  rw [e,Set.indicator_of_notMem hx,measureReal_empty,mul_zero]

/-- The fiber volume constant depends only on the auxiliary dimension,
    so it cancels from all three logarithms in Brunn–Minkowski. -/
lemma body_volume {K : Set (Chart k)} (h : IsClosed K) (hn : 0 < n) :
    (volume.prod volume).real (body K n) = ballKappa n * trunc K n := by
  have c := body_compact h n
  let f := (body K n).indicator (fun _ => (1:ℝ))
  have hf : Integrable f (volume.prod volume) := (integrable_indicator_iff c.measurableSet).mpr
    (integrableOn_const c.measure_lt_top.ne)
  have eq (x : Chart k) : (∫ y, f (x,y)) = ballKappa n * K.indicator (factor n) x := by
    have hs : MeasurableSet {y : Fiber n | (x,y) ∈ body K n} :=
      c.measurableSet.preimage (measurable_const.prodMk measurable_id)
    rw [← section_volume K hn x,← integral_indicator_one hs]
    rfl
  rw [← integral_indicator_one c.measurableSet,show (body K n).indicator 1 = f from rfl,
    integral_prod _ hf]
  simp_rw [eq]
  rw [integral_const_mul,integral_indicator h.measurableSet,trunc]

end PachSelection.LogLift
