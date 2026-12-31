module

public import CapSector
public import Mathlib.Probability.ConditionalProbability

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Metric WithLp ProbabilityTheory OrthantWitness
variable {k : ℕ}
local notation "E" => PachPoint k
local notation "F" => PachPoint (k+1)

def affine (x : F) : E := (x 0)⁻¹ • (toLp 2 fun i : Fin k => x i.succ)

theorem affine_measurable : Measurable (affine (k:=k)) := by
  have ha : Continuous (fun x : F => x 0) := by fun_prop
  have hb : Continuous (fun x : F => fun i : Fin k => x i.succ) := by fun_prop
  have ht : Continuous (fun x : F => (toLp 2 (fun i : Fin k => x i.succ) : E)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.continuous.comp hb
  exact ha.measurable.inv.smul ht.measurable

lemma axis {x : F} (hx : x ∈ source k) : 0 < x 0 :=
  (div_pos hx.1 (by positivity)).trans_le hx.2.2

lemma recover {x : F} (hx : x ∈ source k) : x 0 • lift (affine x) = x := by
  ext i
  cases i using Fin.cases <;> simp [lift,affine,mul_inv_cancel_left₀ (axis hx).ne']

lemma affine_dir {x : F} (hx : x ∈ source k) : ‖x‖ • (direction (affine x)).val = x := by
  have h := congrArg norm (recover hx)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (axis hx)] at h
  change ‖x‖ • (‖lift (affine x)‖⁻¹ • lift (affine x)) = x
  rw [← h,smul_smul,mul_inv_cancel_right₀ (lift_pos _).ne']
  exact recover hx

lemma affine_bound {x : F} (hx : x ∈ source k) : affine x ∈ closedBall 0 ((k:ℝ)+1) := by
  have h := congrArg norm (recover hx)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (axis hx)] at h
  have le := (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mp hx.2.2
  have hl := le_of_mul_le_mul_left (h.trans_le le) (axis hx)
  have e : ‖lift (affine x)‖^2 = 1^2 + ‖affine x‖^2 := join_sq (1,affine x)
  rw [mem_closedBall,dist_zero_right]
  exact le_trans (by nlinarith [norm_nonneg (lift (affine x))] : ‖affine x‖ ≤ ‖lift (affine x)‖) hl

/-- Fibers are genuine dilations of a null set, except at zero height,
    where no point belongs to the cap. -/
theorem fiber_null {B : Set E} (hb : MeasurableSet B) (hz : volume B = 0) :
    volume (source k ∩ affine ⁻¹' B) = 0 := by
  have hm := (source_measurable k).inter (affine_measurable hb)
  rw [← join_volume.measure_preimage hm.nullMeasurableSet]
  apply Measure.measure_prod_null_of_ae_null (join_volume.measurable hm)
  refine Filter.Eventually.of_forall fun t => ?_
  change volume (Prod.mk t ⁻¹' (join ⁻¹' (source k ∩ affine ⁻¹' B))) = 0
  by_cases ht : t = 0
  · apply measure_mono_null (t:=∅) _ (measure_empty)
    intro y hy
    have h : 0 < t := axis hy.1
    exact (h.ne' ht).elim
  · apply measure_mono_null (t:=(fun y : E => t⁻¹ • y) ⁻¹' B)
    · intro y hy
      have e : affine (join (t,y)) = t⁻¹ • y := by ext i; simp [affine,join]
      change t⁻¹ • y ∈ B
      exact e ▸ (show affine (join (t,y)) ∈ B from hy.2)
    · rw [Measure.addHaar_preimage_smul _ (inv_ne_zero ht),hz,mul_zero]

def law (k : ℕ) : Measure (PachPoint k) := (ProbabilityTheory.cond volume (source k)).map affine

lemma law_apply {A : Set E} (h : MeasurableSet A) :
    law k A = (volume (source k))⁻¹ * volume (source k ∩ affine ⁻¹' A) := by
  rw [law,Measure.map_apply affine_measurable h,cond_apply (source_measurable k)]

theorem law_ac (k : ℕ) : law k ≪ volume := by
  intro B hb
  refine measure_mono_null (subset_toMeasurable volume B) ?_
  rw [law_apply (measurableSet_toMeasurable _ _),fiber_null (measurableSet_toMeasurable _ _)
    ((measure_toMeasurable B).trans hb),mul_zero]

lemma source_pos (hk : 63 ≤ k) : 0 < volume.real (source k) :=
  (div_pos (ballKappa_pos (Nat.succ_pos k)) (by norm_num)).trans_le (source_large hk)

def color (hk : 63 ≤ k) : CompactColor k where
  μ := law k
  prob := (Measure.isProbabilityMeasure_map_iff affine_measurable.aemeasurable).mpr
    (cond_isProbabilityMeasure_of_finite (ENNReal.toReal_pos_iff.mp (source_pos hk)).1.ne'
      (source_finite k))
  ac := law_ac k
  compact := by
    refine ⟨_,isCompact_closedBall (0:E) ((k:ℝ)+1),?_⟩
    rw [law_apply measurableSet_closedBall.compl]
    have h : source k ∩ affine ⁻¹' (closedBall (0:E) ((k:ℝ)+1))ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx => hx.2 (affine_bound hx.1)
    rw [h,measure_empty,mul_zero]

end PachSelection.LiftBound.Cap
