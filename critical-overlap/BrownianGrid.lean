module
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import GaussianGrid
public import NormalSlope

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Set PaperLib.Probability.Concentration
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Reflection identifies the probability below the continuous barrier, including
its boundary. This uses equality of the folded laws rather than atomlessness. -/
theorem reflected_barrier (hW : IsPreBrownianReal W P)
    (hm : ∀ t, StronglyMeasurable (W t)) (hc : ∀ ω, Continuous (W · ω))
    (h₀ : ∀ ω, W 0 ω = 0) {T : ℝ≥0} (hT : 0 < T) (h : ℝ) :
    P.real {ω | processRunningMax W T ω ≤ h} =
      (gaussianReal 0 T).real {z | |z| ≤ h} := by
  have hf := hW.isFilteredPreBrownianReal_natural hm
  have hr := hf.hasLaw_processRunningMax_foldedNormalMeasure hc h₀ hT
  have he := hW.hasLaw_eval T
  have ha := he.abs_gaussianReal_foldedNormalMeasure hT.ne'
  unfold Measure.real
  exact congrArg ENNReal.toReal (((hr.measure_eq (measurableSet_Iic (a := h))).trans
    (ha.measure_eq measurableSet_Iic).symm).trans
      (he.measure_eq (measurableSet_le continuous_abs.measurable measurable_const)))

/-- Integer sampling changes the upper barrier by at most the largest
oscillation within a unit interval. The final interval is harmless. -/
theorem interpolate_barrier (hW : IsPreBrownianReal W P)
    (hm : ∀ t, StronglyMeasurable (W t)) (hc : ∀ ω, Continuous (W · ω))
    (n : ℕ) (h r : ℝ) (hr : 0 ≤ r) :
    P.real {ω | processRunningMax W n ω ≤ h} ≤
      P.real {ω | ∀ j : Fin (n+1), W j.val ω ≤ h} ∧
    P.real {ω | ∀ j : Fin (n+1), W j.val ω ≤ h} ≤
      P.real {ω | processRunningMax W n ω ≤ h+r} + (n+1:ℝ) * (4 * exp (-r^2/2)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let bad (j : Fin (n+1)) := {ω | r < incrementRunningMaxAbs W j.val (j.val+1) ω}
  have ht (j : Fin (n+1)) : P.real (bad j) ≤ 4 * exp (-r^2/2) := by
    have e := hW.measureReal_lt_incrementRunningMaxAbs_le hm hc
      (show (j.val : ℝ≥0) < j.val + 1 by simp) hr
    simpa [bad] using e
  constructor
  · refine measureReal_mono ?_
    intro ω hω j
    exact (le_processRunningMax_of_mem_Icc (hc ω)
      ⟨bot_le, Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)⟩).trans hω
  · have hs : {ω | ∀ j : Fin (n+1), W j.val ω ≤ h} ⊆
        {ω | processRunningMax W n ω ≤ h+r} ∪ ⋃ j, bad j := by
      intro ω hw
      by_cases hb : ω ∈ ⋃ j, bad j
      · exact Or.inr hb
      left
      apply (processRunningMax_le_iff (hc ω) n (h+r)).mpr
      intro t htn
      let j : Fin (n+1) := ⟨⌊t⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le htn.2)⟩
      have hmem : t ∈ Icc (j.val:ℝ≥0) (j.val+1) :=
        ⟨Nat.floor_le (bot_le : 0 ≤ t), (Nat.lt_floor_add_one t).le⟩
      have hstep : incrementRunningMaxAbs W j.val (j.val+1) ω ≤ r :=
        le_of_not_gt fun hbad => hb (mem_iUnion.mpr ⟨j,hbad⟩)
      have hd := le_of_abs_le ((le_incrementRunningMaxAbs_of_mem_Icc (hc ω) hmem).trans hstep)
      exact (sub_le_iff_le_add'.mp hd).trans (add_le_add (hw j) le_rfl)
    apply (measureReal_mono hs).trans
    apply (measureReal_union_le _ _).trans
    refine add_le_add le_rfl ((measureReal_iUnion_fintype_le bad).trans ?_)
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => ht j

/-- A finite Gaussian maximum is squeezed between two exact normal bands,
up to an explicit unit-interval oscillation probability. -/
theorem gaussian_max_bounds (n : ℕ) (hn : 0 < n) (h r : ℝ) (hr : 0 ≤ r) :
    normalBand (h / √(n:ℝ)) ≤ (stdGaussPi n).real (grid n h) ∧
    (stdGaussPi n).real (grid n h) ≤ normalBand ((h+r) / √(n:ℝ)) +
      (n+1:ℝ) * (4 * exp (-r^2/2)) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t => (measurable_gluedWienerProcess t).stronglyMeasurable
  have hw := isPreBrownianReal_gluedWienerProcess
  have hc := continuous_gluedWienerProcess
  have ht := interpolate_barrier hw hm hc n h r hr
  have eq (y : ℝ) := (reflected_barrier hw hm hc gluedWienerProcess_zero
    (show 0 < (n:ℝ≥0) by positivity) y).trans (normalBand_scaled n hn y)
  rw [eq, eq] at ht
  rw [brownian_grid hw gluedWienerProcess_zero]
  exact ht

end
end CriticalOverlap
