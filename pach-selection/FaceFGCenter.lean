module

public import FaceFGSplit

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open MeasureTheory Set Real Metric
open scoped RealInnerProductSpace
variable {K : Set Plane} (B : Body K)

/-- The centroid is a canonical interior pivot for the rotating cuts. -/
lemma Body.center : ∃ z ∈ interior B.domain, ∀ θ : ℝ, B.law (side z θ) = 0 := by
  let μ := volume.restrict B.domain
  have : IsFiniteMeasure μ := by
    constructor
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact B.compact.measure_lt_top
  let z := ⨍ x, x ∂μ
  have hi : Integrable (fun x : Plane => x) μ :=
    continuous_id.continuousOn.integrableOn_compact B.compact
  have hz : z ∈ interior B.domain := by
    obtain ⟨w,hw⟩ := B.interior_point
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hw)
    have hh : μ (closedBall w r) ≠ 0 := by
      unfold μ
      rw [Measure.restrict_apply measurableSet_closedBall,
        inter_eq_left.mpr (hs.trans interior_subset)]
      exact (measure_closedBall_pos volume w hr).ne'
    refine B.convex.average_mem_interior_of_set hh (ae_restrict_mem B.compact.measurableSet) hi (hs ?_)
    exact (convex_closedBall w r).set_average_mem isClosed_closedBall hh (measure_ne_top _ _)
      (ae_restrict_mem measurableSet_closedBall) hi.integrableOn
  refine ⟨z,hz,fun θ => ?_⟩
  have h₀ : (∫ x, x-z ∂μ) = 0 := by
    rw [integral_sub hi (integrable_const z),integral_const]
    exact sub_eq_zero.mpr (measure_smul_average (μ := μ) (f := fun x : Plane => x)).symm
  have h₁ := (innerSL ℝ (pole θ)).integral_comp_comm (hi.sub (integrable_const z))
  change (∫ x, ⟪pole θ,x-z⟫ ∂μ) = ⟪pole θ,∫ x, x-z ∂μ⟫ at h₁
  rw [h₀,inner_zero_right] at h₁
  exact (congrArg (· / volume.real B.domain) h₁).trans (zero_div _)

end PachSelection.Orthant.NeedleSelection
