module

public import VolumePrekopa
public import CountVolumeSection

@[expose] public section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

theorem volumeSectionSet_closed (u : I → E) (R : ℝ) (i : I) (s : ℝ) :
    IsClosed (volumeSectionSet u R i s) := by
  have hc : Continuous (fun z => slicePoint (u i) z s) := by unfold slicePoint; fun_prop
  have h₁ : IsClosed {x | ⟪u i, x⟫ ∈ Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (continuous_const.inner continuous_id)
  have h₂ : IsClosed {x | ‖slicePoint (u i) x s‖ ≤ R} := isClosed_le hc.norm continuous_const
  have h₃ : IsClosed {x | ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x s⟫ ≤ 1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.inner hc) continuous_const
  exact h₁.inter (h₂.inter h₃)

/-- The unit-thick slab controls the unused normal coordinate of the section. -/
theorem volumeSectionSet_compact (u : I → E) (hu : ∀ j, ‖u j‖ = 1) (R : ℝ) (i : I) (s : ℝ) :
    IsCompact (volumeSectionSet u R i s) := by
  apply (isCompact_closedBall (0 : E) (R + (1 + |s|))).of_isClosed_subset
    (volumeSectionSet_closed u R i s)
  intro x hx
  rw [mem_closedBall_zero_iff]
  have he : x = slicePoint (u i) x s + (⟪u i, x⟫ - s) • u i := by
    unfold slicePoint
    module
  have h : ‖(⟪u i, x⟫ - s) • u i‖ ≤ 1 + |s| := by
    rw [norm_smul, hu, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1.1]
    exact add_le_add_left hx.1.2 _
  exact (congrArg norm he).trans_le ((norm_add_le _ _).trans (add_le_add hx.2.1 h))

private theorem slicePoint_mix (u v w : E) (a b x y : ℝ) :
    slicePoint u (a • v + b • w) (a*x+b*y) = a • slicePoint u v x + b • slicePoint u w y := by
  simp only [slicePoint, inner_add_right, real_inner_smul_right]
  module

theorem volumeSectionSet_mix (u : I → E) (R : ℝ) (i : I) (a b x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (v : E) (hv : v ∈ volumeSectionSet u R i x) (w : E) (hw : w ∈ volumeSectionSet u R i y) :
    a • v + b • w ∈ volumeSectionSet u R i (a*x+b*y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact convex_Icc (0 : ℝ) 1 hv.1 hw.1 ha hb hab
  · rw [slicePoint_mix, ← mem_closedBall_zero_iff]
    exact convex_closedBall _ _ (mem_closedBall_zero_iff.mpr hv.2.1)
      (mem_closedBall_zero_iff.mpr hw.2.1) ha hb hab
  · intro j hj
    rw [slicePoint_mix, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hv.2.2 j hj) ha)
      (mul_le_mul_of_nonneg_left (hw.2.2 j hj) hb)).trans_eq (by simpa only [mul_one] using hab)

theorem volumeSection_logConcave (u : I → E) (hu : ∀ j, ‖u j‖ = 1) (R : ℝ) (i : I)
    (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    volumeSection u R i x ^ a * volumeSection u R i y ^ b ≤ volumeSection u R i (a*x+b*y) :=
  volume_section_logConcave (volumeSectionSet_compact u hu R i)
    (fun p q s t hp hq => volumeSectionSet_mix u R i p q s t hp.le hq.le) a b x y ha hb hab

end GaussianOrthoplex.Count
