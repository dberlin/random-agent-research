module

public import CountVolumeSectionRegular
public import VolumeSlice
public import PolyhedronPadding
public import CountVolumeMomentSum

@[expose] public section
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

private theorem slab_indicator_eq {u : I → E} (hu : ∀ j, ‖u j‖ = 1) {R : ℝ}
    (hsub : polyhedron u (fun _ => 1) ⊆ closedBall 0 R) (i : I) (f : ℝ → ℝ) (s : ℝ) (y : E) :
    slabIntegrand (u i) ((polyhedron u (fun _ => 1)).indicator (fun z => f ⟪u i,z⟫)) (y,s) =
      (volumeSectionSet u R i s).indicator (fun _ => (Iic 1).indicator f s) y := by
  let P := polyhedron u (fun _ => 1)
  let z := slicePoint (u i) y s
  have hz : ⟪u i,z⟫ = s := slicePoint_projection (hu i) _ _
  change P.indicator (fun x => f ⟪u i,x⟫) z *
    (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) ⟪u i,y⟫ = _
  by_cases hy : y ∈ volumeSectionSet u R i s
  · rw [indicator_of_mem hy, indicator_of_mem hy.1, mul_one]
    by_cases hs : s ∈ Iic (1 : ℝ)
    · have hp : z ∈ P := by
        intro j
        by_cases hj : j = i
        · rw [hj, hz]; exact hs
        exact hy.2.2 j hj
      rw [indicator_of_mem hp, indicator_of_mem hs, hz]
    · have hp : z ∉ P := fun hp => hs (show s ≤ 1 from hz ▸ hp i)
      rw [indicator_of_notMem hp, indicator_of_notMem hs]
  · rw [indicator_of_notMem hy]
    by_cases h : ⟪u i,y⟫ ∈ Icc (0 : ℝ) 1
    · have hp : z ∉ P := fun hp => hy ⟨h, mem_closedBall_zero_iff.mp (hsub hp), fun j _ => hp j⟩
      rw [indicator_of_notMem hp, zero_mul]
    · rw [indicator_of_notMem h, mul_zero]

/-- The slab variable has unit length. Its normal-coordinate cutoff is independent of
    the other facet constraints after the volume-preserving exchange. -/
theorem volumeSection_integral {u : I → E} (hu : ∀ j, ‖u j‖ = 1) {R : ℝ}
    (hsub : polyhedron u (fun _ => 1) ⊆ closedBall 0 R) (i : I) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x => f ⟪u i,x⟫) (polyhedron u (fun _ => 1)) volume) :
    (∫ s in Iic 1, f s * volumeSection u R i s) =
      ∫ x in polyhedron u (fun _ => 1), f ⟪u i,x⟫ := by
  have hp := polyhedron_measurable u (fun _ => 1)
  rw [← integral_indicator hp, volume_slice_integral (hu i) (hf.integrable_indicator hp),
    ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp_rw [slab_indicator_eq hu hsub i f s]
  rw [integral_indicator_const _ (volumeSectionSet_closed u R i s).measurableSet, smul_eq_mul]
  by_cases hs : s ∈ Iic (1 : ℝ)
  · rw [indicator_of_mem hs, indicator_of_mem hs, volumeSection, mul_comm]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, mul_zero]

theorem volumeSection_mass {u : I → E} (hu : ∀ j, ‖u j‖ = 1) {R : ℝ}
    (hsub : polyhedron u (fun _ => 1) ⊆ closedBall 0 R) (i : I) :
    (∫ s in Iic 1, volumeSection u R i s) = volume.real (polyhedron u (fun _ => 1)) := by
  have hf : volume (polyhedron u (fun _ => 1)) ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne (measure_mono hsub)
  simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one] using
    volumeSection_integral hu hsub i (f := fun _ => 1) (integrableOn_const hf)

theorem volumeSection_moment {u : I → E} (hu : ∀ j, ‖u j‖ = 1) {R : ℝ}
    (hsub : polyhedron u (fun _ => 1) ⊆ closedBall 0 R) (i : I) :
    (∫ s in Iic 1, (s ^ 2 + s) * volumeSection u R i s) =
      uniformRow (polyhedron u (fun _ => 1)) (u i) := by
  have hc : Continuous (fun x => ⟪u i,x⟫ ^ 2 + ⟪u i,x⟫) := by fun_prop
  exact volumeSection_integral hu hsub i (f := fun s => s ^ 2 + s)
    ((hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub)

end GaussianOrthoplex.Count
