module

public import CentroidRank
public import Mathlib.Analysis.Convex.Slope

@[expose] public section
noncomputable section
namespace PachSelection.Centroid
open MeasureTheory Filter Set Real
variable {E : Type} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}

lemma root_integrable (μ : Measure E) [IsProbabilityMeasure μ] (hf : Continuous f) :
    Integrable (fun x => root μ f (f x)) μ := by
  have h := (root_anti μ f).measurable.comp hf.measurable
  refine Integrable.of_bound h.aestronglyMeasurable 1 (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (root_nonneg ..)]
  exact root_le ..

private lemma polynomial : (∫ t : ℝ in (0:ℝ)..1, 1-t^4) = 4/5 := by
  have hp : Continuous (fun t : ℝ => t^4) := by fun_prop
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hp.intervalIntegrable _ _),intervalIntegral.integral_const,integral_pow]
  norm_num

/-- Jensen will be applied to this fourth root, not to the tail itself. -/
lemma average [Measure.InnerRegular μ] (hf : Continuous f) :
    4/5 ≤ ∫ x, root μ f (f x) ∂μ := by
  let g (s : ℝ) := μ.real {x | s ≤ root μ f (f x)}
  have anti : Antitone g := tail_anti μ (fun x => root μ f (f x))
  have h := (root_integrable μ hf).integral_eq_integral_Ioc_meas_le
    (Eventually.of_forall fun x => root_nonneg μ f (f x))
    (Eventually.of_forall fun x => root_le μ f (f x))
  rw [h,← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),← polynomial]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.sub (continuous_id.pow 4)).intervalIntegrable _ _)
    anti.intervalIntegrable ?_
  exact fun _ hs => coverage hf hs.1

/-- Supporting line at an interior point, with no continuity assumption
    at either end of the interval. -/
lemma support {I : Set ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ I g)
    {m l r : ℝ} (hl : l ∈ I) (hr : r ∈ I) (lo : l < m) (hi : m < r) :
    ∃ c : ℝ, ∀ t ∈ I, g t ≤ g m + c*(t-m) := by
  let S := ((fun t => (g t-g m)/(t-m)) '' (I ∩ Ioi m))
  have ne : S.Nonempty := ⟨_,mem_image_of_mem _ ⟨hr,hi⟩⟩
  have bound {t} (ht : t ∈ I) (lt : t < m) : ∀ s ∈ S, s ≤ (g m-g t)/(m-t) := by
    rintro _ ⟨u,hu,rfl⟩
    exact hg.slope_anti_adjacent ht hu.1 lt hu.2
  have bounded : BddAbove S := ⟨_,fun _ h => bound hl lo _ h⟩
  refine ⟨sSup S,fun t ht => ?_⟩
  rcases lt_trichotomy t m with lt|eq|gt
  · have h := (le_div_iff₀ (sub_pos.mpr lt)).mp (csSup_le ne (bound ht lt))
    linarith only [h]
  · simp [eq]
  · have h := (div_le_iff₀ (sub_pos.mpr gt)).mp
      (le_csSup bounded (show (g t-g m)/(t-m) ∈ S from ⟨t,⟨ht,gt⟩,rfl⟩))
    linarith only [h]

end PachSelection.Centroid
