module

public import FaceCubicUniform
public import FaceStarCubic

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open ApexSection PolarComparison Spherical _root_.PachSelection.Orthant.Localization ChiThree FacetSimplex MeasureTheory Real WithLp
open scoped RealInnerProductSpace

/-- The angular mean hypothesis controls the genuine Gaussian success
probability for the full linear form, including the zero covector. -/
theorem cubic_mean (ι : Type) [DecidableEq ι] : CubicMean ι := by
  intro I r hc hr hs v hz u hu
  obtain ⟨T⟩ := chart_exists hc hs
  let w : Space := toLp 2 v
  have hm : 0 ≤ ∫ y in simplex (shape T.L), moment (T.axis w) ⟪w,T.z⟫ y := by
    apply nonneg_of_mul_nonneg_right _ cutScale_pos
    rw [← T.pair_test hr w]
    exact hz.ge
  have hv : Convex ℝ (simplex (shape T.L)) := by rw [simplex_hull]; exact convex_convexHull _ _
  have he := NeedleSelection.uniform_cubic (shape_compact T.L) hv (shape_positive T.L) hu
    (norm_nonneg w) (T.axis_bound w) hm
  let d := 0.017*(u*‖w‖)^3
  have h := T.threshold_test hr w u (1/2-d)
  have heq (x : ℝ) : 1/2-d-(1/2+Needle.skew (u*x)) = short d u x := by unfold short; ring
  rw [threshold_shortfall] at h
  simp only [heq] at h
  have hn : √(v ⬝ᵥ v) = ‖w‖ := by rw [show v ⬝ᵥ v = _ from self_dot w,sqrt_sq (norm_nonneg _)]
  rw [hn]
  exact sub_nonpos.mp (h.trans_le (mul_nonpos_of_nonneg_of_nonpos cutScale_pos.le he))

theorem cubic_retention (n : ℕ) : Retention n := retention_of_cubic (cubic_mean _)

end PachSelection.Orthant.Star
