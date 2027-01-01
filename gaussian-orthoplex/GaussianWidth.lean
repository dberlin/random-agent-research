module

public import ExpectedPeak

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

noncomputable def hullSupport (K : Set E) (z : E) : ℝ :=
  sSup ((fun y => ⟪z, y⟫) '' K)

/-- Gaussian normalization of width. No identification with a spherical integral is used. -/
noncomputable def gaussianMeanWidth (K : Set E) : ℝ :=
  (∫ z, hullSupport K z + hullSupport K (-z) ∂stdGaussian E) / (∫ z, ‖z‖ ∂stdGaussian E)

variable [NeZero d]

theorem hullSupport_eq_peak (u : I → E) (z : E) :
    hullSupport (convexHull ℝ (range u)) z = codePeak u z := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨i, hi⟩ := codePeak_attained u z
    exact ⟨u i, subset_convexHull ℝ (range u) (mem_range_self i), (real_inner_comm _ _).trans hi⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hc : Convex ℝ {w | ⟪z, w⟫ ≤ codePeak u z} :=
      convex_halfSpace_le (innerSL ℝ z).toLinearMap.isLinear _
    refine convexHull_min ?_ hc hy
    rintro _ ⟨i, rfl⟩
    exact (real_inner_comm _ _).trans_le (le_codePeak u z i)

theorem gaussian_norm_mean_pos (d : ℕ) [NeZero d] :
    0 < ∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let _ := standard_euclidean_open_pos d
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  exact integral_pos_of_integrable_nonneg_ne_zero continuous_norm IsGaussian.integrable_id.norm
    (fun _ => norm_nonneg _) (x := b 0) (by rw [b.orthonormal.1]; exact one_ne_zero)

theorem gaussianMeanWidth_eq_peak {u : I → E} (hu : ∀ i, ‖u i‖ = 1) :
    gaussianMeanWidth (convexHull ℝ (range u)) =
      (2 * ∫ x, codePeak u x ∂stdGaussian E) / (∫ x, ‖x‖ ∂stdGaussian E) := by
  have hmap : (stdGaussian E).map (fun z => -z) = stdGaussian E :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hf : Integrable (codePeak u) ((stdGaussian E).map (fun z => -z)) := by
    rw [hmap]
    exact codePeak_integrable hu
  have hn : Measurable (fun z : E => -z) := by fun_prop
  have he := integral_map hn.aemeasurable hf.aestronglyMeasurable
  rw [hmap] at he
  unfold gaussianMeanWidth
  simp_rw [hullSupport_eq_peak]
  have hneg : Integrable (fun z => codePeak u (-z)) (stdGaussian E) := hf.comp_measurable hn
  rw [integral_add (codePeak_integrable hu) hneg, ← he, two_mul]

theorem gaussianMeanWidth_comparison {u v : I → E} (hu : ∀ i, ‖u i‖ = 1) (hsv : IsSignedONB v) :
    gaussianMeanWidth (convexHull ℝ (range u)) ≤ gaussianMeanWidth (convexHull ℝ (range v)) ∧
    (gaussianMeanWidth (convexHull ℝ (range u)) = gaussianMeanWidth (convexHull ℝ (range v)) ↔
      IsSignedONB u) := by
  rw [gaussianMeanWidth_eq_peak hu, gaussianMeanWidth_eq_peak (signedONB_unit hsv)]
  have h := gaussian_expected_maximum hu hsv
  have hp := gaussian_norm_mean_pos d
  exact ⟨(div_le_div_iff_of_pos_right hp).mpr (mul_le_mul_of_nonneg_left h.1 (by norm_num)),
    (div_left_inj₀ hp.ne').trans ((mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)).trans h.2)⟩

end GaussianOrthoplex
