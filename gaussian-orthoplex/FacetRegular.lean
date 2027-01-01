module

public import FacetSection
public import PressureGaussian

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem standard_nonzero_hyperplane_null {v : E} (hv : v ≠ 0) (s : ℝ) :
    stdGaussian E {x | ⟪v, x⟫ = s} = 0 := by
  have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine measure_mono_null ?_ (standard_hyperplane_null _ hn (‖v‖⁻¹ * s))
  intro x hx
  change ⟪‖v‖⁻¹ • v, x⟫ = _
  rw [real_inner_smul_left, show ⟪v, x⟫ = s from hx]

private theorem strict_cross {u : I → E} (hu : ∀ j, ‖u j‖ = 1)
    (hinj : Function.Injective u) {i j : I} (hji : j ≠ i) : ⟪u j, u i⟫ < 1 := by
  refine lt_of_le_of_ne (real_inner_le_one_of_norm_eq_one (hu j) (hu i)) fun he => ?_
  exact hji (hinj ((inner_eq_one_iff_of_norm_eq_one (hu j) (hu i)).mp he))

theorem facet_no_ties {u : I → E} (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective u)
    {t : ℝ} (ht : 0 < t) (i : I) :
    ∀ᵐ x ∂stdGaussian E, ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x t⟫ ≠ t := by
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hji => ?_
  by_cases h : u j - ⟪u j, u i⟫ • u i = 0
  · refine Eventually.of_forall fun x => ?_
    rw [slicePoint_inner, h, inner_zero_left, zero_add]
    exact (mul_lt_of_lt_one_right ht (strict_cross hu hinj hji)).ne
  · refine ae_iff.mpr (measure_mono_null ?_
      (standard_nonzero_hyperplane_null h (t - t * ⟪u j, u i⟫)))
    intro x hx
    have he := not_not.mp hx
    rw [slicePoint_inner] at he
    exact eq_sub_of_add_eq he

theorem facet_positive {u : I → E} (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective u)
    {t : ℝ} (ht : 0 < t) (i : I) (s : ℝ) (hs : s ∈ Ioc (-t) t) : 0 < facetSection u t i s := by
  let _ := standard_euclidean_open_pos d
  have h0 (j : I) (hji : j ≠ i) : ⟪u j, slicePoint (u i) 0 s⟫ < t := by
    rw [slicePoint_inner, inner_zero_right, zero_add]
    rcases lt_trichotomy s 0 with hs0 | hs0 | hs0
    · have h := mul_le_mul_of_nonpos_left (neg_one_le_real_inner_of_norm_eq_one (hu j) (hu i)) hs0.le
      linarith only [h, hs.1]
    · rw [hs0, zero_mul]
      exact ht
    · exact (mul_lt_of_lt_one_right hs0 (strict_cross hu hinj hji)).trans_le hs.2
  have ho : IsOpen {x : E | ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x s⟫ < t} := by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
    apply isOpen_lt _ continuous_const
    unfold slicePoint
    fun_prop
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  refine ((ho.measure_pos (stdGaussian E) ⟨0, h0⟩).trans_le (measure_mono ?_)).ne'
  exact fun _ hx j hji => (hx j hji).le

end GaussianOrthoplex
