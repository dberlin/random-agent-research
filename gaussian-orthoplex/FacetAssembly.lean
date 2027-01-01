module

public import PressureStandard
public import FacetMoments
public import FacetPrekopa
public import SecantGaussian

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem distinct_minimizer_moments (d : ℕ) : DistinctMinimizerMoments d := by
  intro u hu hinj t ht hmin
  let _ := standard_euclidean_open_pos d
  have hF : 0 < polyMass u t := pressure_probability_pos (stdGaussian _) hu ht
  let θ (i : Fin (2 * d)) := gaussianPDFReal 0 1 t * facetSection u t i t / polyMass u t
  have hp (i : Fin (2 * d)) : 0 < facetSection u t i t :=
    facet_positive hu hinj ht i t ⟨neg_lt_self ht, le_rfl⟩
  have hθ (i : Fin (2 * d)) : 0 < θ i :=
    div_pos (mul_pos (gaussianPDFReal_pos 0 1 t one_ne_zero) (hp i)) hF
  have hrow (i : Fin (2 * d)) := section_scalar ht hF (facetSection_measurable u t i)
    (fun _ => measureReal_nonneg)
    (fun s hs => facet_positive hu hinj ht i s ⟨hs.1, hs.2.le⟩) (hp i)
    (facetSection_logConcave u t i) (facet_marginal_mass hu i t)
  refine ⟨θ, hθ, ?_, fun i => ?_, fun i he => ?_⟩
  · have he : polyMass u t * (∑ i, θ i) =
        ∑ i, gaussianPDFReal 0 1 t * facetSection u t i t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ hF.ne'
    change HasDerivAt (polyMass u) (polyMass u t * ∑ i, θ i) t
    rw [he]
    exact polyMass_hasDerivAt hu hinj ht
  · exact (hrow i).1.trans_eq (pressureRow_eq_marginal hu hinj ht hmin hF i).symm
  · exact facet_support_of_tail_zero hu ht i
      ((hrow i).2 (he.trans (pressureRow_eq_marginal hu hinj ht hmin hF i)))

theorem gaussian_orthoplex (u : I → E) (hu : ∀ i, ‖u i‖ = 1) (t : ℝ) (ht : 0 < t) :
    ((gaussianReal 0 1).real (Icc (-t) t)) ^ d ≤
      (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t} ∧
    ((stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t} = ((gaussianReal 0 1).real (Icc (-t) t)) ^ d ↔
      IsSignedONB u) :=
  standard_comparison_of_distinct_moments (distinct_minimizer_moments d) u hu t ht

end GaussianOrthoplex
