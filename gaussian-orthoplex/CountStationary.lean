module

public import CountPressure
public import CountProfile
public import CountGaussianScalar
public import CountDuplicates
public import CountPressureDomain
public import CountFacetMoments
public import CountFacetPrekopa

@[expose] public section
open ProbabilityTheory MeasureTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ} [NeZero d] [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

theorem count_stationary (hd : 2 ≤ d) (hm : m ≠ 2 * d) {u : I → E} (hu : ∀ i, ‖u i‖ = 1)
    {t : ℝ} (ht : 0 < t) (hmin : IsMinOn (fun v => polyMass v t) {v : I → E | ∀ i, ‖v i‖ = 1} u) :
    ∃ S, HasDerivAt (polyMass u) (polyMass u t * S) t ∧ t * S < d * (p t + b (z d m) t) := by
  let _ := standard_euclidean_open_pos d
  have hmin' (v : I → E) (hv : ∀ i, ‖v i‖ = 1) : polyMass u t ≤ polyMass v t :=
    isMinOn_iff.mp hmin v hv
  have hinj : Function.Injective u := minimizing_tuple_injective hd (stdGaussian E) hu ht
    (measure_ne_top _ _) (fun v hv => (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (measure_ne_top _ _)).mp (hmin' v hv))
  have hF : 0 < polyMass u t := pressure_probability_pos (stdGaussian _) hu ht
  let θ (i : I) := gaussianPDFReal 0 1 t * facetSection u t i t / polyMass u t
  have hp (i : I) : 0 < facetSection u t i t :=
    facet_positive hu hinj ht i t ⟨neg_lt_self ht, le_rfl⟩
  have hθ (i : I) : 0 < θ i := div_pos (mul_pos (gaussianPDFReal_pos 0 1 t one_ne_zero) (hp i)) hF
  refine ⟨∑ i, θ i, ?_, ?_⟩
  · have he : polyMass u t * (∑ i, θ i) =
        ∑ i, gaussianPDFReal 0 1 t * facetSection u t i t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ hF.ne'
    rw [he]
    exact polyMass_hasDerivAt hu hinj ht
  have hpos (i : I) : ∀ s ∈ Ioo (-t) t, 0 < facetSection u t i s := fun s hs =>
    facet_positive hu hinj ht i s ⟨hs.1, hs.2.le⟩
  have hz : -1 < z d m := z_gt_neg_one
  refine strict_pressure hm ht (standard_mass_pos t ht) (φ := gaussianPDFReal 0 1 t) rfl (p_pos ht)
    (b_root hz ht) (b_gt_half hz ht) hu hθ ?_ ?_
  · intro i
    have h := section_scalar ht hF (facetSection_measurable u t i) (fun _ => measureReal_nonneg)
      (hpos i) (hp i) (facetSection_logConcave u t i) (facet_marginal_mass hu i t)
    exact h.1.trans_eq (pressureRow_eq_marginal hu hinj ht hmin' hF i).symm
  · intro i he
    exact section_scalar_eq ht hF (facetSection_measurable u t i) (fun _ => measureReal_nonneg)
      (hpos i) (hp i) (facetSection_logConcave u t i) (facet_marginal_mass hu i t)
      (he.trans (pressureRow_eq_marginal hu hinj ht hmin' hF i))

end GaussianOrthoplex.Count
