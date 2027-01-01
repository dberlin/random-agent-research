module

public import PressureBenchmark
public import PressureComparison
public import PressureCube
public import PressureDuplicates

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)
local notation "pdf₀" => gaussianPDFReal 0 1

noncomputable def standardMass (t : ℝ) := (gaussianReal 0 1).real (Icc (-t) t)

/-- All analytic inputs are restricted to distinct minimizing tuples. -/
def DistinctMinimizerMoments (d : ℕ) : Prop :=
  ∀ (u : Fin (2 * d) → EuclideanSpace ℝ (Fin d)), (∀ i, ‖u i‖ = 1) → Function.Injective u →
    ∀ t : ℝ, 0 < t →
    (∀ v : Fin (2 * d) → EuclideanSpace ℝ (Fin d), (∀ i, ‖v i‖ = 1) →
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, ⟪u i, x⟫ ≤ t} ≤
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, ⟪v i, x⟫ ≤ t}) →
    ∃ θ : Fin (2 * d) → ℝ, (∀ i, 0 < θ i) ∧
      HasDerivAt (fun s => (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, ⟪u i, x⟫ ≤ s})
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, ⟪u i, x⟫ ≤ t} * ∑ i, θ i) t ∧
      (∀ i, (1 - 2 * t * pdf₀ t / standardMass t) * (2 - pdf₀ t / (standardMass t * θ i)) ≤
        pressureRow u θ t i) ∧
      (∀ i, (1 - 2 * t * pdf₀ t / standardMass t) * (2 - pdf₀ t / (standardMass t * θ i)) =
        pressureRow u θ t i → ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin d)),
          (∀ j, ⟪u j, x⟫ ≤ t) → -t ≤ ⟪u i, x⟫)

theorem standard_comparison_of_distinct_moments (hm : DistinctMinimizerMoments d)
    (u : I → E) (hu : ∀ i, ‖u i‖ = 1) (t : ℝ) (ht : 0 < t) :
    ((gaussianReal 0 1).real (Icc (-t) t)) ^ d ≤ (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t} ∧
    ((stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t} = ((gaussianReal 0 1).real (Icc (-t) t)) ^ d ↔
      IsSignedONB u) := by
  let _ := standard_euclidean_open_pos d
  refine comparison_of_minimizer_moments (stdGaussian E) (q := standardMass) (φ := gaussianPDFReal 0 1)
    (fun v hv s _ => standard_hyperplane_null v hv s) standard_mass_pos
    (fun _ _ => measureReal_le_one) standard_mass_hasDerivAt ?_
    (fun v hv s _ => signedONB_probability v hv s) u hu t ht
  intro v hv s hs hmin
  exact hm v hv (minimizing_tuple_injective (stdGaussian E) hv hs hmin) s hs hmin

end GaussianOrthoplex
