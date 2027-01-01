module

public import CodeOptimum
public import FacetAssembly

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem codeMoment_comparison {u v : I → E} (hu : ∀ i, ‖u i‖ = 1)
    (hsv : IsSignedONB v) {a : ℝ} (ha : 0 < a) :
    codeMoment u a ≤ codeMoment v a ∧ (codeMoment u a = codeMoment v a ↔ IsSignedONB u) := by
  have hv := signedONB_unit hsv
  by_cases hsu : IsSignedONB u
  · have he := codeMoment_signed_eq hu hv hsu hsv ha
    exact ⟨he.le, iff_of_true he hsu⟩
  have hlt := codeMoment_strict_of_cdf hu hv hsv ha (fun t ht => by
    obtain ⟨hle, heq⟩ := gaussian_orthoplex u hu t ht
    exact lt_of_le_of_ne hle fun h => hsu (heq.mp h.symm))
  exact ⟨hlt.le, iff_of_false hlt.ne hsu⟩

/-- Every positive amplitude separately characterizes the optimal codebook. -/
theorem biorthogonal_code_optimal {u v : I → E} (hu : ∀ i, ‖u i‖ = 1)
    (hsv : IsSignedONB v) {a : ℝ} (ha : 0 < a) :
    bestDecoding u a ≤ bestDecoding v a ∧ (bestDecoding u a = bestDecoding v a ↔ IsSignedONB u) :=
  bestDecoding_comparison_of_moments hu hsv ha (codeMoment_comparison hu hsv ha)

/-- A tie with a signed basis at even one positive amplitude implies a signed basis. -/
theorem biorthogonal_code_equality {u v : I → E} (hu : ∀ i, ‖u i‖ = 1)
    (hsv : IsSignedONB v) :
    (∃ a : ℝ, 0 < a ∧ bestDecoding u a = bestDecoding v a) ↔ IsSignedONB u := by
  constructor
  · rintro ⟨a, ha, he⟩
    exact (biorthogonal_code_optimal hu hsv ha).2.mp he
  · intro h
    exact ⟨1, one_pos, (biorthogonal_code_optimal hu hsv one_pos).2.mpr h⟩

end GaussianOrthoplex
