module

public import CodeTheorem

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

/-- One-dimensional layer-cake expression for the biorthogonal probability of correct decoding. -/
noncomputable def biorthogonalProbability (d : ℕ) (a : ℝ) : ℝ :=
  (Real.exp (-(a ^ 2) / 2) / (2 * d)) * ∫ r in Ioi (0 : ℝ),
    1 - ((gaussianReal 0 1).real (Icc (-(Real.log r / a)) (Real.log r / a))) ^ d

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem signedONB_decoding {v : I → E} (hsv : IsSignedONB v) {a : ℝ} (ha : 0 < a) :
    bestDecoding v a = biorthogonalProbability d a := by
  rw [bestDecoding_eq (signedONB_unit hsv) ha, codeMoment_layers (signedONB_unit hsv) ha,
    biorthogonalProbability]
  simp_rw [signedONB_probability v hsv]

theorem bestDecoding_attained {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {a : ℝ} (ha : 0 < a) :
    IsGreatest {p : ℝ | ∃ D : E → I, Measurable D ∧ decodeSuccess u a D = p} (bestDecoding u a) := by
  rw [bestDecoding_eq hu ha]
  exact maximum_decoding_identity hu ha

/-- Joint optimum over all labelings and all measurable decision rules. -/
theorem optimal_code_probability (d : ℕ) [NeZero d] {a : ℝ} (ha : 0 < a) :
    IsGreatest {p : ℝ | ∃ (u : Fin (2 * d) → EuclideanSpace ℝ (Fin d))
      (D : EuclideanSpace ℝ (Fin d) → Fin (2 * d)),
      (∀ i, ‖u i‖ = 1) ∧ Measurable D ∧ decodeSuccess u a D = p} (biorthogonalProbability d a) := by
  obtain ⟨v, hsv⟩ := exists_signedONB d
  rw [← signedONB_decoding hsv ha]
  constructor
  · obtain ⟨D, hD, he⟩ := (bestDecoding_attained (signedONB_unit hsv) ha).1
    exact ⟨v, D, signedONB_unit hsv, hD, he⟩
  · rintro p ⟨u, D, hu, hD, rfl⟩
    exact ((bestDecoding_attained hu ha).2 ⟨D, hD, rfl⟩).trans
      (biorthogonal_code_optimal hu hsv ha).1

theorem code_attains_optimum_iff {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {a : ℝ} (ha : 0 < a) :
    (∃ D : E → I, Measurable D ∧ decodeSuccess u a D = biorthogonalProbability d a) ↔ IsSignedONB u := by
  obtain ⟨v, hsv⟩ := exists_signedONB d
  rw [← signedONB_decoding hsv ha, ← (biorthogonal_code_optimal hu hsv ha).2]
  have he := bestDecoding_attained hu ha
  constructor
  · intro h
    exact le_antisymm (biorthogonal_code_optimal hu hsv ha).1 (he.2 h)
  · intro h
    rw [← h]
    exact he.1

end GaussianOrthoplex
