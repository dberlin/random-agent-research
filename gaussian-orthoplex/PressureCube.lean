module

public import PressurePairs

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

private theorem cube_preimage (u : I → E) (b : OrthonormalBasis (Fin d) ℝ E)
    (e : Fin d × Bool ≃ I) (he : ∀ k s, u (e (k, s)) = if s then -b k else b k) (t : ℝ) :
    (fun x : Fin d → ℝ => ∑ k, x k • b k) ⁻¹' {y | ∀ i, ⟪u i, y⟫ ≤ t} =
      univ.pi (fun _ => Icc (-t) t) := by
  ext x
  have hx (k : Fin d) : ⟪b k, ∑ j, x j • b j⟫ = x k := by
    simp [inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  change (∀ i, ⟪u i, ∑ j, x j • b j⟫ ≤ t) ↔ ∀ k ∈ (univ : Set (Fin d)), x k ∈ Icc (-t) t
  constructor
  · intro h k _
    have hneg := h (e (k, true))
    have hpos := h (e (k, false))
    simp only [he, Bool.false_eq_true, ↓reduceIte, inner_neg_left, hx] at hneg hpos
    exact ⟨neg_le.mp hneg, hpos⟩
  · intro h i
    obtain ⟨⟨k, s⟩, rfl⟩ := e.surjective i
    have hk := h k (mem_univ _)
    cases s
    · simpa only [he, Bool.false_eq_true, ↓reduceIte, hx] using hk.2
    · simpa only [he, ↓reduceIte, inner_neg_left, hx] using (neg_le.mpr hk.1)

theorem signedONB_probability (u : I → E) (hu : IsSignedONB u) (t : ℝ) :
    (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t} = ((gaussianReal 0 1).real (Icc (-t) t)) ^ d := by
  obtain ⟨b, e, he⟩ := hu
  have hm : MeasurableSet {x | ∀ i, ⟪u i, x⟫ ≤ t} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun _ =>
      (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hc : Continuous (fun x : Fin d → ℝ => ∑ k, x k • b k) := by fun_prop
  rw [measureReal_def, stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_apply hc.measurable hm,
    cube_preimage u b e he, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, measureReal_def]

end GaussianOrthoplex
