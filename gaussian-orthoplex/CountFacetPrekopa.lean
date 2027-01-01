module

public import CountFacetSection
public import GaussianPrekopa

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count
noncomputable section

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

theorem facetSection_logConcave (u : I → E) (t : ℝ) (i : I) (a b x y : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    facetSection u t i x ^ a * facetSection u t i y ^ b ≤ facetSection u t i (a*x+b*y) := by
  have hs (s : ℝ) : MeasurableSet {z | ∀ j, j ≠ i → ⟪u j, slicePoint (u i) z s⟫ ≤ t} := by
    have hc : Continuous (fun z => slicePoint (u i) z s) := by unfold slicePoint; fun_prop
    exact (measurable_others u (fun _ => t) i).preimage hc.measurable
  refine gaussian_interpolate ha hb hab (hs x) (hs y) (hs _) ?_
  intro v hv w hw j hj
  have h₁ := hv j hj
  have h₂ := hw j hj
  rw [slicePoint_inner] at h₁ h₂ ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linear_combination a * h₁ + b * h₂ + t * hab

end
end GaussianOrthoplex.Count
