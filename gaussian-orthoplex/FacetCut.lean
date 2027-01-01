module

public import FacetLaw

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex
noncomputable section

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

def offsetMass (v : I → E) (a : I → ℝ) : ℝ :=
  (stdGaussian E).real {x | ∀ j, ⟪v j, x⟫ ≤ a j}

def cutFiber (p : E) (v : I → E) (a : I → ℝ) (x : E) : ℝ :=
  ∫ s, {y | ∀ j, ⟪v j, y⟫ ≤ a j}.indicator (1 : E → ℝ) (slicePoint p x s) ∂gaussianReal 0 1

def otherFlag (p : E) (v : I → E) (a : I → ℝ) (i : I) (x : E) (s : ℝ) : ℝ :=
  {y | ∀ j, j ≠ i → ⟪v j, y⟫ ≤ a j}.indicator (1 : E → ℝ) (slicePoint p x s)

def cutEndpoint (p w x : E) (a : ℝ) : ℝ :=
  (a - ⟪w - ⟪w, p⟫ • p, x⟫) / ⟪w, p⟫

theorem cutFiber_integral {p : E} (hp : ‖p‖ = 1) (v : I → E) (a : I → ℝ) :
    (∫ x, cutFiber p v a x ∂stdGaussian E) = offsetMass v a ∧
    Integrable (cutFiber p v a) (stdGaussian E) := by
  let f := {y | ∀ j, ⟪v j, y⟫ ≤ a j}.indicator (1 : E → ℝ)
  let g := fun z : E × ℝ => slicePoint p z.1 z.2
  have hf : Integrable f (stdGaussian E) := (integrable_const (1 : ℝ)).indicator (measurable_facets v a)
  have hg : Measurable g := by unfold g slicePoint; fun_prop
  have hfg : Integrable f (((stdGaussian E).prod (gaussianReal 0 1)).map g) := by
    rw [show ((stdGaussian E).prod (gaussianReal 0 1)).map g = stdGaussian E from slicePoint_map hp]
    exact hf
  exact ⟨(slicePoint_integral hp hf).symm.trans (integral_indicator_one (measurable_facets v a)),
    (hfg.comp_measurable hg).integral_prod_left⟩

private theorem cutFiber_eq {p : E} {v : I → E} (a : I → ℝ) (i : I) (x : E) (b : ℝ)
    (hc : 0 < ⟪v i, p⟫) :
    cutFiber p v (Function.update a i b) x =
      ∫ s in Iic (cutEndpoint p (v i) x b), gaussianPDFReal 0 1 s * otherFlag p v a i x s := by
  rw [cutFiber, integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  let y := slicePoint p x s
  have hi : ⟪v i, y⟫ ≤ b ↔ s ∈ Iic (cutEndpoint p (v i) x b) := by
    unfold y cutEndpoint
    rw [slicePoint_inner, mem_Iic, le_div_iff₀ hc]
    constructor <;> intro h <;> linarith only [h]
  have hall : (∀ j, ⟪v j, y⟫ ≤ Function.update a i b j) ↔
      s ∈ Iic (cutEndpoint p (v i) x b) ∧ ∀ j, j ≠ i → ⟪v j, y⟫ ≤ a j := by
    constructor
    · intro h
      exact ⟨hi.mp (by simpa only [Function.update_self] using h i),
        fun j hj => by simpa only [Function.update_of_ne hj] using h j⟩
    · rintro ⟨hs, h⟩ j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact hi.mpr hs
      rw [Function.update_of_ne hj]
      exact h j hj
  change gaussianPDFReal 0 1 s • {z | ∀ j, ⟪v j, z⟫ ≤ Function.update a i b j}.indicator
    (1 : E → ℝ) y = _
  by_cases hs : s ∈ Iic (cutEndpoint p (v i) x b)
  · rw [Set.indicator_of_mem hs, smul_eq_mul]
    congr 1
    change _ = {z | ∀ j, j ≠ i → ⟪v j, z⟫ ≤ a j}.indicator (1 : E → ℝ) y
    simp [Set.indicator, hall, hs]
  · have hy : y ∉ {z | ∀ j, ⟪v j, z⟫ ≤ Function.update a i b j} := fun h => hs (hall.mp h).1
    rw [Set.indicator_of_notMem hy, smul_zero, Set.indicator_of_notMem hs]

theorem cutFiber_sub {p : E} {v : I → E} (a : I → ℝ) (i : I) (x : E) (b c : ℝ)
    (hc : 0 < ⟪v i, p⟫) :
    cutFiber p v (Function.update a i c) x - cutFiber p v (Function.update a i b) x =
      ∫ s in cutEndpoint p (v i) x b..cutEndpoint p (v i) x c,
        gaussianPDFReal 0 1 s * otherFlag p v a i x s := by
  have hm : MeasurableSet {s | ∀ j, j ≠ i → ⟪v j, slicePoint p x s⟫ ≤ a j} :=
    (measurable_others v a i).preimage (show Measurable (slicePoint p x) by unfold slicePoint; fun_prop)
  have hf : Integrable (fun s => gaussianPDFReal 0 1 s * otherFlag p v a i x s) := by
    refine ((integrable_gaussianPDFReal 0 1).indicator hm).congr (Filter.Eventually.of_forall fun s => ?_)
    simp [otherFlag, Set.indicator]
  rw [cutFiber_eq a i x c hc, cutFiber_eq a i x b hc,
    intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]

end
end GaussianOrthoplex
