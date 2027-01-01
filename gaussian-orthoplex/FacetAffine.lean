module

public import FacetSubstitution
public import FacetCut

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace

namespace GaussianOrthoplex
noncomputable section

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

def perturbedNormal (p w : E) (r : ℝ) := w + r • (w - ⟪w, p⟫ • p)

def perturbedLevel (p w : E) (t r : ℝ) := t + r * (t + t * ⟪w, p⟫)

private theorem perturbed_halfspace {p : E} (hp : ‖p‖ = 1) (w x : E) (s t : ℝ)
    {r : ℝ} (hr : 0 < 1 + r) :
    ⟪perturbedNormal p w r, slicePoint p x s⟫ ≤ perturbedLevel p w t r ↔
      ⟪w, slicePoint p x ((s - r * t) / (1 + r))⟫ ≤ t := by
  rw [perturbedNormal, perturbedLevel, inner_add_left, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, slicePoint_projection hp, slicePoint_inner p w x s, slicePoint_inner]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hr]
  rw [mul_add (1 + r), ← mul_assoc (1 + r) ((s - r * t) / (1 + r)), mul_div_cancel₀ _ hr.ne']
  constructor <;> intro h <;> linarith only [h]

private theorem perturbed_slice {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (i : I) (t s : ℝ)
    {r : ℝ} (hr : 0 < 1 + r) :
    (∫ x, {y | ∀ j, ⟪perturbedNormal (u i) (u j) r, y⟫ ≤ perturbedLevel (u i) (u j) t r}.indicator
      (1 : E → ℝ) (slicePoint (u i) x s) ∂stdGaussian E) =
      (Iic t).indicator (facetSection u t i) ((s - r * t) / (1 + r)) := by
  let z := (s - r * t) / (1 + r)
  let A := {y | ∀ j, ⟪perturbedNormal (u i) (u j) r, y⟫ ≤ perturbedLevel (u i) (u j) t r}
  let B := {x | ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x z⟫ ≤ t}
  have hB : MeasurableSet B := (measurable_others u (fun _ => t) i).preimage
    (show Measurable (fun x => slicePoint (u i) x z) by unfold slicePoint; fun_prop)
  have he (x : E) : slicePoint (u i) x s ∈ A ↔ z ≤ t ∧ x ∈ B := by
    constructor
    · intro h
      have hh (j : I) : ⟪u j, slicePoint (u i) x z⟫ ≤ t :=
        (perturbed_halfspace (hu i) (u j) x s t hr).mp (h j)
      exact ⟨by simpa only [slicePoint_projection (hu i)] using hh i, fun j _ => hh j⟩
    · rintro ⟨hz, hx⟩ j
      apply (perturbed_halfspace (hu i) (u j) x s t hr).mpr
      by_cases hj : j = i
      · subst j
        rw [slicePoint_projection (hu i)]
        exact hz
      exact hx j hj
  change (∫ x, A.indicator (1 : E → ℝ) (slicePoint (u i) x s) ∂stdGaussian E) =
    (Iic t).indicator (facetSection u t i) z
  by_cases hz : z ≤ t
  · rw [Set.indicator_of_mem (show z ∈ Iic t from hz)]
    change _ = (stdGaussian E).real B
    rw [← integral_indicator_one hB]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Set.indicator, he, hz, true_and, Pi.one_apply]
  · rw [Set.indicator_of_notMem (show z ∉ Iic t from hz)]
    have h (x : E) : slicePoint (u i) x s ∉ A := fun hx => hz ((he x).mp hx).1
    simp only [Set.indicator_of_notMem (h _), integral_zero]

theorem affine_offset_mass {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (i : I) (t : ℝ)
    {r : ℝ} (hr : 0 < 1 + r) :
    offsetMass (fun j => perturbedNormal (u i) (u j) r) (fun j => perturbedLevel (u i) (u j) t r) =
      shiftedMass t (facetSection u t i) r := by
  let v (j : I) := perturbedNormal (u i) (u j) r
  let a (j : I) := perturbedLevel (u i) (u j) t r
  let g := fun z : E × ℝ => slicePoint (u i) z.1 z.2
  let f := {y | ∀ j, ⟪v j, y⟫ ≤ a j}.indicator (1 : E → ℝ)
  have hg : Measurable g := by unfold g slicePoint; fun_prop
  have hmap : ((stdGaussian E).prod (gaussianReal 0 1)).map g = stdGaussian E := slicePoint_map (hu i)
  have hf : Integrable f (((stdGaussian E).prod (gaussianReal 0 1)).map g) := by
    rw [hmap]
    exact (integrable_const (1 : ℝ)).indicator (measurable_facets v a)
  have he := integral_map hg.aemeasurable hf.aestronglyMeasurable
  rw [hmap] at he
  change (stdGaussian E).real {y | ∀ j, ⟪v j, y⟫ ≤ a j} = _
  rw [← integral_indicator_one (measurable_facets v a), ← shiftedMass_substitution t _ hr]
  refine he.trans ((integral_prod_symm _ (hf.comp_measurable hg)).trans ?_)
  exact integral_congr_ae (Eventually.of_forall fun s => perturbed_slice hu i t s hr)

end
end GaussianOrthoplex
