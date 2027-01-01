module

public import CountFacetSection
public import FacetLaw
public import PressureGaussian

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

theorem facetSection_measurable (u : I → E) (t : ℝ) (i : I) :
    Measurable (facetSection u t i) := by
  have hg : Measurable (fun z : ℝ × E => slicePoint (u i) z.2 z.1) := by
    unfold slicePoint
    fun_prop
  exact (measurable_measure_prodMk_left (ν := stdGaussian E)
    ((measurable_others u (fun _ => t) i).preimage hg)).ennreal_toReal

private theorem facet_slice_integral {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (i : I)
    (t s : ℝ) (f : ℝ → ℝ) :
    (∫ x, {y | ∀ j, ⟪u j, y⟫ ≤ t}.indicator (fun y => f ⟪u i, y⟫)
      (slicePoint (u i) x s) ∂stdGaussian E) =
      (Iic t).indicator (fun z => f z * facetSection u t i z) s := by
  let Q := {x | ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x s⟫ ≤ t}
  have hQ : MeasurableSet Q := (measurable_others u (fun _ => t) i).preimage
    (show Measurable (fun x => slicePoint (u i) x s) by unfold slicePoint; fun_prop)
  by_cases hs : s ≤ t
  · rw [Set.indicator_of_mem (show s ∈ Iic t from hs)]
    change _ = f s * (stdGaussian E).real Q
    rw [mul_comm (f s)]
    refine Eq.trans ?_ (integral_indicator_const (μ := stdGaussian E) (f s) hQ)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Q
    · have h : ∀ j, ⟪u j, slicePoint (u i) x s⟫ ≤ t := by
        intro j
        by_cases hji : j = i
        · rwa [hji, slicePoint_projection (hu i)]
        exact hx j hji
      simp only [Set.indicator_of_mem (show slicePoint (u i) x s ∈ {y | ∀ j, ⟪u j, y⟫ ≤ t} from h),
        Set.indicator_of_mem hx, slicePoint_projection (hu i)]
    · have h : slicePoint (u i) x s ∉ {y | ∀ j, ⟪u j, y⟫ ≤ t} :=
        fun h => hx (fun j _ => h j)
      simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem hx]
  · rw [Set.indicator_of_notMem (show s ∉ Iic t from hs)]
    have h (x : E) : slicePoint (u i) x s ∉ {y | ∀ j, ⟪u j, y⟫ ≤ t} := by
      intro hh
      have hhi := hh i
      rw [slicePoint_projection (hu i)] at hhi
      exact hs hhi
    simp only [Set.indicator_of_notMem (h _), integral_zero]

theorem facet_marginal_integral {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (i : I) (t : ℝ)
    {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    (∫ y in {y | ∀ j, ⟪u j, y⟫ ≤ t}, f ⟪u i, y⟫ ∂stdGaussian E) =
      ∫ s in Iic t, f s * facetSection u t i s ∂gaussianReal 0 1 := by
  let g := fun z : E × ℝ => slicePoint (u i) z.1 z.2
  let P := {y | ∀ j, ⟪u j, y⟫ ≤ t}
  have hp : MeasurableSet P := measurable_facets u (fun _ => t)
  have hg : Measurable g := by unfold g slicePoint; fun_prop
  have hmap : ((stdGaussian E).prod (gaussianReal 0 1)).map g = stdGaussian E := slicePoint_map (hu i)
  have hf' : Integrable f ((stdGaussian E).map (innerSL ℝ (u i))) := by
    rw [standard_unit_projection _ (hu i)]
    exact hf
  have hh : Integrable (P.indicator (fun y => f ⟪u i, y⟫))
      (((stdGaussian E).prod (gaussianReal 0 1)).map g) := by
    rw [hmap]
    exact (hf'.comp_measurable (innerSL ℝ (u i)).continuous.measurable).indicator hp
  have he := integral_map hg.aemeasurable hh.aestronglyMeasurable
  rw [hmap, integral_indicator hp] at he
  refine he.trans ((integral_prod_symm _ (hh.comp_measurable hg)).trans ?_)
  rw [← integral_indicator measurableSet_Iic]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => facet_slice_integral hu i t s f)

theorem facet_marginal_mass {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (i : I) (t : ℝ) :
    (∫ s in Iic t, facetSection u t i s ∂gaussianReal 0 1) = polyMass u t := by
  simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one, polyMass] using
    (facet_marginal_integral hu i t (integrable_const (1 : ℝ))).symm

end GaussianOrthoplex.Count
