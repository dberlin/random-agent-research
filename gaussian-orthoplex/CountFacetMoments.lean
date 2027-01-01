module

public import CountFacetCompetitor
public import CountFacetMarginal
public import CountMomentPressure

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

/-- Stationarity in an affine one-dimensional deformation supplies the needed combined
moment directly, without an unbounded-polytope divergence theorem. -/
theorem facet_moment_identity {u : I → E} (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective u)
    {t : ℝ} (ht : 0 < t) (hmin : ∀ w : I → E, (∀ j, ‖w j‖ = 1) → polyMass u t ≤ polyMass w t)
    (i : I) :
    polyMass u t - (∫ s in Iic t, (s ^ 2 + t * s) * facetSection u t i s ∂gaussianReal 0 1) =
      ∑ j, t * (⟪u j, u i⟫ ^ 2 + ⟪u j, u i⟫) * (gaussianPDFReal 0 1 t * facetSection u t j t) := by
  have hg (s : ℝ) : |facetSection u t i s| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ facetSection u t i s from measureReal_nonneg)]
    exact measureReal_le_one
  have h := (shiftedMass_hasDerivAt t (facetSection_measurable u t i) hg).sub
    (affine_variation hu hinj ht i)
  have he := offset_competitor_min hu hmin (u i)
  have hd : HasDerivAt (fun r => offsetMass (fun j => perturbedNormal (u i) (u j) r)
        (fun j => t * ‖perturbedNormal (u i) (u j) r‖))
        (shiftedMass t (facetSection u t i) 0 -
          (∫ s in Iic t, (s ^ 2 + t * s) * facetSection u t i s ∂gaussianReal 0 1) -
          ∑ j, t * (⟪u j, u i⟫ ^ 2 + ⟪u j, u i⟫) * (gaussianPDFReal 0 1 t * facetSection u t j t)) 0 := by
    simpa only [Pi.sub_def, sub_sub_cancel] using h
  have hz := he.hasDerivAt_eq_zero hd
  rw [shiftedMass_zero, facet_marginal_mass hu] at hz
  exact sub_eq_zero.mp hz

theorem pressureRow_eq_marginal {u : I → E} (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective u)
    {t : ℝ} (ht : 0 < t) (hmin : ∀ w : I → E, (∀ j, ‖w j‖ = 1) → polyMass u t ≤ polyMass w t)
    (hF : 0 < polyMass u t) (i : I) :
    pressureRow u (fun j => gaussianPDFReal 0 1 t * facetSection u t j t / polyMass u t) t i =
      (∫ s in Iic t, (s ^ 2 + t * s) * facetSection u t i s ∂gaussianReal 0 1) / polyMass u t := by
  apply (eq_div_iff hF.ne').mpr
  have he := facet_moment_identity hu hinj ht hmin i
  have hrev : (∫ s in Iic t, (s ^ 2 + t * s) * facetSection u t i s ∂gaussianReal 0 1) =
      polyMass u t - ∑ j, t * (⟪u j, u i⟫ ^ 2 + ⟪u j, u i⟫) *
        (gaussianPDFReal 0 1 t * facetSection u t j t) := by rw [← he, sub_sub_cancel]
  rw [hrev]
  unfold pressureRow
  rw [sub_mul, sub_mul, one_mul, sub_sub, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (u i) (u j)]
  field_simp

end GaussianOrthoplex.Count
