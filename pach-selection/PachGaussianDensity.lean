module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal
variable {ι : Type} [Fintype ι]

def iid (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

def density (x : ι → ℝ) := ∏ i, gaussianPDFReal 0 1 (x i)

lemma density_nonneg (x : ι → ℝ) : 0 ≤ density x :=
  prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ (x i)

lemma density_integrable : Integrable (density (ι := ι)) :=
  Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ => gaussianPDFReal 0 1)
    (fun _ => integrable_gaussianPDFReal _ _)

/-- Identify the product density by testing rectangles. -/
theorem iid_eq_density (ι : Type) [Fintype ι] :
    iid ι = volume.withDensity (fun x => ENNReal.ofReal (density x)) := by
  apply Measure.pi_eq
  intro s _
  rw [withDensity_apply', ← ofReal_integral_eq_lintegral_ofReal density_integrable.restrict
    (ae_of_all _ density_nonneg)]
  change ENNReal.ofReal (∫ x in Set.univ.pi s, density x ∂Measure.pi (fun _ => volume)) = _
  rw [Measure.restrict_pi_pi]
  unfold density
  rw [integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

lemma density_eq (x : ι → ℝ) : density x =
    (√(2*π))⁻¹ ^ Fintype.card ι * exp (-(x ⬝ᵥ x)/2) := by
  simp only [density, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, prod_mul_distrib,
    prod_const, card_univ, ← exp_sum, ← sum_div, sum_neg_distrib, dotProduct, sq]

/-- Product coordinates with a standard Gaussian law; we keep the constant
explicit so that it cancels in a ratio after the linear substitution. -/
theorem integral_iid (f : (ι → ℝ) → ℝ) :
    ∫ x, f x ∂iid ι = (√(2*π))⁻¹ ^ Fintype.card ι * ∫ x, f x * exp (-(x ⬝ᵥ x)/2) := by
  rw [iid_eq_density, integral_withDensity_eq_integral_toReal_smul₀
    density_integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (density_nonneg x), density_eq, smul_eq_mul]
    ring

end PachSelection.Orthant
