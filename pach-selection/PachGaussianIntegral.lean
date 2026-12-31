module

public import PachGaussianFactor
public import PachGaussianDensity

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Matrix Real MeasureTheory Finset
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

/-- The Jacobian and normalizing constant are common to every test function. -/
lemma integral_factor {B : Matrix (↥I) (↥I) ℝ} (hb : B.det ≠ 0) (he : B * Bᵀ = block I A)
    {f : (↥I → ℝ) → ℝ} (hf : Measurable f) :
    ∫ x, f (B *ᵥ x) ∂iid (↥I) = ((√(2*π))⁻¹ ^ Fintype.card (↥I) * |B.det⁻¹|) *
      ∫ x, f x * kernel I A x := by
  let g (x : ↥I → ℝ) := f x * kernel I A x
  have hg : Measurable g := by
    apply hf.mul
    have hc : Continuous (kernel I A) := by
      unfold kernel mulVec dotProduct
      fun_prop
    exact hc.measurable
  have hmap := integral_map (μ := (volume : Measure (↥I → ℝ)))
    B.toLin'.continuous_of_finiteDimensional.measurable.aemeasurable hg.aestronglyMeasurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hb, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at hmap
  simp only [g, toLin'_apply, kernel_mulVec hb he] at hmap
  rw [integral_iid, mul_assoc, hmap]

/-- The coordinate product is precisely the indicator of the open orthant. -/
def positiveMask {κ : Type} [Fintype κ] (x : κ → ℝ) := ∏ i, if 0 < x i then (1:ℝ) else 0

lemma positiveMask_measurable (κ : Type) [Fintype κ] : Measurable (@positiveMask κ _) := by
  unfold positiveMask
  exact Finset.measurable_prod _ fun i _ => Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply i)) measurable_const measurable_const

/-- The integral defining the orthant ratio is an event probability, with
both constants eliminated using the integral of the constant function. -/
theorem probability_factor {B : Matrix (↥I) (↥I) ℝ} (hb : B.det ≠ 0) (he : B * Bᵀ = block I A) :
    (∫ x, positiveMask (B *ᵥ x) ∂iid (↥I)) = probability I A := by
  have h₀ := integral_factor hb he (f := fun _ => (1:ℝ)) measurable_const
  have h₁ := integral_factor hb he (positiveMask_measurable _)
  have hprob : IsProbabilityMeasure (iid (↥I)) := by unfold iid; infer_instance
  simp only [integral_const, probReal_univ, one_smul, one_mul] at h₀
  have hne : (∫ x, kernel I A x) ≠ 0 := by
    intro h
    rw [h, mul_zero] at h₀
    exact one_ne_zero h₀
  rw [h₁, probability, eq_div_iff hne]
  rw [mul_right_comm, ← h₀, one_mul]
  rfl

end PachSelection.Orthant
