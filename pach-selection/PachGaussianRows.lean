module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

/-- Pairing a Euclidean Gaussian direction with the rows of a matrix. -/
def projectRows (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  toLp 2 (A *ᵥ x.ofLp)

omit [Fintype ι] in
lemma continuous_projectRows (A : Matrix ι κ ℝ) : Continuous (projectRows A) := by
  classical
  exact (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
    (A.toLin'.continuous_of_finiteDimensional.comp (PiLp.continuous_ofLp 2 (fun _ : κ => ℝ)))

lemma projectRows_adjoint (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ ι) :
    ⟪projectRows A x,t⟫ = ⟪x,projectRows Aᵀ t⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, projectRows, star_trivial]
  rw [dotProduct_comm (Aᵀ *ᵥ t.ofLp), dotProduct_transpose_mulVec]

lemma projectRows_norm (A : Matrix ι κ ℝ) (t : EuclideanSpace ℝ ι) :
    ‖projectRows Aᵀ t‖ ^ 2 = t.ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ t.ofLp) := by
  rw [← real_inner_self_eq_norm_sq, ← projectRows_adjoint A]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, projectRows, ofLp_toLp, star_trivial,
    mulVec_mulVec]

lemma charFun_projectRows (A : Matrix ι κ ℝ) (t : EuclideanSpace ℝ ι) :
    charFun ((stdGaussian (EuclideanSpace ℝ κ)).map (projectRows A)) t =
      charFun (stdGaussian (EuclideanSpace ℝ κ)) (projectRows Aᵀ t) := by
  rw [charFun_apply, integral_map (continuous_projectRows A).measurable.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop)), charFun_apply]
  simp only [projectRows_adjoint A]

/-- The Gaussian image is determined by the Gram matrix, even when the
matrices have different input dimensions. -/
theorem map_eq_of_rowGram {A : Matrix ι κ ℝ} {B : Matrix ι ν ℝ} (he : A * Aᵀ = B * Bᵀ) :
    (stdGaussian (EuclideanSpace ℝ κ)).map (projectRows A) =
      (stdGaussian (EuclideanSpace ℝ ν)).map (projectRows B) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_projectRows, charFun_projectRows, charFun_stdGaussian, charFun_stdGaussian]
  have h : ‖projectRows Aᵀ t‖ = ‖projectRows Bᵀ t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [projectRows_norm, projectRows_norm, he]
  rw [h]

end PachSelection.Orthant
