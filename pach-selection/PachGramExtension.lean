module

public import PachSphericalContinuity

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Finset Matrix MeasureTheory ProbabilityTheory Orthant WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι κ ν : Type} [Fintype κ] [Fintype ν]

private def projectedMask (I : Finset ι) (x : EuclideanSpace ℝ (↥I)) := positiveMask x.ofLp

private lemma projectedMask_measurable (I : Finset ι) : Measurable (projectedMask I) :=
  (positiveMask_measurable _).comp (PiLp.continuous_ofLp 2 (fun _ : ↥I => ℝ)).measurable

private lemma chance_projected (I : Finset ι) (u : ι → κ → ℝ) :
    chance I u = ∫ y, projectedMask I y ∂(stdGaussian (EuclideanSpace ℝ κ)).map
      (projectRows (Matrix.of fun i : ↥I => u i.val)) := by
  let U : Matrix (↥I) κ ℝ := Matrix.of fun i => u i.val
  have hm : Measurable (fun x => projectedMask I (projectRows U x)) :=
    (projectedMask_measurable I).comp (continuous_projectRows U).measurable
  rw [integral_map (continuous_projectRows U).measurable.aemeasurable
    (projectedMask_measurable I).aestronglyMeasurable,← map_pi_eq_stdGaussian,
    integral_map (by fun_prop) hm.aestronglyMeasurable,chance]
  apply integral_congr_ae
  filter_upwards with x
  exact (Finset.prod_coe_sort (s := I) (f := fun i => if 0 < u i ⬝ᵥ x then (1:ℝ) else 0)).symm

/-- The same Gram gives the same mass even after a change of ambient
dimension, without any rank assumption on either system. -/
theorem chance_congr (I : Finset ι) {u : ι → κ → ℝ} {v : ι → ν → ℝ}
    (he : gram u = gram v) : chance I u = chance I v := by
  let U : Matrix (↥I) κ ℝ := Matrix.of fun i => u i.val
  let V : Matrix (↥I) ν ℝ := Matrix.of fun i => v i.val
  have h : U * Uᵀ = V * Vᵀ := by
    ext i j
    exact congrFun (congrFun he i.val) j.val
  rw [chance_projected,chance_projected,map_eq_of_rowGram h]

lemma gram_symmetric (u : ι → κ → ℝ) (i j : ι) : gram u i j = gram u j i := dotProduct_comm _ _

lemma gram_matrix (u : ι → κ → ℝ) : Matrix.of (gram u) = Matrix.of u * (Matrix.of u)ᵀ := rfl

variable [Fintype ι]

/-- A square representative of every system, not just spanning systems. -/
theorem square_rows (u : ι → κ → ℝ) : ∃ v : ι → ι → ℝ, gram v = gram u := by
  classical
  have hp : 0 ≤ Matrix.of (gram u) := by
    rw [gram_matrix]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_self_mul_conjTranspose (Matrix.of u)).nonneg
  let B := CFC.sqrt (Matrix.of (gram u))
  have hb : Bᵀ = B := by
    have he : Bᴴ = B := (CFC.sqrt_nonneg (Matrix.of (gram u))).isSelfAdjoint
    simpa using he
  have h : B * Bᵀ = Matrix.of (gram u) := by rw [hb]; exact CFC.sqrt_mul_sqrt_self _ hp
  exact ⟨fun i j => B i j,funext fun i => funext fun j => congrArg (fun M : Matrix ι ι ℝ => M i j) h⟩

end PachSelection.Spherical
