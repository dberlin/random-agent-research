module

public import PachGaussianDirection
public import PachConeDepth

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Finset Real
variable {ι κ : Type} [Fintype κ]

/-- Homogeneous strict halfspaces with normals in a common coordinate model. -/
def cut (W : ι → κ → ℝ) (I : Finset ι) : Set (κ → ℝ) := {x | ∀ i ∈ I, W i ⬝ᵥ x < 0}

lemma cut_open (W : ι → κ → ℝ) (I : Finset ι) : IsOpen (cut W I) := by
  have he : cut W I = ⋂ i : ↥I, {x | W i.val ⬝ᵥ x < 0} := by ext; simp [cut]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (show Continuous (fun x => W i.val ⬝ᵥ x) by unfold dotProduct; fun_prop) continuous_const

lemma cut_convex (W : ι → κ → ℝ) (I : Finset ι) : Convex ℝ (cut W I) := by
  intro x hx y hy a b ha hb hab i hi
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg (by linarith) (hy i hi)
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h (hx i hi))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy i hi).le)

lemma cut_radial (W : ι → κ → ℝ) (I : Finset ι) : radialSet (cut W I) := by
  intro r hr x
  simp only [cut, Set.mem_ofPred_eq, dotProduct_smul, smul_neg_iff_of_pos_left hr]

end PachSelection.Orthant

namespace PachSelection.FacetSimplex
open Matrix MeasureTheory ProbabilityTheory Orthant WithLp

variable {n : ℕ} {κ : Type} [Fintype κ] (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- Compute the simplex angle using any isometric normal realization, even
in a different dimension. The constraints outside `I` play no role. -/
theorem cut_probability (I : Finset ι) (hc : I.card < n+2) (W : ι → κ → ℝ)
    (hW : ∀ i ∈ I, ∀ j ∈ I, W i ⬝ᵥ W j = T.u i ⬝ᵥ T.u j) :
    (iid κ).real (cut W I) = T.weights.angle I := by
  let U : Matrix (↥I) κ ℝ := Matrix.of fun i => W i.val
  let V : Matrix (↥I) (Fin (n+1)) ℝ := Matrix.of fun i => T.u i.val
  have hUV : U * Uᵀ = V * Vᵀ := by
    ext i j
    exact hW _ i.property _ j.property
  let S := {y : EuclideanSpace ℝ (↥I) | ∀ i, y i < 0}
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) measurable_const
  have he := congrArg (fun μ : Measure (EuclideanSpace ℝ (↥I)) => μ S) (map_eq_of_rowGram hUV)
  rw [Measure.map_apply (continuous_projectRows U).measurable hS,
    Measure.map_apply (continuous_projectRows V).measurable hS, ← map_pi_eq_stdGaussian,
    Measure.map_apply (by fun_prop) ((continuous_projectRows U).measurable hS)] at he
  have h₁ : (toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) ⁻¹' (projectRows U ⁻¹' S) = cut W I := by
    ext x
    change (∀ i : ↥I, W i.val ⬝ᵥ x < 0) ↔ _
    simp [cut]
  have h₂ : projectRows V ⁻¹' S = T.inward I := by
    ext x
    change (∀ i : ↥I, T.u i.val ⬝ᵥ x.ofLp < 0) ↔ _
    simp [inward]
  rw [h₁, h₂] at he
  rw [← T.internalAngle_eq I, ← T.directionAngle_eq I hc]
  exact congrArg ENNReal.toReal he

end PachSelection.FacetSimplex
