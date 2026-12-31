module

public import PachTetraInterior

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Matrix Orthant Real Finset
variable {u : Frame} {i j k l : Index}

def dual (u : Frame) : Frame := (Matrix.of u)⁻¹ᵀ

lemma dual_independent (hu : LinearIndependent ℝ u) : LinearIndependent ℝ (dual u) := by
  have h : IsUnit (Matrix.of u) := Matrix.linearIndependent_row_iff_isUnit.mp hu
  exact (linearIndependent_row_iff_isUnit (A := (Matrix.of u)⁻¹ᵀ)).mpr
    ((isUnit_transpose _).mpr (isUnit_nonsing_inv_iff.mpr h))

lemma dual_matrix (u : Frame) : Matrix.of (gram (dual u)) = (Matrix.of (gram u))⁻¹ := by
  rw [gram_matrix,gram_matrix,Matrix.mul_inv_rev,← transpose_nonsing_inv]
  change (Matrix.of u)⁻¹ᵀ * (Matrix.of u)⁻¹ᵀᵀ = _
  rw [transpose_transpose]

lemma gram_isUnit (hu : LinearIndependent ℝ u) : IsUnit (Matrix.of (gram u)) := by
  have h : IsUnit (Matrix.of u) := linearIndependent_row_iff_isUnit.mp hu
  rw [gram_matrix]
  exact h.mul ((isUnit_transpose _).mpr h)

lemma dual_reciprocal (hu : LinearIndependent ℝ u) : Reciprocal (gram u) (gram (dual u)) := by
  refine ⟨gram_symmetric _,gram_pos (dual_independent hu),?_⟩
  intro i j h
  change (Matrix.of (gram u) * Matrix.of (gram (dual u))) i j = 0
  rw [dual_matrix,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (gram_isUnit hu)),one_apply_ne h]

lemma unitRows_gram (hu : LinearIndependent ℝ u) (i j : Index) :
    gram (unitRows u) i j = corr (gram u) i j := by
  have h := gram_pos hu i
  rw [corr,sqrt_mul h.le]
  change (√(gram u i i))⁻¹ • u i ⬝ᵥ ((√(gram u j j))⁻¹ • u j) = _
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,_root_.mul_inv_rev]
  change _ = (u i ⬝ᵥ u j) * _
  ring

lemma theta_dual (hu : LinearIndependent ℝ u) (p : Paired i j k l) :
    theta (gram u) i j = edge (unitRows (dual u)) k l := by
  have h : Essential u := ⟨independent_positive hu,strict_deletion hu⟩
  rw [theta_reciprocal h (dual_reciprocal hu) p,edge,unitRows_gram (dual_independent hu)]

lemma theta_symm (hu : LinearIndependent ℝ u) (i j : Index) :
    theta (gram u) i j = theta (gram u) j i := by
  by_cases he : i=j
  · subst j; rfl
  obtain ⟨k,l,h⟩ := complete_pair he
  rw [theta_dual hu h,theta_dual hu h.flip]

end PachSelection.Spherical.Tetra
