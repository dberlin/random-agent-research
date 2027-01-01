module

public import FaceSchurProjection

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.SchurFrame
open Matrix Finset Real
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]

lemma dual_gram {R : Matrix τ κ ℝ} {w : τ → κ → ℝ} {h : τ → ℝ} (hp : ∀ i, 0 < h i)
    (he : ∀ i j, R i ⬝ᵥ w j = if i = j then h i else 0) : (R*Rᵀ).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    change star (R j ⬝ᵥ R i) = R i ⬝ᵥ R j
    rw [star_trivial,dotProduct_comm]
  intro v hv
  have hn : Rᵀ *ᵥ v ≠ 0 := by
    intro hh
    apply hv
    funext j
    have hz : w j ⬝ᵥ Rᵀ *ᵥ v = 0 := by rw [hh,dotProduct_zero]
    rw [dotProduct_transpose_mulVec] at hz
    have h₁ (i) : (R *ᵥ w j) i = if i = j then h i else 0 := he i j
    simp only [dotProduct,h₁,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at hz
    exact (mul_eq_zero.mp hz).resolve_right (hp j).ne'
  rw [star_trivial,← mulVec_mulVec]
  have h₁ : v ⬝ᵥ R *ᵥ (Rᵀ *ᵥ v) = (Rᵀ *ᵥ v) ⬝ᵥ (Rᵀ *ᵥ v) := by
    simpa only [transpose_transpose] using dotProduct_transpose_mulVec Rᵀ v (Rᵀ *ᵥ v)
  rw [h₁]
  exact lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) (fun h => hn (dotProduct_self_eq_zero.mp h.symm))

/-- Whiten the independent residual normals, so that `Bᵀ B` fixes the
entire span of their rows. -/
lemma intrinsic_frame {R : Matrix τ κ ℝ} (h : (R*Rᵀ).PosDef) :
    ∃ B : Matrix τ κ ℝ, ∀ i, Bᵀ *ᵥ (B *ᵥ R i) = R i := by
  let P := (R*Rᵀ)⁻¹
  let L := CFC.sqrt P
  have hp : 0 ≤ P := h.inv.posSemidef.nonneg
  have ht : Lᵀ = L := by
    have he : Lᴴ = L := (CFC.sqrt_nonneg P).isSelfAdjoint
    simpa using he
  have hs : L*L = P := CFC.sqrt_mul_sqrt_self _ hp
  let B := L*R
  have he : Bᵀ*B*Rᵀ = Rᵀ := by
    unfold B
    rw [transpose_mul,ht]
    calc
      _ = Rᵀ*((L*L)*(R*Rᵀ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hs]; unfold P; rw [Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr h.det_pos.ne'),Matrix.mul_one]
  refine ⟨B,fun i => ?_⟩
  have hi := congrArg (fun M => M *ᵥ (Pi.single i 1)) he
  rw [← mulVec_mulVec,← mulVec_mulVec,mulVec_single_one] at hi
  exact hi

omit [DecidableEq τ] in
lemma preserve_left {B : Matrix τ κ ℝ} {x : κ → ℝ} (hx : Bᵀ *ᵥ (B *ᵥ x) = x) (y : κ → ℝ) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ y := by
  have h := dotProduct_transpose_mulVec B y (B *ᵥ x)
  rw [hx,dotProduct_comm y x] at h
  exact h.symm

end PachSelection.Orthant.SchurFrame
