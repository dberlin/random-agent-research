module

public import PachOrthant

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

omit [DecidableEq ι] in
lemma block_posDef (hp : Positive I A) : (block I A).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.ext
    intro i j
    change star (A j.val i.val) = A i.val j.val
    rw [star_trivial, hp.1 j.val j.property i.val i.property]
  intro x hx
  classical
  let v (i : ι) := if hi : i ∈ I then x ⟨i,hi⟩ else 0
  have hv (i : ↥I) : v i.val = x i := by simp [v, i.property]
  have hn : ∃ i ∈ I, v i ≠ 0 := by
    by_contra! h
    exact hx (funext fun i => (hv i).symm.trans (h i.val i.property))
  have hs (f : ι → ℝ) : (∑ i ∈ I, f i) = ∑ i : ↥I, f i.val := (sum_attach I f).symm
  have h := hp.2 v hn
  rw [hs] at h
  apply h.trans_eq
  rw [star_trivial]
  unfold mulVec dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [hs, mul_sum]
  exact sum_congr rfl fun j _ => by rw [hv, hv, mul_assoc]; rfl

/-- The square root is taken only on the positive definite principal block,
not on the (singular) full normal Gram matrix. -/
theorem block_factor (hp : Positive I A) :
    ∃ B : Matrix (↥I) (↥I) ℝ, B.det ≠ 0 ∧ B * Bᵀ = block I A := by
  have h := block_posDef hp
  have hn := h.posSemidef.nonneg
  let B := CFC.sqrt (block I A)
  have hu : IsUnit B := (CFC.isUnit_sqrt_iff _ hn).mpr h.isUnit
  have hb : Bᵀ = B := by
    have he : Bᴴ = B := (CFC.sqrt_nonneg (block I A)).isSelfAdjoint
    simpa using he
  exact ⟨B, (B.isUnit_iff_isUnit_det.mp hu).ne_zero, by rw [hb]; exact CFC.sqrt_mul_sqrt_self _ hn⟩

/-- Whitening: the Mahalanobis exponent at the image equals the standard
Euclidean exponent before applying the covariance factor. -/
lemma kernel_mulVec {B : Matrix (↥I) (↥I) ℝ} (hb : B.det ≠ 0) (he : B * Bᵀ = block I A)
    (x : ↥I → ℝ) : kernel I A (B *ᵥ x) = Real.exp (-(x ⬝ᵥ x)/2) := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hb
  have hu' : IsUnit Bᵀ.det := by rw [det_transpose]; exact hu
  have h : Bᵀ * ((block I A)⁻¹ * B) = 1 := by
    rw [← he, Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul B hu, Matrix.mul_one,
      mul_nonsing_inv _ hu']
  rw [kernel, dotProduct_comm, ← dotProduct_transpose_mulVec, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, h, one_mulVec]

end PachSelection.Orthant
