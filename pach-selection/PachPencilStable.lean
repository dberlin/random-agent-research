module

public import Mathlib

/-! Stability of the determinantal pencil in the coefficient extraction argument. -/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace PachSelection

variable {ι n : Type*} [Fintype ι] [Fintype n]

/-- In the open upper half-planes the kernel is exactly the common kernel.
Take the imaginary part of the quadratic form to rule out cancellation. -/
theorem psdPencil_mulVec_eq_zero_iff {B : ι → Matrix n n ℂ} (hB : ∀ i, (B i).PosSemidef)
    {z : ι → ℂ} (hz : ∀ i, 0 < (z i).im) (x : n → ℂ) :
    (∑ i, z i • B i) *ᵥ x = 0 ↔ ∀ i, B i *ᵥ x = 0 := by
  constructor
  · intro hx
    let q (i : ι) := star x ⬝ᵥ (B i *ᵥ x)
    have hq (i : ι) : 0 ≤ (q i).re ∧ 0 = (q i).im :=
      Complex.nonneg_iff.mp ((hB i).dotProduct_mulVec_nonneg x)
    have hsum : ∑ i, z i * q i = 0 := by
      simpa only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, dotProduct_zero, q] using congrArg (fun v => star x ⬝ᵥ v) hx
    have him : ∑ i, (z i).im * (q i).re = 0 := by
      simpa only [Complex.im_sum, Complex.mul_im, fun i => (hq i).2.symm,
        mul_zero, zero_add, Complex.zero_im] using congrArg Complex.im hsum
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hz j).le (hq j).1)).mp him i (Finset.mem_univ i)
    exact (hB i).dotProduct_mulVec_zero_iff.mp
      (Complex.ext (mul_eq_zero.mp hi |>.resolve_left (hz i).ne') (hq i).2.symm)
  · intro hx
    simp [sum_mulVec, smul_mulVec, hx]

variable [DecidableEq n]

open scoped MatrixOrder in
private theorem posSemidef_complexify {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (M.map (algebraMap ℝ ℂ)).PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have hstar : (star B).map (algebraMap ℝ ℂ) = (B.map (algebraMap ℝ ℂ))ᴴ := by
    ext i j
    simp [star_eq_conjTranspose]
  rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hstar]
  exact posSemidef_conjTranspose_mul_self _

variable {A : ι → Matrix n n ℝ}

/-- One singular value of the pencil in the open upper half-planes forces
singularity at every complex parameter, via the same nonzero kernel vector. -/
theorem det_psdPencil_stable_or_zero (hA : ∀ i, (A i).PosSemidef) :
    (∀ z : ι → ℂ, (∀ i, 0 < (z i).im) →
      (∑ i, z i • (A i).map (algebraMap ℝ ℂ)).det ≠ 0) ∨
    (∀ w : ι → ℂ, (∑ i, w i • (A i).map (algebraMap ℝ ℂ)).det = 0) := by
  by_cases h : ∃ x : n → ℂ, x ≠ 0 ∧ ∀ i, (A i).map (algebraMap ℝ ℂ) *ᵥ x = 0
  · obtain ⟨x, hx, hker⟩ := h
    right
    intro w
    refine exists_mulVec_eq_zero_iff.mp ⟨x, hx, ?_⟩
    simp only [sum_mulVec, smul_mulVec, hker, smul_zero, Finset.sum_const_zero]
  · left
    intro z hz hdet
    obtain ⟨x, hx, hker⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    exact h ⟨x, hx, (psdPencil_mulVec_eq_zero_iff
      (fun i => posSemidef_complexify (hA i)) hz x).mp hker⟩

/-- A positive definite sum excludes the identically singular alternative. -/
theorem det_psdPencil_ne_zero (hA : ∀ i, (A i).PosSemidef) (hs : (∑ i, A i).PosDef)
    {z : ι → ℂ} (hz : ∀ i, 0 < (z i).im) :
    (∑ i, z i • (A i).map (algebraMap ℝ ℂ)).det ≠ 0 := by
  rcases det_psdPencil_stable_or_zero hA with h | h
  · exact h z hz
  · have hdet := (map_ne_zero (algebraMap ℝ ℂ)).mpr hs.det_pos.ne'
    rw [RingHom.map_det, map_sum] at hdet
    exact (hdet (by simpa only [one_smul, RingHom.mapMatrix_apply] using h (fun _ => 1))).elim

/-- The two independent variable families in the perturbed row determinant.
The rows may vanish and no nonsingularity hypothesis is needed. -/
theorem det_rankOnePencil_stable_or_zero (y : ι → n → ℝ) {G : ι → Matrix n n ℝ}
    (hG : ∀ i, (G i).PosSemidef) :
    (∀ u v : ι → ℂ, (∀ i, 0 < (u i).im) → (∀ i, 0 < (v i).im) →
      (∑ i, (u i • (vecMulVec (y i) (y i)).map (algebraMap ℝ ℂ) +
        v i • (G i).map (algebraMap ℝ ℂ))).det ≠ 0) ∨
    (∀ u v : ι → ℂ, (∑ i, (u i • (vecMulVec (y i) (y i)).map (algebraMap ℝ ℂ) +
        v i • (G i).map (algebraMap ℝ ℂ))).det = 0) := by
  let B : ι ⊕ ι → Matrix n n ℝ := Sum.elim (fun i => vecMulVec (y i) (y i)) G
  have hB : ∀ i, (B i).PosSemidef := by
    rintro (i | i)
    · simpa only [B, Sum.elim_inl, star_trivial] using posSemidef_vecMulVec_self_star (y i)
    · exact hG i
  rcases det_psdPencil_stable_or_zero hB with h | h
  · left
    intro u v hu hv
    have hz : ∀ i, 0 < (Sum.elim u v i).im := by
      rintro (i | i)
      · exact hu i
      · exact hv i
    simpa only [Fintype.sum_sum_type, Finset.sum_add_distrib, B, Sum.elim_inl, Sum.elim_inr]
      using h (Sum.elim u v) hz
  · right
    intro u v
    simpa only [Fintype.sum_sum_type, Finset.sum_add_distrib, B, Sum.elim_inl, Sum.elim_inr]
      using h (Sum.elim u v)

end PachSelection

end
