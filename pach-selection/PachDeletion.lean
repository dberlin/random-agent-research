module

public import Mathlib

/-! Clipped capacity in §7.3: deleting unit-ball rows and weighting the retained Gram matrix. -/

@[expose] public section

namespace PachSelection

open Matrix Finset WithLp

/-- The singular case needs no inverse. Otherwise the Schur complement of
the retained block is a scalar bounded by the deleted diagonal entry. -/
private theorem det_le_retained_block {m n : Type*} [Unique m] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {M : Matrix (m ⊕ n) (m ⊕ n) ℝ}
    (hM : M.PosSemidef) (h : M.toBlocks₁₁ default default ≤ 1) :
    M.det ≤ M.toBlocks₂₂.det := by
  by_cases hz : M.det = 0
  · rw [hz]
    exact (hM.submatrix Sum.inr).det_nonneg
  have hD : M.toBlocks₂₂.PosDef :=
    (hM.posDef_iff_det_ne_zero.mpr hz).submatrix Sum.inr_injective
  have hB : M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
    ext i j
    exact (hM.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
  let := hD.isUnit.invertible
  conv_lhs => rw [← M.fromBlocks_toBlocks, det_fromBlocks₂₂, invOf_eq_nonsing_inv,
    hB, det_unique (n := m), Matrix.sub_apply]
  exact mul_le_of_le_one_right hD.det_pos.le ((sub_le_self _
    (hD.inv.posSemidef.mul_mul_conjTranspose_same M.toBlocks₁₂).diag_nonneg).trans h)

variable {ι κ : Type*} [Fintype κ]

/-- Gram matrix of the rows indexed by `I`. -/
noncomputable def rowGram (v : ι → κ → ℝ) (I : Finset ι) : Matrix I I ℝ :=
  let X := Matrix.of fun i : I => v i
  X * Xᵀ

theorem rowGram_posSemidef (v : ι → κ → ℝ) (I : Finset ι) : (rowGram v I).PosSemidef := by
  simpa only [rowGram, conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose (Matrix.of fun i : I => v i)

variable [DecidableEq ι] {I J : Finset ι} {v : ι → κ → ℝ} {w : ι → ℝ}

/-- Deleting rows cannot lower squared volume. Only the rows actually deleted
must lie in the Euclidean unit ball. No independence or size assumption is needed. -/
theorem rowGram_det_le_of_subset (hJI : J ⊆ I) (hv : ∀ i ∈ I \ J, ‖toLp 2 (v i)‖ ≤ 1) :
    (rowGram v I).det ≤ (rowGram v J).det := by
  suffices (rowGram v (I \ J ∪ J)).det ≤ (rowGram v J).det by
    rwa [sdiff_union_of_subset hJI] at this
  refine Finset.induction_on' (motive := fun s => (rowGram v (s ∪ J)).det ≤ (rowGram v J).det)
    (I \ J) ?_ ?_
  · exact (congrArg (fun s => (rowGram v s).det) (Finset.empty_union J)).le
  · intro i s hi _ his ih
    rw [insert_union, ← singleton_union]
    have hdis : Disjoint ({i} : Finset ι) (s ∪ J) :=
      disjoint_singleton_left.mpr fun h => (mem_union.mp h).elim his (mem_sdiff.mp hi).2
    let e := Equiv.Finset.union _ _ hdis
    rw [← det_submatrix_equiv_self e]
    refine le_trans (det_le_retained_block ((rowGram_posSemidef v _).submatrix e) ?_) ih
    change v i ⬝ᵥ v i ≤ 1
    have he := real_inner_self_eq_norm_sq (toLp 2 (v i))
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial] at he
    rw [he]
    exact pow_le_one₀ (norm_nonneg _) (hv i hi)

/-- Scaling each row by the square root of its weight multiplies squared
volume by the product of the weights, including when some weights vanish. -/
theorem weightedRowGram_det (v : ι → κ → ℝ) (hw : ∀ i ∈ J, 0 ≤ w i) :
    (rowGram (fun i => √(w i) • v i) J).det = (rowGram v J).det * ∏ i ∈ J, w i := by
  let D : Matrix J J ℝ := diagonal fun i => √(w i)
  have he : rowGram (fun i => √(w i) • v i) J = D * rowGram v J * D := by
    ext i j
    rw [show D = diagonal (fun i : J => √(w i)) from rfl, mul_diagonal, diagonal_mul]
    change (√(w i) • v i) ⬝ᵥ (√(w j) • v j) = √(w i) * (v i ⬝ᵥ v j) * √(w j)
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm (√(w j)), mul_assoc]
  rw [he, det_mul, det_mul, mul_comm D.det, mul_assoc, ← sq]
  congr 1
  rw [show D = diagonal (fun i : J => √(w i)) from rfl, det_diagonal, ← prod_pow,
    ← prod_coe_sort J w]
  exact prod_congr rfl fun i _ => Real.sq_sqrt (hw i i.property)

/-- Weighted lower bound for the retained rows in the clipped capacity estimate. -/
theorem le_weightedRowGram_det (hJI : J ⊆ I) (hv : ∀ i ∈ I \ J, ‖toLp 2 (v i)‖ ≤ 1)
    (hw : ∀ i ∈ J, 0 ≤ w i) :
    (rowGram v I).det * ∏ i ∈ J, w i ≤ (rowGram (fun i => √(w i) • v i) J).det := by
  rw [weightedRowGram_det v hw]
  exact mul_le_mul_of_nonneg_right (rowGram_det_le_of_subset hJI hv) (prod_nonneg hw)

end PachSelection

end
