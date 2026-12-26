module

public import Mathlib
public import PachMajorization

@[expose] public section

namespace PachSelection

open Matrix
open scoped Matrix

variable {d : ℕ} {B : Fin d → Matrix (Fin d) (Fin d) ℝ} {z : Fin d → ℝ}

/-- The diagonal of each color in the supplied orthogonal basis, indexed
first by basis vector and then by color. -/
noncomputable def basisWeights (B : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (j i : Fin d) : ℝ :=
  (Uᴴ * B i * U) j j

/-- The deficit of the substochastic matrix is exactly the trace deficit.
No positivity or ordering of the coefficients is needed for this identity. -/
theorem basisWeights_spec (hB : ∀ i, (B i).PosSemidef)
    (hsum : (1 - ∑ i, B i).PosSemidef) (htr : ∀ i, (B i).trace ≤ 1)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    {β : Fin d → ℝ} (hdiag : Uᴴ * (∑ i, z i • B i) * U = diagonal β) :
    (∀ j i, 0 ≤ basisWeights B U j i) ∧
    (∀ j, ∑ i, basisWeights B U j i ≤ 1) ∧
    (∀ i, ∑ j, basisWeights B U j i ≤ 1) ∧
    (∑ j, ∑ i, basisWeights B U j i) = ∑ i, (B i).trace ∧
    (∀ j, β j = ∑ i, basisWeights B U j i * z i) := by
  have col (i) : ∑ j, basisWeights B U j i = (B i).trace := by
    change (Uᴴ * B i * U).trace = _
    rw [trace_mul_cycle, hU', one_mul]
  refine ⟨fun j i => ((hB i).conjTranspose_mul_mul_same U).diag_nonneg, ?_,
    fun i => (col i).trans_le (htr i), ?_, ?_⟩
  · intro j
    have h := (hsum.conjTranspose_mul_mul_same U).diag_nonneg (i := j)
    rw [mul_sub, sub_mul, mul_one, hU, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.sub_apply, one_apply_eq, Matrix.sum_apply, sub_nonneg] at h
    exact h
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => col i
  · intro j
    have h := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A j j) hdiag.symm
    simpa only [diagonal_apply_eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      basisWeights, mul_comm (z _)] using h

/-- The real symmetric weighted sum admits the spectral theorem even for signed weights. -/
theorem weighted_isHermitian (hB : ∀ i, (B i).PosSemidef) (z : Fin d → ℝ) :
    (∑ i, z i • B i).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (hB i).isHermitian.smul (show IsSelfAdjoint (z i) from rfl)

/-- Sort the colors and spectral directions independently. The eigenvalues in
Mathlib's `eigenvalues` are indexed by the original type, not in sorted order. -/
theorem spectral_substochastic_image (hB : ∀ i, (B i).PosSemidef)
    (hsum : (1 - ∑ i, B i).PosSemidef) (htr : ∀ i, (B i).trace ≤ 1) (z : Fin d → ℝ) :
    let ξ := (weighted_isHermitian hB z).eigenvalues
    ∃ W : Fin d → Fin d → ℝ, (∀ j i, 0 ≤ W j i) ∧
      (∀ j, ∑ i, W j i ≤ 1) ∧ (∀ i, ∑ j, W j i ≤ 1) ∧
      (∑ j, ∑ i, W j i) = ∑ i, (B i).trace ∧
      (∀ j, ξ (Tuple.sort ξ j) = ∑ i, W j i * z (Tuple.sort z i)) := by
  let hA := weighted_isHermitian hB z
  let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
  have hd : Uᴴ * (∑ i, z i • B i) * U = diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at h
    exact h
  obtain ⟨hn, hr, hc, hm, hi⟩ := basisWeights_spec hB hsum htr
    (Unitary.coe_star_mul_self hA.eigenvectorUnitary)
    (Unitary.coe_mul_star_self hA.eigenvectorUnitary) hd
  let p := Tuple.sort hA.eigenvalues
  let q := Tuple.sort z
  refine ⟨fun j i => basisWeights B U (p j) (q i), fun j i => hn _ _, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [Equiv.sum_comp q (basisWeights B U (p j))]
    exact hr _
  · intro i
    rw [Equiv.sum_comp p (fun j => basisWeights B U j (q i))]
    exact hc _
  · simp_rw [Equiv.sum_comp q (basisWeights B U _)]
    exact (Equiv.sum_comp p (fun j => ∑ i, basisWeights B U j i)).trans hm
  · intro j
    exact (hi (p j)).trans (Equiv.sum_comp q (fun i => basisWeights B U (p j) i * z i)).symm

/-- The mixed linear/affine comparison in the clipped capacity argument. -/
theorem spectral_mixed_prod_le (hB : ∀ i, (B i).PosSemidef)
    (hsum : (1 - ∑ i, B i).PosSemidef) (htr : ∀ i, (B i).trace ≤ 1)
    {ε : ℝ} (hmass : (d : ℝ) - ε ≤ ∑ i, (B i).trace) (hε : ε < 1)
    (hz : ∀ i, 0 < z i) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    let ξ := (weighted_isHermitian hB z).eigenvalues
    let f (i : Fin d) (x : ℝ) := if i.val < r then t * x else 1 + t ^ 2 * x
    (∏ i, f i ((1 - ε) * z (Tuple.sort z i))) ≤ ∏ i, f i (ξ (Tuple.sort ξ i)) := by
  obtain ⟨W, hn, hr, hc, hm, hi⟩ := spectral_substochastic_image hB hsum htr z
  exact substochastic_mixed_prod_le hn hr hc (hmass.trans_eq hm.symm) hε
    (fun i => hz (Tuple.sort z i)) (Tuple.monotone_sort z) hi
    (Tuple.monotone_sort (weighted_isHermitian hB z).eigenvalues) r ht

/-- The unshifted determinant bound for the fallback, with unsorted weights. -/
theorem weighted_det_lower_bound (hB : ∀ i, (B i).PosSemidef)
    (hsum : (1 - ∑ i, B i).PosSemidef) (htr : ∀ i, (B i).trace ≤ 1)
    {ε : ℝ} (hmass : (d : ℝ) - ε ≤ ∑ i, (B i).trace) (hε : ε < 1)
    (hz : ∀ i, 0 < z i) :
    (1 - ε) ^ d * (∏ i, z i) ≤ (∑ i, z i • B i).det := by
  let hA := weighted_isHermitian hB z
  have h := spectral_mixed_prod_le hB hsum htr hmass hε hz d one_pos
  rw [hA.det_eq_prod_eigenvalues]
  simpa only [Fin.isLt, ite_true, one_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Equiv.prod_comp (Tuple.sort z) z,
    Equiv.prod_comp (Tuple.sort hA.eigenvalues) hA.eigenvalues, RCLike.ofReal_real_eq_id,
    id_eq] using h

end PachSelection
