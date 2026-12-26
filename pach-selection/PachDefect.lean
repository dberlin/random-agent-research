module
public import PachTail

@[expose] public section
namespace PachSelection
open Matrix Finset

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}

/-- Orthogonal projection onto the eigenspaces strictly below a threshold. -/
noncomputable def thinProjector (h : A.IsHermitian) (a : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let U : Matrix (Fin d) (Fin d) ℝ := h.eigenvectorUnitary
  U * diagonal (fun j => if h.eigenvalues j < a then (1 : ℝ) else 0) * Uᴴ

theorem thinProjector_spec (h : A.PosSemidef) (a : ℝ) :
    let P := thinProjector h.isHermitian a
    P.PosSemidef ∧ P * P = P ∧ P.trace = weakCount h.isHermitian a ∧
    (A + a • P - a • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  let e := h.isHermitian.eigenvalues
  let f := fun j => if e j < a then (1 : ℝ) else 0
  let U : Matrix (Fin d) (Fin d) ℝ := h.isHermitian.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary
  have hd : U * diagonal e * Uᴴ = A := by
    have hs := h.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at hs
    exact hs.symm
  let P := U * diagonal f * Uᴴ
  refine ⟨(posSemidef_diagonal_iff.mpr (show ∀ i, 0 ≤ f i by intro i; unfold f; split <;> simp)).mul_mul_conjTranspose_same U, ?_, ?_, ?_⟩
  · change P * P = P
    have hf : diagonal f * diagonal f = diagonal f := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      simp [f]
    unfold P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, mul_one,
      Matrix.mul_assoc U, hf]
  · change P.trace = _
    unfold P
    rw [trace_mul_cycle, hu, one_mul, trace_diagonal, ← Equiv.sum_comp (Tuple.sort e) f]
    simp [f, e, weakCount]
  · have hk : (diagonal e + a • diagonal f - a • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
      rw [← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add, diagonal_sub]
      apply posSemidef_diagonal_iff.mpr
      intro i
      change 0 ≤ e i + a * f i - a * 1
      by_cases hi : e i < a
      · simpa [f, hi] using (show 0 ≤ e i from h.eigenvalues_nonneg i)
      · simpa [f, hi] using sub_nonneg.mpr (le_of_not_gt hi)
    have hm := hk.mul_mul_conjTranspose_same U
    rw [mul_sub, mul_add, sub_mul, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, mul_one, hv, hd] at hm
    exact hm

variable {B H : Fin d → Matrix (Fin d) (Fin d) ℝ} {v : Fin d → Fin d → ℝ}
  {γ a : ℝ} {z w : Fin d → ℝ}

/-- Sum single-color spectral bounds on any subfamily with dominated weights.
The remaining row, covariance, and unused color contributions are PSD. -/
theorem pencil_projector_bound (hB : ∀ i, (B i).PosSemidef) (hH : ∀ i, (H i).PosSemidef)
    (hz : ∀ i, 0 < z i) (hγ : 0 < γ) (a : ℝ) (S : Finset (Fin d))
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ z i)
    (he : A = ∑ i, z i • (vecMulVec (v i) (v i) + γ • (H i + B i))) :
    (A + (γ * a) • (∑ i ∈ S, w i • thinProjector (hH i).isHermitian a) -
      (γ * a * ∑ i ∈ S, w i) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  let V := fun i => vecMulVec (v i) (v i)
  have hV (i) : (V i).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v i)
  let P := fun i => thinProjector (hH i).isHermitian a
  let C := fun i => z i • (V i + γ • (H i + B i))
  have hC (i) : (C i).PosSemidef :=
    ((hV i).add (((hH i).add (hB i)).smul hγ.le)).smul (hz i).le
  have part (i) (hi : i ∈ S) :
      (C i + (γ * a) • (w i • P i) - (γ * a * w i) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    have h1 := ((hV i).add ((hB i).smul hγ.le)).smul (hz i).le
    have h2 := ((hH i).smul hγ.le).smul (sub_nonneg.mpr (hw i hi).2)
    have h3 := (((thinProjector_spec (hH i) a).2.2.2).smul hγ.le).smul (hw i hi).1
    convert (h1.add h2).add h3 using 1
    unfold C P
    module
  have hh := (posSemidef_sum (univ \ S) (fun i _ => hC i)).add (posSemidef_sum S part)
  change A = ∑ i, C i at he
  rw [he, ← sum_sdiff (subset_univ S), Finset.smul_sum, Finset.mul_sum, Finset.sum_smul,
    add_assoc, add_sub_assoc, ← sum_add_distrib, ← sum_sub_distrib]
  exact hh

end PachSelection
