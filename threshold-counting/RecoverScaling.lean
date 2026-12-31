module

public import RecoverNormalize

@[expose] public section

/-!
# Elementary normalization at an arbitrary outside fraction

Unlike `walkNormalization`, we keep the original Euclidean unit ball and the
mean second moment `ρ / (2t) • I`. The ceiling enters only the leverage bound,
not the scale of the second moment.
-/

namespace ThresholdCounting.Recover
open Finset Matrix
open scoped Classical

variable {V τ : Type*} [Fintype V] [Fintype τ] [DecidableEq τ]

/-- The whitening construction with explicit rescalings `√((ρh / (2t)) wᵥ)`.
The squared Euclidean length of a scaled vector is `ρh / (2t)` times its leverage. -/
theorem exists_scaling_weights (Y : V → τ → ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 1)
    (hh : 0 < Fintype.card V) (ht : 0 < Fintype.card τ)
    (hY : ∀ x : τ → ℝ, x ≠ 0 → ⌈ρ * Fintype.card V⌉₊ ≤
      (univ.filter fun v => Y v ⬝ᵥ x ≠ 0).card) :
    ∃ (w : V → ℝ) (E : Matrix τ τ ℝ), (∀ v, 0 < w v) ∧ IsUnit E ∧
      E * moment Y w * Eᵀ = 1 ∧
      let C := ρ * Fintype.card V / (2 * Fintype.card τ)
      let z := fun v => Real.sqrt (C * w v) • (E *ᵥ Y v)
      (∀ v, ∑ i, z v i ^ 2 ≤ 1) ∧ (∑ v, vecMulVec (z v) (z v)) = C • (1 : Matrix τ τ ℝ) := by
  let h : ℝ := Fintype.card V
  let t : ℝ := Fintype.card τ
  have hh' : 0 < h := Nat.cast_pos.mpr hh
  have ht' : 0 < t := Nat.cast_pos.mpr ht
  let q := ⌈ρ * h⌉₊
  have hq : 0 < q := Nat.ceil_pos.mpr (mul_pos hρ.1 hh')
  obtain ⟨w, hw, hpd, hlev⟩ := exists_leverage_le Y hq ht hY
  obtain ⟨E, hEu, hE⟩ := exists_whitening _ hpd
  refine ⟨w, E, hw, hEu, hE, ?_⟩
  let C := ρ * h / (2 * t)
  let z := fun v => Real.sqrt (C * w v) • (E *ᵥ Y v)
  have hC : 0 < C := div_pos (mul_pos hρ.1 hh') (mul_pos two_pos ht')
  have hsq (v : V) := Real.sq_sqrt (mul_pos hC (hw v)).le
  constructor
  · intro v
    have hEinv : Eᵀ * E = (moment Y w)⁻¹ := by
      have hEi : E⁻¹ * E = 1 := nonsing_inv_mul E ((isUnit_iff_isUnit_det E).mp hEu)
      symm
      apply inv_eq_right_inv
      calc moment Y w * (Eᵀ * E) = E⁻¹ * (E * moment Y w * Eᵀ) * E := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc E⁻¹ E, hEi, Matrix.one_mul]
        _ = 1 := by rw [hE, Matrix.mul_one, hEi]
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    calc ∑ i, z v i ^ 2 = C * leverage Y w v := by
            simp only [z, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsq,
              leverage, mul_assoc]
            congr 2
            rw [← hEinv, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
            simp [dotProduct, sq]
      _ ≤ C * (2 * t / q) := mul_le_mul_of_nonneg_left (hlev v) hC.le
      _ = ρ * h / q := by unfold C; field_simp
      _ ≤ 1 := (div_le_one hq').mpr (Nat.le_ceil _)
  · calc ∑ v, vecMulVec (z v) (z v) = C • (E * moment Y w * Eᵀ) := by
            simp only [moment, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
              mul_vecMulVec, vecMulVec_mul, vecMul_transpose, Finset.smul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            ext i j
            simp only [z, vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
            rw [mul_mul_mul_comm, ← sq, hsq, mul_assoc]
      _ = _ := by rw [hE]

/-- An invertible common map and strictly positive individual scalars put every
vector in the Euclidean unit ball, with exact mean outer product `ρ / (2t) • I`. -/
theorem exists_positive_scaling (Y : V → τ → ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 1)
    (hh : 0 < Fintype.card V) (ht : 0 < Fintype.card τ)
    (hY : ∀ x : τ → ℝ, x ≠ 0 → ⌈ρ * Fintype.card V⌉₊ ≤
      (univ.filter fun v => Y v ⬝ᵥ x ≠ 0).card) :
    ∃ (e : (τ → ℝ) ≃ₗ[ℝ] (τ → ℝ)) (c : V → ℝ) (z : V → τ → ℝ),
      (∀ v, 0 < c v) ∧ (∀ v, z v = c v • e (Y v)) ∧
      (∀ v, ‖(WithLp.toLp 2 (z v) : EuclideanSpace ℝ τ)‖ ≤ 1) ∧
      (Fintype.card V : ℝ)⁻¹ • (∑ v, vecMulVec (z v) (z v)) =
        (ρ / (2 * Fintype.card τ)) • (1 : Matrix τ τ ℝ) := by
  obtain ⟨w, E, hw, hEu, _, hn, hcov⟩ := exists_scaling_weights Y hρ hh ht hY
  let e := Matrix.toLinearEquiv' E hEu.invertible
  let C := ρ * Fintype.card V / (2 * Fintype.card τ)
  let c := fun v => Real.sqrt (C * w v)
  let z := fun v => c v • (E *ᵥ Y v)
  have hh' : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hh
  refine ⟨e, c, z, fun v => ?_, fun _ => rfl, fun v => ?_, ?_⟩
  · have hC : 0 < C := div_pos (mul_pos hρ.1 hh') (mul_pos two_pos (Nat.cast_pos.mpr ht))
    exact Real.sqrt_pos.mpr (mul_pos hC (hw v))
  · have hsq : ‖(WithLp.toLp 2 (z v) : EuclideanSpace ℝ τ)‖ ^ 2 ≤ 1 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact hn v
    nlinarith
  · change (∑ v, vecMulVec (z v) (z v)) = C • (1 : Matrix τ τ ℝ) at hcov
    rw [hcov, smul_smul]
    congr 1
    unfold C
    field_simp

#print axioms exists_scaling_weights
#print axioms exists_positive_scaling

end ThresholdCounting.Recover
