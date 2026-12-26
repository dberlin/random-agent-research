module

public import Mathlib

@[expose] public section
namespace Illumination
open Matrix

variable {d : ℕ} {ι : Type*}

/-- Replace the identity rows indexed by `e` with the rows indexed by `t`.
The determinant of the resulting matrix is the corresponding minor. -/
private theorem row_exchange_det (b : ι → Fin d → ℝ) (f : Fin d → ι)
    (hf : ∀ i j, b (f i) j = (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    {k : ℕ} (t : Fin k → ι) (e : Fin k → Fin d) (he : Function.Injective e) :
    (Matrix.of (fun i => b (Function.extend e t f i))).det =
      (Matrix.of (fun i j => b (t i) (e j))).det := by
  let X := (1 : Matrix (Fin d) (Fin d) ℝ).submatrix (Equiv.refl _) e
  let Y := Matrix.of (fun i j => b (t i) j - (1 : Matrix (Fin d) (Fin d) ℝ) (e i) j)
  have hX : Matrix.of (fun i => b (Function.extend e t f i)) = 1 + X * Y := by
    ext i j
    by_cases hi : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := hi
      simp [he.extend_apply, X, Matrix.mul_apply, Matrix.one_apply, he.eq_iff, ite_mul, Y]
    · have h : ∀ l, i ≠ e l := fun l hl => hi ⟨l, hl.symm⟩
      simp [Function.extend_apply' t f i hi, hf, X, Matrix.mul_apply, Matrix.one_apply, h]
  rw [hX, Matrix.det_one_add_mul_comm, show Y * X = Y.submatrix id e from
    Matrix.mul_submatrix_one (Equiv.refl _) e Y]
  congr 1
  ext i j
  simp [Y, Matrix.one_apply, he.eq_iff]

/-- In the coordinates of a nonsingular selection of maximum absolute determinant,
each coefficient and each two-row minor has absolute value at most one. -/
theorem max_det_exchange (a : ι → Fin d → ℝ) (f : Fin d → ι)
    (hne : (Matrix.of (fun i => a (f i))).det ≠ 0)
    (hmax : ∀ g : Fin d → ι, |(Matrix.of (fun i => a (g i))).det| ≤
      |(Matrix.of (fun i => a (f i))).det|) :
    let b := fun r => a r ᵥ* (Matrix.of (fun i => a (f i)))⁻¹
    (∀ r i, |b r i| ≤ 1) ∧ (∀ r s i j, i ≠ j → |b r i * b s j - b r j * b s i| ≤ 1) := by
  let M := Matrix.of (fun i => a (f i))
  intro b
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hne
  have hf : ∀ i j, b (f i) j = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    intro i j
    change (M * M⁻¹) i j = _
    rw [M.mul_nonsing_inv hu]
  have bound (g : Fin d → ι) : |(Matrix.of (fun i => b (g i))).det| ≤ 1 := by
    let N := Matrix.of (fun i => a (g i))
    change |(N * M⁻¹).det| ≤ 1
    rw [Matrix.det_mul, abs_mul]
    calc
      _ ≤ |M.det| * |M⁻¹.det| := mul_le_mul_of_nonneg_right (hmax g) (abs_nonneg _)
      _ = 1 := by rw [← abs_mul, ← Matrix.det_mul, M.mul_nonsing_inv hu, det_one, abs_one]
  have minor {k : ℕ} (t : Fin k → ι) (e : Fin k → Fin d) (he : Function.Injective e) :
      |(Matrix.of (fun i j => b (t i) (e j))).det| ≤ 1 := by
    rw [← row_exchange_det b f hf t e he]
    exact bound _
  constructor
  · intro r i
    have h := minor (fun _ : Fin 1 => r) (fun _ => i) (Function.injective_of_subsingleton _)
    rw [det_fin_one] at h
    exact h
  · intro r s i j hij
    have h := minor ![r, s] ![i, j] (Matrix.injective_pair_iff_ne.mpr hij)
    rw [det_fin_two] at h
    exact h

end Illumination
