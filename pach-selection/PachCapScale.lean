module

public import PachCapBasic

/-! Rescaling the rows by a common factor in each color. -/

@[expose] public section
namespace PachSelection

open Finset WithLp Real

variable {d m : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
  {p : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ} {r : Fin d → ℝ}

omit [∀ i, Fintype (ι i)] in
theorem capWeight_rescale (hr : ∀ i, 0 < r i) (J : ∀ i, ι i) :
    capWeight p (capRescale v r) m J = capWeight p v m J / (∏ i, r i) ^ m := by
  have h : (Matrix.of fun i => capRescale v r i (J i)).det =
      (∏ i, (r i)⁻¹) * (Matrix.of fun i => v i (J i)).det := Matrix.det_mul_column _ _
  rw [capWeight, h, prod_inv_distrib, abs_mul, abs_inv, abs_of_pos (prod_pos fun i _ => hr i),
    mul_pow, inv_pow, capWeight, div_eq_mul_inv]
  ring

theorem capZ_rescale (hr : ∀ i, 0 < r i) :
    capZ p (capRescale v r) m = capZ p v m / (∏ i, r i) ^ m := by
  simp only [capZ, capWeight_rescale hr, sum_div]

theorem capMoment_rescale (hr : ∀ i, 0 < r i) (i : Fin d) (x : Fin d → ℝ) :
    capMoment p (capRescale v r) m i ((r i)⁻¹ • x) =
      capMoment p v m i x / (∏ k, r k) ^ m := by
  rw [capMoment, capMoment, sum_div]
  refine sum_congr rfl fun J _ => ?_
  let M := (Matrix.of fun k => v k (J k)).updateRow i x
  have h : (Matrix.of fun k => capRescale v r k (J k)).updateRow i ((r i)⁻¹ • x) =
      Matrix.of fun k l => (r k)⁻¹ * M k l := by
    ext k l
    by_cases hk : k = i
    · subst k; simp [M]
    · simp [M, capRescale, hk]
  rw [h, Matrix.det_mul_column, prod_inv_distrib, abs_mul, abs_inv,
    abs_of_pos (prod_pos fun k _ => hr k), mul_pow, inv_pow, div_eq_mul_inv]
  unfold M
  ring

theorem continuous_capMoment (p : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (m : ℕ) (i : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => capMoment p v m i x.ofLp) := by
  unfold capMoment
  refine continuous_finsetSum _ fun J _ => ?_
  apply Continuous.mul continuous_const
  apply Continuous.pow
  apply Continuous.abs
  apply Continuous.matrix_det
  refine continuous_matrix fun k l => ?_
  by_cases h : k = i
  · simp only [Matrix.updateRow_apply, ite_eq_left h]
    exact PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) l
  · simp only [Matrix.updateRow_apply, ite_eq_right h]
    exact continuous_const

/-- After taking the positive moment root, the loss is exactly `B^(d/m)`. -/
theorem cap_root_bound {B D R U : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hU : 0 < U)
    (hm : 0 < m) (h : |D| ^ m ≤ B ^ d * (U ^ m * R ^ m)) :
    |D| ≤ B ^ ((d : ℝ) / m) * R * U := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  apply le_of_pow_le_pow_left₀ hm.ne' (by positivity) (n := m)
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hB, div_mul_cancel₀ _ hm', Real.rpow_natCast]
  exact h.trans_eq (by ring)

end PachSelection
end
