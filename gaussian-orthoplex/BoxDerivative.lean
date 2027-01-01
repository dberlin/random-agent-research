module

public import Mathlib

@[expose] public section
open Filter Topology

namespace GaussianOrthoplex

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem box_growth_derivative (l : Fin d → ℝ) (hl : ∀ i, 0 < l i) :
    HasDerivAt (fun s : ℝ => ∏ i, (l i + 2 * s))
      (2 * (∏ j, l j) * ∑ i, (l i)⁻¹) 0 := by
  have hd (i : Fin d) : HasDerivAt (fun s : ℝ => l i + 2 * s) 2 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (l i))
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i s => l i + 2 * s)
    (f' := fun _ => (2 : ℝ)) (fun i _ => hd i)
  simp only [mul_zero, add_zero, smul_eq_mul] at h
  refine h.congr_deriv ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.prod_erase_mul Finset.univ l hi]
  rw [mul_assoc (2 : ℝ), mul_assoc _ (l i), mul_inv_cancel₀ (hl i).ne', mul_one, mul_comm]

omit [NeZero d] in
private theorem equal_sides_log (q : Fin d → ℝ) (hq : ∀ i, 0 < q i)
    (hp : (∏ i, q i) = 1) (hs : (∑ i, q i) = d) : ∀ i, q i = 1 := by
  have hz : (∑ i, (q i - 1 - Real.log (q i))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Real.log_prod (fun i _ => (hq i).ne'),
      hp, Real.log_one, hs]
    simp
  intro i
  by_contra hi
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hq j)))).mp hz i (Finset.mem_univ i)
  exact (Real.log_lt_sub_one_of_pos (hq i) hi).ne (sub_eq_zero.mp h).symm

theorem box_surface_equality {l : Fin d → ℝ} (hl : ∀ i, 0 < l i) {a : ℝ} (ha : 0 < a)
    (hp : (∏ i, l i) = a ^ d) :
    2 * (∏ i, l i) * (∑ i, (l i)⁻¹) = 2 * d * a ^ (d - 1) ↔ ∀ i, l i = a := by
  have hpow : a ^ d = a ^ (d - 1) * a := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d))]
  have he : 2 * (∏ i, l i) * (∑ i, (l i)⁻¹) =
      2 * a ^ (d - 1) * (∑ i, a / l i) := by
    rw [hp, hpow]
    simp only [div_eq_mul_inv, ← Finset.mul_sum]
    ring
  rw [he, show 2 * (d:ℝ) * a ^ (d - 1) = 2 * a ^ (d - 1) * d by ring,
    mul_right_inj' (mul_pos zero_lt_two (pow_pos ha (d - 1))).ne']
  constructor
  · intro hs i
    have hq : (∏ i, a / l i) = 1 := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hp,
        div_self (pow_pos ha d).ne']
    exact (div_eq_one_iff_eq (hl i).ne').mp (equal_sides_log (fun j => a / l j)
      (fun j => div_pos ha (hl j)) hq hs i) |>.symm
  · intro hs
    simp [hs, div_self ha.ne']

end GaussianOrthoplex
