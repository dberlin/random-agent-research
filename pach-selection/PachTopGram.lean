module

public import Mathlib

@[expose] public section

namespace PachSelection

open Matrix Finset Polynomial

variable {d : ℕ}

/-- The first d-r eigenvalues vanish. This uses the rank bound rather than
independence of the rows, so the last r eigenvalues may also contain zeros. -/
private theorem low_sorted_zero {A : Matrix (Fin d) (Fin d) ℝ} (h : A.PosSemidef)
    {r : ℕ} (hr : A.rank ≤ r) (j : Fin d) (hj : j.val < d-r) :
    h.isHermitian.eigenvalues (Tuple.sort h.isHermitian.eigenvalues j) = 0 := by
  let a := h.isHermitian.eigenvalues
  let p := Tuple.sort a
  by_contra hn
  have hjp : 0 < a (p j) := lt_of_le_of_ne (h.eigenvalues_nonneg _) (Ne.symm hn)
  rw [h.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hr
  have ht : (Ici j).card ≤ (univ.filter (fun i => a i ≠ 0)).card := by
    refine card_le_card_of_injOn p ?_ p.injective.injOn
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (hjp.trans_le (Tuple.monotone_sort a (mem_Ici.mp hi))).ne'⟩
  rw [Fin.card_Ici] at ht
  have := ht.trans hr
  omega

theorem gram_psd {ι : Type*} [Fintype ι] (V : Matrix ι (Fin d) ℝ) :
    (Vᵀ * V).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self V

/-- A rectangular change of side in the characteristic polynomial removes
exactly the padding zeros. No division by a singular Gram determinant. -/
theorem det_gram_eq_top_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι (Fin d) ℝ) (hr : Fintype.card ι ≤ d) :
    let a := (gram_psd V).isHermitian.eigenvalues
    (V * Vᵀ).det = ∏ i : Fin d with d - Fintype.card ι ≤ i.val, a (Tuple.sort a i) := by
  let a := (gram_psd V).isHermitian.eigenvalues
  let p := Tuple.sort a
  let r := Fintype.card ι
  let f := fun j : Fin d => X - C (a (p j))
  have hlow : (∏ j : Fin d with j.val < d-r, f j) = X ^ (d-r) := by
    have hR : (Vᵀ * V).rank ≤ r := (rank_mul_le_left _ _).trans (rank_le_card_width _)
    trans ∏ _j ∈ univ.filter (fun j : Fin d => j.val < d-r), (X : Polynomial ℝ)
    · refine prod_congr rfl fun j hj => ?_
      have hz : a (p j) = 0 := low_sorted_zero (gram_psd V) hR j (mem_filter.mp hj).2
      simp [f, hz]
    · rw [prod_const, Fin.card_filter_val_lt, min_eq_right (Nat.sub_le _ _)]
  have hfact : (Vᵀ * V).charpoly = X ^ (d-r) * ∏ j : Fin d with d-r ≤ j.val, f j := by
    trans ∏ j : Fin d, f j
    · rw [(gram_psd V).isHermitian.charpoly_eq]
      exact (Equiv.prod_comp p (fun j => X - C (a j))).symm
    · rw [← prod_filter_mul_prod_filter_not univ (fun j : Fin d => j.val < d-r) f, hlow]
      simp only [not_lt]
  have hchar : (V * Vᵀ).charpoly = ∏ j : Fin d with d-r ≤ j.val, f j := by
    have hh := charpoly_mul_comm_of_le Vᵀ V (by simpa using hr)
    rw [Fintype.card_fin] at hh
    exact mul_left_cancel₀ (pow_ne_zero (d-r) (X_ne_zero (R := ℝ))) (hh.symm.trans hfact)
  have hpos : 0 ≤ (V * Vᵀ).det := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_self_mul_conjTranspose V).det_nonneg
  change (V * Vᵀ).det = ∏ j : Fin d with d-r ≤ j.val, a (p j)
  rw [← abs_of_nonneg hpos, det_eq_sign_charpoly_coeff, hchar, coeff_zero_eq_eval_zero,
    eval_prod, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_prod]
  refine prod_congr rfl fun j _ => ?_
  simp only [f, eval_sub, eval_X, eval_C, zero_sub, abs_neg]
  exact abs_of_nonneg ((gram_psd V).eigenvalues_nonneg _)

end PachSelection
