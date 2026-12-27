module

public import FormulaComposition.Stencil
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth.Grid

open Finset

variable {r x : ℝ} {g : ℝ → ℝ}

private theorem slope_small (hr : 0 < r) (hg : ∀ y, |g y| ≤ 1) :
    |(g r - g (-1)) / (r + 1)| ≤ 2 / r := by
  rw [abs_div, abs_of_pos (by positivity : 0 < r + 1)]
  exact div_le_div₀ (by norm_num) ((abs_sub _ _).trans (by linarith [hg r, hg (-1)]))
    hr (by linarith)

private theorem diff_small (hr : 1 ≤ r) (hg : ∀ y, |g y| ≤ 1) (hx : 2 * r ≤ |x|) :
    |difference r g x + (g r - g (-1)) / (r + 1) / (x - r)| ≤ 8 / x ^ 2 := by
  have h0 : 0 < |x| := by linarith
  have h₁ : |x| / 2 ≤ |x + 1| := by
    have hh := abs_sub (x + 1) 1
    rw [add_sub_cancel_right, abs_one] at hh; linarith
  have h₂ : |x| / 2 ≤ |x - r| := by
    have hh := abs_add_le (x - r) r
    rw [sub_add_cancel, abs_of_pos (by linarith : 0 < r)] at hh; linarith
  rw [difference, ← add_div, sub_add_cancel, div_div, abs_div, abs_mul]
  have hs : 0 < |x + 1| * |x - r| := mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ hs (sq_pos_of_ne_zero (abs_pos.mp h0))]
  have h := mul_le_mul h₁ h₂ (by positivity) (abs_nonneg _)
  have hh : |g x - g (-1)| ≤ 2 := (abs_sub _ _).trans (by linarith [hg x, hg (-1)])
  nlinarith only [h, sq_abs x, mul_le_mul_of_nonneg_right hh (sq_nonneg x)]

private theorem paired_small (hr : 1 ≤ r) (hg : ∀ y, |g y| ≤ 1) (hx : 2 * r ≤ |x|) :
    |stencil r g x| ≤ 12 * r / x ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hp : 0 < x ^ 2 := sq_pos_of_ne_zero (abs_pos.mp (by linarith))
  let a := (g r - g (-1)) / (r + 1)
  have hh := pow_le_pow_left₀ (by positivity) hx 2
  rw [sq_abs] at hh
  have hq : 0 < x ^ 2 - r ^ 2 := by nlinarith
  have he : a / (x - r) + a / (-x - r) = 2 * r * a / (x ^ 2 - r ^ 2) := by
    have h₁ : x - r ≠ 0 := by intro h; nlinarith
    have h₂ : -x - r ≠ 0 := by intro h; nlinarith
    field_simp; ring
  have hc : |a / (x - r) + a / (-x - r)| ≤ 8 / x ^ 2 := by
    rw [he, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * r), abs_of_pos hq,
      div_le_div_iff₀ hq hp]
    have h : |a| * r ≤ 2 := (le_div_iff₀ hr0).mp (slope_small hr0 hg)
    nlinarith only [hh, hp, mul_le_mul_of_nonneg_right h hp.le]
  have h₁ := diff_small hr hg hx
  have h₂ := diff_small hr hg (x := -x) (by rwa [abs_neg])
  rw [neg_sq] at h₂
  have h₃ : |difference r g x + difference r g (-x)| ≤ 8 / x ^ 2 + 8 / x ^ 2 + 8 / x ^ 2 := by
    rw [show difference r g x + difference r g (-x) =
      (difference r g x + a / (x - r)) + (difference r g (-x) + a / (-x - r)) -
        (a / (x - r) + a / (-x - r)) by ring]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) hc)
  rw [stencil, abs_mul, abs_div, abs_neg, abs_of_pos hr0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq (by ring)

private theorem inv_squares (m : ℕ) :
    ∑ i ∈ range (2 * m + 1), (((i : ℝ) - m) ^ 2)⁻¹ ≤ 4 := by
  let f (i : ℕ) := (((i : ℝ) - m) ^ 2)⁻¹
  let S := Ioo 0 (m + 1)
  have hs : ∑ i ∈ S, ((i : ℝ) ^ 2)⁻¹ ≤ 2 := by simpa [S] using sum_Ioo_inv_sq_le (α := ℝ) 0 (m + 1)
  have hl : ∑ i ∈ range m, f i ≤ 2 := by
    refine le_trans (le_of_eq ?_) hs
    apply sum_bij (fun i _ => m - i)
    · intro i hi; simp [S]; simp at hi; omega
    · intro i hi j hj; simp at hi hj; omega
    · intro i hi; simp [S] at hi; exact ⟨m - i, mem_range.mpr (by omega), by omega⟩
    · intro i hi; unfold f; rw [Nat.cast_sub (mem_range.mp hi).le]; ring
  have hr : ∑ i ∈ range (m + 1), f (m + i) ≤ 2 := by
    rw [sum_range_succ']
    have hz : f (m + 0) = 0 := by simp [f]
    rw [hz, add_zero]
    refine le_trans (le_of_eq ?_) hs
    apply sum_bij (fun i _ => i + 1)
    · intro i hi; simp [S]; simp at hi; omega
    · intro i _ j _; omega
    · intro i hi; simp [S] at hi; exact ⟨i - 1, mem_range.mpr (by omega), by omega⟩
    · intro i _; simp [f]
  change ∑ i ∈ range (2 * m + 1), f i ≤ 4
  rw [show 2 * m + 1 = m + (m + 1) by omega, sum_range_add]
  linarith

theorem weight_abs (m i : ℕ) : |weight m i| ≤ 1 := by
  have hp : 0 < (Nat.centralBinom m : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos _)
  rw [weight, abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow,
    one_mul, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hp, div_le_iff₀ hp, one_mul]
  exact_mod_cast Nat.choose_le_centralBinom i m

theorem weight_center (m : ℕ) : weight m m = 1 := by
  rw [weight, show 2 * m - m = m by omega, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
    ← Nat.centralBinom_eq_two_mul_choose, div_self (Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero _))]

/-- On bounded data the functional approximates the signed jump at the
two adjacent levels, uniformly in the grid width. -/
theorem jump_approximation (m r : ℕ) (hr : 1 ≤ r) (hg : ∀ y, |g y| ≤ 1) :
    |functional m r g - (g 0 - g (-1))| ≤ 14 / r := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0 : ℝ) < r := by linarith
  have he : stencil r g 0 = g 0 - g (-1) - (g r - g (-1)) / (r + 1) := by
    simp only [stencil, difference, neg_zero, zero_add, zero_sub, div_one]
    field_simp; ring
  have h (i : ℕ) : |weight m i * stencil r g (node m r i) -
      (if i = m then stencil r g 0 else 0)| ≤ 3 / r * (((i : ℝ) - m) ^ 2)⁻¹ := by
    by_cases hi : i = m
    · simp [hi, weight_center, node]
    rw [ite_eq_right hi, sub_zero, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (weight_abs m i)).trans
      ((paired_small hr1 hg (node_large hi)).trans_eq ?_)
    have hn : (i : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
    unfold node; field_simp; ring
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := range (2 * m + 1)) (fun i _ => h i))
  rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr (by omega)), ← mul_sum] at hh
  have ht : |functional m r g - stencil r g 0| ≤ 3 / r * 4 :=
    hh.trans (mul_le_mul_of_nonneg_left (inv_squares _) (by positivity))
  have hs : |stencil r g 0 - (g 0 - g (-1))| ≤ 2 / r := by
    rw [he, sub_right_comm, sub_self, zero_sub, abs_neg]
    exact slope_small hp hg
  exact (abs_sub_le _ _ _).trans ((add_le_add ht hs).trans_eq (by ring))

end FormulaComposition.Smooth.Grid
