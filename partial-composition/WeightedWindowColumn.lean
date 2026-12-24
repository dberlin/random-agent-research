module
public import WeightedWindow

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Window
open Finset

private def tail (L : ℕ) (x : ℝ) := 1 / max (L : ℝ) x

private def potential (L : ℕ) (d : ℝ) := tail L (-d) - tail L (d + 1)

variable {L : ℕ}

private lemma tail_step (hl : 0 < L) (x : ℝ) : tail L (x + 1) ≤ tail L x := by
  have h : (0 : ℝ) < L := by exact_mod_cast hl
  exact one_div_le_one_div_of_le (lt_max_of_lt_left h) (max_le_max le_rfl (by linarith))

private lemma tail_drop (hl : 0 < L) {x : ℝ} (hx : (L : ℝ) ≤ x) :
    (1 / x) ^ 2 ≤ 2 * (tail L x - tail L (x + 1)) := by
  have h : (1 : ℝ) ≤ L := by exact_mod_cast hl
  have hp : 0 < x := by linarith
  unfold tail
  rw [max_eq_right hx, max_eq_right (show (L : ℝ) ≤ x + 1 by linarith)]
  field_simp
  linarith

private lemma recip_drop (hl : 0 < L) (d : ℝ) :
    recip L d ^ 2 ≤ 2 * (potential L d - potential L (d - 1)) := by
  unfold potential recip
  rw [show -(d - 1) = -d + 1 by ring, sub_add_cancel]
  have hp := tail_step hl d
  have hn := tail_step hl (-d)
  split_ifs with hd
  · rcases le_abs.mp hd with h | h
    · linarith [tail_drop hl h]
    · have ht := tail_drop hl (x := -d) (by linarith)
      rw [div_neg, neg_sq] at ht
      linarith
  · linarith

private lemma slope_sq (hl : 0 < L) (b j : ℕ) :
    slope L b j ^ 2 ≤ right L b j ^ 2 := by
  have h : (0 : ℝ) < L := by exact_mod_cast hl
  have hb (d : ℝ) : (L : ℝ) * |recip L d| ≤ 1 := by
    unfold recip
    split_ifs with hd
    · rw [abs_div, abs_one, ← mul_div_assoc, mul_one]
      exact (div_le_one (h.trans_le hd)).mpr hd
    · simp
  apply sq_le_sq.mpr
  rw [slope, abs_mul, abs_mul, abs_neg, abs_of_pos h, mul_right_comm]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb _)

theorem column_bound (M b : ℕ) {L : ℕ} (hl : 0 < L) :
    ∑ j ∈ range M, (right L b j ^ 2 + slope L b j ^ 2) ≤ 8 / (L : ℝ) := by
  let f (j : ℕ) := 4 * potential L ((b : ℝ) - j)
  calc
    _ ≤ ∑ j ∈ range M, (f j - f (j+1)) := by
      apply sum_le_sum
      intro j _
      dsimp [f]
      rw [Nat.cast_add, Nat.cast_one, ← sub_sub]
      have hd : right L b j ^ 2 ≤ _ := recip_drop hl ((b : ℝ) - j)
      linarith [slope_sq hl b j]
    _ = f 0 - f M := sum_range_sub' f M
    _ ≤ _ := by
      have h : (0 : ℝ) < L := by exact_mod_cast hl
      have lo (x : ℝ) : 0 ≤ tail L x := one_div_nonneg.mpr (h.le.trans (le_max_left _ _))
      have hi (x : ℝ) : tail L x ≤ 1 / (L : ℝ) := one_div_le_one_div_of_le h (le_max_left _ _)
      dsimp [f, potential]
      rw [Nat.cast_zero, sub_zero]
      rw [show 8 / (L : ℝ) = 8 * (1 / (L : ℝ)) by ring]
      linarith [hi (-(b : ℝ)), lo ((b : ℝ) + 1), lo (-((b : ℝ) - M)), hi ((b : ℝ) - M + 1)]

#check column_bound
#print axioms column_bound

end PartialComposition.Weighted.Window
