module
public import WeightedWindow
public import Mathlib.Data.Nat.Dist

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Window
open Finset

private theorem restrict_row {N L a : ℕ} (ha : a ≤ N) (f : ℕ → ℝ)
    (hf : ∀ j, left L a j = 0 → ramp L a j = 0 → f j = 0) :
    ∑ j ∈ range (N+L), f j = ∑ j ∈ Ico a (a+L), f j := by
  symm
  refine sum_subset (fun j hj => mem_range.mpr ((mem_Ico.mp hj).2.trans_le
    (Nat.add_le_add_right ha L))) ?_
  intro j _ hj
  have h : left L a j = 0 := ite_eq_right (mt mem_Ico.mpr hj)
  exact hf j h (by simp [ramp, h])

theorem row_bound {N L a : ℕ} (hl : 0 < L) (ha : a ≤ N) :
    ∑ j ∈ range (N+L), (left L a j ^ 2 + ramp L a j ^ 2) ≤ 2/(L:ℝ) := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hl
  rw [restrict_row ha _ (by intro j h k; simp [h, k])]
  calc
    _ ≤ ∑ _j ∈ Ico a (a+L), ((1/(L:ℝ))^2 + (1/(L:ℝ))^2) := by
      refine sum_le_sum fun j hj => ?_
      have h := mem_Ico.mp hj
      have ht : ((a+L-1-j : ℕ) : ℝ) ≤ L := by exact_mod_cast (show a+L-1-j ≤ L by omega)
      rw [ramp, left, ite_eq_left h]
      exact add_le_add le_rfl (pow_le_pow_left₀ (by positivity)
        ((div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left ht (by positivity))) 2)
    _ = _ := by
      rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
      field_simp
      ring

private theorem gap {L a b j : ℕ} (sep : 2*L-1 ≤ Nat.dist a b)
    (hj : a ≤ j ∧ j < a+L) : (L : ℝ) ≤ |(b : ℝ) - j| := by
  unfold Nat.dist at sep
  rw [le_abs]
  rcases (show L+j ≤ b ∨ L+b ≤ j by omega) with h | h
  · exact Or.inl (le_sub_iff_add_le.mpr (by exact_mod_cast h))
  · rw [neg_sub]
    exact Or.inr (le_sub_iff_add_le.mpr (by exact_mod_cast h))

theorem window_inner {N L a b : ℕ} (hl : 0 < L) (ha : a ≤ N)
    (sep : 2*L-1 ≤ Nat.dist a b) :
    ∑ j ∈ range (N+L), (left L a j * right L b j + ramp L a j * slope L b j) =
      1 / ((b : ℝ) - a) := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hl
  have hr (j : ℕ) (hj : a ≤ j ∧ j < a+L) : right L b j = 1 / ((b : ℝ) - j) :=
    ite_eq_left (gap sep hj)
  have hn (j : ℕ) (hj : a ≤ j ∧ j < a+L) : (b : ℝ) - j ≠ 0 :=
    abs_pos.mp (hp.trans_le (gap sep hj))
  let F (j : ℕ) := -((a+L-j : ℕ) : ℝ) * right L b j / L
  rw [restrict_row ha _ (by intro j h k; simp [h, k])]
  calc
    _ = ∑ j ∈ Ico a (a+L), (F (j+1) - F j) := by
      refine sum_congr rfl fun j hj => ?_
      have h := mem_Ico.mp hj
      have ht : ((a+L-j : ℕ) : ℝ) = ((a+L-1-j : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show a+L-j = a+L-1-j+1 by omega)
      dsimp only [F]
      rw [ramp, left, ite_eq_left h, slope, ht, show a+L-(j+1) = a+L-1-j by omega]
      by_cases he : j+1 = a+L
      · rw [show a+L-1-j = 0 by omega, Nat.cast_zero]
        ring
      have h' : a ≤ j+1 ∧ j+1 < a+L := by omega
      have hd : -right L b j * right L b (j+1) = right L b j - right L b (j+1) := by
        rw [hr j h, hr (j+1) h']
        have hnext := hn (j+1) h'
        push_cast at hnext ⊢
        field_simp [hn j h, hnext]
        ring
      rw [show -(L:ℝ) * right L b j * right L b (j+1) =
          (L:ℝ) * (right L b j - right L b (j+1)) by rw [← hd]; ring]
      field_simp
      ring
    _ = _ := by
      rw [sum_Ico_sub F (by omega)]
      dsimp only [F]
      rw [Nat.sub_self, Nat.cast_zero, Nat.add_sub_cancel_left, hr a (by omega)]
      field_simp
      ring

end PartialComposition.Weighted.Window
