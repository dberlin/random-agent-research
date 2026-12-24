module
public import WeightedPort

@[expose] public section
namespace PartialComposition.Weighted
noncomputable section
open Finset

def mean (T : ℕ) (s : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range T, (s j + s (j+1))/2) / T

variable {T : ℕ} {s b : ℕ → ℝ} {W : ℝ}

theorem mean_const (hT : 0 < T) (c : ℝ) : mean T (fun _ => c) = c := by
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  unfold mean
  rw [sum_const, card_range, nsmul_eq_mul, div_eq_iff ht.ne']
  ring

theorem mean_mono {u : ℕ → ℝ} (T : ℕ) (h : ∀ j, s j ≤ u j) : mean T s ≤ mean T u := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
  exact sum_le_sum fun j _ => div_le_div_of_nonneg_right (add_le_add (h j) (h (j+1))) (by norm_num)

theorem abs_mean_le_one (hT : 0 < T) (hs : ∀ j, |s j| ≤ 1) : |mean T s| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · exact (mean_const hT (-1)).symm.le.trans (mean_mono T fun j => (abs_le.mp (hs j)).1)
  · exact (mean_mono (u := fun _ => 1) T fun j => (abs_le.mp (hs j)).2).trans (mean_const hT 1).le

theorem mean_positive (hT : 0 < T) (hs : ∀ j, (1-s j)^2 ≤ (1-(s j)^2)/20) :
    9/10 ≤ mean T s := by
  refine (mean_const hT (9/10)).symm.le.trans (mean_mono T fun j => ?_)
  by_contra! h
  nlinarith [hs j, sq_nonneg (s j - 9/10)]

theorem abs_mean_negative (hW : 0 < W) (hWT : 25*W ≤ (T : ℝ)) (hb0 : b 0 = 0)
    (hb : ∀ j, (b j)^2 ≤ 400*W^2) (hstep : ∀ j, s j + s (j+1) = b j - b (j+1)) :
    |mean T s| ≤ 2/5 := by
  have ht : 0 < (T : ℝ) := by linarith
  have hbound : |b T| ≤ 20*W := by
    nlinarith [sq_abs (b T), hb T, sq_nonneg (|b T| - 20*W)]
  unfold mean
  simp_rw [hstep]
  rw [← sum_div, sum_range_sub', hb0, zero_sub, abs_div, abs_div, abs_neg,
      abs_of_pos ht, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ ht]
  linarith

theorem mean_positive_margin (hT : 0 < T) (hs : ∀ j, (1-s j)^2 ≤ (1-(s j)^2)/20) :
    3/5 ≤ 2*(mean T s)^2-1 := by
  nlinarith [mean_positive hT hs, sq_nonneg (mean T s - 9/10)]

theorem mean_negative_margin (hW : 0 < W) (hWT : 25*W ≤ (T : ℝ)) (hb0 : b 0 = 0)
    (hb : ∀ j, (b j)^2 ≤ 400*W^2) (hstep : ∀ j, s j + s (j+1) = b j - b (j+1)) :
    2*(mean T s)^2-1 ≤ -(3/5) := by
  obtain ⟨hl, hu⟩ := abs_le.mp (abs_mean_negative hW hWT hb0 hb hstep)
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem mean_variance (hT : 0 < T) :
    1 - (mean T s)^2 = mean T (fun j => (s j - mean T s)^2 + (1 - (s j)^2)) := by
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  set m := mean T s with hm
  have hsum : ∑ j ∈ range T, (s j + s (j+1))/2 = m * T :=
    (div_eq_iff ht.ne').mp hm.symm
  unfold mean
  rw [eq_div_iff ht.ne']
  calc
    _ = ∑ j ∈ range T, ((1 + m^2) - (2*m)*((s j + s (j+1))/2)) := by
      rw [sum_sub_distrib, ← mul_sum, hsum, sum_const, card_range, nsmul_eq_mul]
      ring
    _ = _ := by apply sum_congr rfl; intro j _; ring

#check mean
#check abs_mean_le_one
#check mean_positive
#check abs_mean_negative
#check mean_positive_margin
#check mean_negative_margin
#check mean_variance
#print axioms abs_mean_le_one
#print axioms mean_positive
#print axioms abs_mean_negative
#print axioms mean_positive_margin
#print axioms mean_negative_margin
#print axioms mean_variance

end
end PartialComposition.Weighted
