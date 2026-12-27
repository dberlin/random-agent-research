module

public import GaussianCells

@[expose] public section

namespace ThresholdCounting.Normal
noncomputable section
open MeasureTheory Finset
open scoped Classical

variable {A : ℕ}

lemma cells_disjoint (hA : 0 < A) {i j : Fin (cells A)} (hij : i ≠ j) :
    Disjoint (cell A i) (cell A j) := by
  have sep {a b : Fin (cells A)} (h : a < b) : left A a + stepSize A ≤ left A b := by
    have e : (a.val : ℝ)+1 ≤ (b.val : ℝ) := by exact_mod_cast (show a.val+1 ≤ b.val from h)
    unfold left; nlinarith [mul_le_mul_of_nonneg_right e (stepSize_pos hA).le]
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  rcases lt_or_gt_of_ne hij with h|h
  · exact hx.2.not_ge ((sep h).trans hy.1)
  · exact hy.2.not_ge ((sep h).trans hx.1)

lemma in_cell (hA : 0 < A) {x : ℝ} (hx : |x| < A) : ∃ j : Fin (cells A), x ∈ cell A j := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hx
  have hs := stepSize_pos hA
  let y := (x+A)/stepSize A
  have hy : 0 ≤ y := div_nonneg (by linarith) hs.le
  have hm : y < cells A := (div_lt_iff₀ hs).mpr (by rw [span hA]; linarith)
  refine ⟨⟨⌊y⌋₊, (Nat.floor_lt hy).mpr hm⟩, ?_⟩
  have l := (le_div_iff₀ hs).mp (show (⌊y⌋₊ : ℝ) ≤ (x+A)/stepSize A from Nat.floor_le hy)
  have u := (div_lt_iff₀ hs).mp (show (x+A)/stepSize A < (⌊y⌋₊ : ℝ)+1 from Nat.lt_floor_add_one y)
  change -(A : ℝ) + (⌊y⌋₊ : ℝ) * stepSize A ≤ x ∧ x < -(A : ℝ) +
    (⌊y⌋₊ : ℝ) * stepSize A + stepSize A
  constructor <;> linarith

def region (A : ℕ) (s : Set ℝ) :=
  ⋃ j : Fin (cells A), if (midpoint A j : ℝ) ∈ s then cell A j else ∅

def unscaled (A : ℕ) (s : Set ℝ) :=
  ∑ j : Fin (cells A), if (midpoint A j : ℝ) ∈ s then proxy A j else 0

lemma region_error (hA : 0 < A) (s : Set ℝ) :
    |standard.real (region A s) - unscaled A s| ≤ 1 / (2 * (A : ℝ)) := by
  let T := fun j : Fin (cells A) => if (midpoint A j : ℝ) ∈ s then cell A j else ∅
  have sub (j) : T j ⊆ cell A j := by unfold T; split <;> simp
  have h (j) : MeasurableSet (T j) := by unfold T cell; split <;> simp [measurableSet_Ico]
  have dis : Pairwise fun i j => Disjoint (T i) (T j) := fun i j hij =>
    (cells_disjoint hA hij).mono (sub i) (sub j)
  rw [region,measureReal_iUnion_fintype (f := T) dis h,unscaled,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _j : Fin (cells A), 2 * stepSize A * stepSize A := sum_le_sum fun j _ => by
      unfold T
      split
      · exact quadrature hA j
      · simp only [measureReal_empty,sub_zero,abs_zero]
        have := stepSize_pos hA
        positivity
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold cells stepSize; push_cast; field_simp; ring

lemma total_error (hA : 0 < A) :
    |unscaled A Set.univ - 1| ≤ 1 / (2*(A : ℝ)) + 1 / (A : ℝ)^2 := by
  have cover : (Set.univ : Set ℝ) ⊆ region A Set.univ ∪ {x | (A : ℝ) ≤ |x|} := by
    intro x _
    by_cases h : |x| < A
    · obtain ⟨j,hj⟩ := in_cell hA h
      exact .inl (Set.mem_iUnion.mpr ⟨j,by simpa using hj⟩)
    · exact .inr (le_of_not_gt h)
  have top : standard.real (region A Set.univ) ≤ 1 := by simp
  have low := (measureReal_mono (μ := standard) cover).trans (measureReal_union_le _ _)
  rw [probReal_univ] at low
  refine (abs_sub_le _ (standard.real (region A Set.univ)) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]; exact region_error hA _
  · rw [abs_of_nonpos (sub_nonpos.mpr top)]
    linarith [outside (show (0:ℝ) < A by positivity)]

lemma scaled_identity (hA : 0 < A) (s : Set ℝ) :
    unscaled A Set.univ * (grid hA).law.real s = unscaled A s := by
  have hp : 0 < ∑ j, rawWeight A j :=
    sum_pos (fun j _ => approx_pos _ _) ⟨⟨0,by unfold cells; positivity⟩,mem_univ _⟩
  have total : unscaled A Set.univ = stepSize A * (factor * ((∑ j, rawWeight A j : ℚ) : ℝ)) := by
    simp [unscaled,proxy,Rat.cast_sum,mul_sum]
  rw [total,measureReal_def,Grid.law_apply,ENNReal.toReal_sum (by intro i _; split <;> finiteness),mul_sum,unscaled]
  refine sum_congr rfl fun j _ => ?_
  change _ * (if (midpoint A j : ℝ) ∈ s then ENNReal.ofReal ((grid hA).weight j : ℝ) else 0).toReal = _
  split
  · rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr ((grid hA).nonneg j))]
    change _ * ((rawWeight A j / ∑ i, rawWeight A i : ℚ) : ℝ) = proxy A j
    rw [Rat.cast_div,proxy]; field_simp
  · simp

lemma normalized_error (hA : 0 < A) (s : Set ℝ) :
    |(grid hA).law.real s - standard.real (region A s)| ≤ 1 / (A : ℝ) + 1 / (A : ℝ)^2 := by
  have h : (grid hA).law.real s ≤ 1 := by simp
  have hm : |(grid hA).law.real s - unscaled A s| ≤ 1 / (2*(A : ℝ)) + 1 / (A : ℝ)^2 := by
    rw [← scaled_identity hA s,← one_sub_mul,abs_mul,abs_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (by rw [abs_sub_comm]; exact total_error hA)
  refine (abs_sub_le _ (unscaled A s) _).trans ?_
  rw [abs_sub_comm (unscaled A s)]
  exact (add_le_add hm (region_error hA s)).trans_eq (by ring)

end
end ThresholdCounting.Normal
