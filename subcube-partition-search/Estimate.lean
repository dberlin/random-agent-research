import Mathlib
import Basic
import Numeric

/-!
# Proposition 2: the lower bound and the constant `1.803`

* `exp_le_F`: `exp ((ln m)² / 2) ≤ F m` for every `m ≥ 1`.
* `F_le_exp_1803`: `F m ≤ exp ((ln m)² / 2 + 1.803)` for every `m ≥ 3`.
* `F_bounds`: both bounds of Proposition 2 together.
-/

namespace SubcubeSearch

/-- The sharper exponent bound `log F m ≤ (log m)²/2 + 1.803` for `m ≥ 3`. -/
theorem sum_log_le_1803 (m : ℕ) (hm : 3 ≤ m) :
    ∑ j ∈ Finset.Icc 2 m, Real.log j / ((j : ℝ) - 1) ≤ (Real.log m) ^ 2 / 2 + 1.803 := by
  have hsplit : ∑ j ∈ Finset.Icc 2 m, Real.log j / ((j : ℝ) - 1) =
      ∑ j ∈ Finset.Icc 2 m, Real.log j / (j : ℝ) +
      ∑ j ∈ Finset.Icc 2 m, Real.log j / ((j : ℝ) * ((j : ℝ) - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have h2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hj0 : (j : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hj1 : (j : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
    field_simp
    ring
  have hpeel : ∑ j ∈ Finset.Icc 2 m, Real.log j / (j : ℝ) =
      Real.log 2 / 2 + Real.log 3 / 3 + ∑ j ∈ Finset.Icc 4 m, Real.log j / (j : ℝ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.sum_Ico_consecutive _ (by norm_num : 2 ≤ 4) (by omega : 4 ≤ m + 1)]
    congr 1
    simp [Finset.sum_Ico_succ_top]
  have hA := sumA_le m hm
  have hB := sumB_le m (by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hT : 0 ≤ (Real.log ((m : ℝ) + 1) + 1) / m := by
    apply div_nonneg _ hm0.le
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)
    linarith
  have hl2 := Real.log_two_lt_d9
  have hl3 := Real.log_three_gt_d9
  -- `y / 3 - y² / 2` is decreasing for `y ≥ 1/3`
  have hq : Real.log 3 / 3 - (Real.log 3) ^ 2 / 2 ≤
      1.0986122885 / 3 - (1.0986122885 : ℝ) ^ 2 / 2 := by
    nlinarith
  rw [hsplit, hpeel]
  norm_num at hq hl2 ⊢
  linarith

/-- **Proposition 2, the constant `1.803`.**  For `m ≥ 3`, `F m ≤ exp ((ln m)² / 2 + 1.803)`. -/
theorem F_le_exp_1803 (m : ℕ) (hm : 3 ≤ m) :
    F m ≤ Real.exp ((Real.log m) ^ 2 / 2 + 1.803) := by
  rw [F_eq_exp]
  exact Real.exp_le_exp.mpr (sum_log_le_1803 m hm)

/-- Integral comparison: `(log m)²/2 - (log 3)²/2 ≤ ∑_{j=3}^{m} log j / j`. -/
theorem sum_ge_integral (m : ℕ) (hm : 3 ≤ m) :
    (Real.log m) ^ 2 / 2 - (Real.log 3) ^ 2 / 2 ≤ ∑ j ∈ Finset.Icc 3 m, Real.log j / (j : ℝ) := by
  have hanti : AntitoneOn (fun x : ℝ => Real.log x / x) (Set.Icc ((3 : ℕ) : ℝ) ((m : ℕ) : ℝ)) := by
    apply Real.log_div_self_antitoneOn.mono
    intro x hx
    simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢
    have h3 := Real.exp_one_lt_d9
    have := hx.1
    push_cast at this
    linarith
  have h1 := AntitoneOn.integral_le_sum_Ico hm hanti
  have h2 : ∫ x in ((3 : ℕ) : ℝ)..(m : ℝ), Real.log x / x =
      (Real.log m) ^ 2 / 2 - (Real.log ((3 : ℕ) : ℝ)) ^ 2 / 2 := by
    have hm3 : ((3 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpos : ∀ x ∈ Set.uIcc ((3 : ℕ) : ℝ) (m : ℝ), 0 < x := by
      intro x hx
      rw [Set.uIcc_of_le hm3] at hx
      have := hx.1
      push_cast at this
      linarith
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (Real.log x) ^ 2 / 2)
    · intro x hx
      have hx0 : 0 < x := hpos x hx
      have := ((Real.hasDerivAt_log hx0.ne').pow 2).div_const 2
      convert this using 1
      field_simp
      norm_num
      ring
    · apply ContinuousOn.intervalIntegrable
      intro x hx
      have hx0 : 0 < x := hpos x hx
      exact ((Real.continuousAt_log hx0.ne').div continuousAt_id hx0.ne').continuousWithinAt
  have e3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h2, e3] at h1
  refine h1.trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢
    omega
  · intro j hj _
    simp only [Finset.mem_Icc] at hj
    have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    exact div_nonneg (Real.log_nonneg this) (by linarith)

/-- The exponent bound `(log m)²/2 ≤ log F m` for `m ≥ 3`. -/
theorem sum_log_ge (m : ℕ) (hm : 3 ≤ m) :
    (Real.log m) ^ 2 / 2 ≤ ∑ j ∈ Finset.Icc 2 m, Real.log j / ((j : ℝ) - 1) := by
  have hpeel : ∑ j ∈ Finset.Icc 2 m, Real.log j / ((j : ℝ) - 1) =
      Real.log 2 + ∑ j ∈ Finset.Icc 3 m, Real.log j / ((j : ℝ) - 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.sum_Ico_consecutive _ (by norm_num : 2 ≤ 3) (by omega : 3 ≤ m + 1)]
    congr 1
    norm_num
  have hcmp : ∑ j ∈ Finset.Icc 3 m, Real.log j / (j : ℝ) ≤
      ∑ j ∈ Finset.Icc 3 m, Real.log j / ((j : ℝ) - 1) := by
    apply Finset.sum_le_sum
    intro j hj
    have h3 : (3 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hl : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
    exact div_le_div_of_nonneg_left hl (by linarith) (by linarith)
  have hI := sum_ge_integral m hm
  have hl2 := Real.log_two_gt_d9
  have hl3 := Real.log_three_lt_d9
  have hl3' : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hsq : (Real.log 3) ^ 2 < (1.0986122888 : ℝ) ^ 2 := by nlinarith
  rw [hpeel]
  norm_num at hsq hl2
  linarith

/-- **Proposition 2, lower bound.**  For every `m ≥ 1`, `exp ((ln m)² / 2) ≤ F m`. -/
theorem exp_le_F (m : ℕ) (hm : 1 ≤ m) : Real.exp ((Real.log m) ^ 2 / 2) ≤ F m := by
  rcases Nat.lt_or_ge m 3 with h | h
  · have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · rw [F_one]
      simp
    · have hF2 : F 2 = 2 := by
        unfold F
        rw [Finset.Icc_self, Finset.prod_singleton]
        norm_num
      rw [hF2]
      -- `(log 2)² / 2 ≤ log 2`
      have hl := Real.log_two_lt_d9
      have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hle : (Real.log ((2 : ℕ) : ℝ)) ^ 2 / 2 ≤ Real.log 2 := by
        push_cast
        nlinarith
      calc Real.exp ((Real.log ((2 : ℕ) : ℝ)) ^ 2 / 2) ≤ Real.exp (Real.log 2) :=
            Real.exp_le_exp.mpr hle
        _ = 2 := Real.exp_log (by norm_num)
  · rw [F_eq_exp]
    exact Real.exp_le_exp.mpr (sum_log_ge m h)

/-- **Proposition 2.**  `exp ((ln m)²/2) ≤ F m ≤ exp ((ln m)²/2 + 2)` for `m ≥ 1`, and the upper
bound holds with `1.803` in place of `2` for `m ≥ 3`. -/
theorem F_bounds (m : ℕ) (hm : 1 ≤ m) :
    Real.exp ((Real.log m) ^ 2 / 2) ≤ F m ∧ F m ≤ Real.exp ((Real.log m) ^ 2 / 2 + 2) ∧
      (3 ≤ m → F m ≤ Real.exp ((Real.log m) ^ 2 / 2 + 1.803)) :=
  ⟨exp_le_F m hm, F_le_exp' m hm, F_le_exp_1803 m⟩

end SubcubeSearch

#print axioms SubcubeSearch.exp_le_F
#print axioms SubcubeSearch.F_le_exp_1803
#print axioms SubcubeSearch.F_bounds
