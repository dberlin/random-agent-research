module

public import HardRate

@[expose] public section
noncomputable section
namespace Multi.Hard.LogRows
open Filter Multi.LadderRounding

/-- The polynomial list exponent is fixed by the logarithmic query and width
    constant C. It does not depend on which budget bits are set. -/
def reads (C j : ℕ) := 64 * (C*(j+3))

def order (C j : ℕ) := j+2 + (reads C j + 1) + 1

theorem field_room (C j : ℕ) : 0 < order C j ∧
    (dyadic j).b * 2^(reads C j + 1) < 2^(order C j) := by
  rw [dyadic_bits,← pow_add,order]
  exact ⟨by omega,pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)⟩

theorem eventually_free (C : ℕ) (hc : 2 ≤ C) : ∀ᶠ j in atTop, reads C j < (dyadic j).b := by
  have pos : 0 < (C:ℝ) := Nat.cast_pos.mpr (by omega)
  filter_upwards [pay_log_pow unbounded (by norm_num : (0:ℝ) < 1)
    (by positivity : (0:ℝ) < 1/(256*C)) 1] with j h
  rw [pow_one,log_size,Real.rpow_one,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at h
  have b := half_size j
  have bp : 0 < ((dyadic j).b:ℝ) := Nat.cast_pos.mpr (dyadic j).b_pos
  unfold reads
  have eq : (64:ℝ)*((C:ℝ)*((j:ℝ)+3)) < (dyadic j).b := by linarith
  exact_mod_cast eq

def rate (ε : ℝ) := min ε (1/2)

theorem rate_positive {ε : ℝ} (he : 0 < ε) : 0 < rate ε := lt_min he (by norm_num)

theorem combine_depths {C : ℕ} {ε : ℝ} {p q : ℕ → ℕ} (hc : 2 ≤ C)
    (table : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (budget : ∀ᶠ j in atTop, q j ≤ C*(j+3)) :
    ∀ᶠ j in atTop, 1 ≤ max (p j) (q j) ∧
      ((max (p j) (q j):ℕ):ℝ) ≤ ((dyadic j).n:ℝ)^(1-rate ε) := by
  have pos : 0 < (C:ℝ) := Nat.cast_pos.mpr (by omega)
  have half : rate ε ≤ 1/2 := min_le_right _ _
  filter_upwards [table,budget,pay_log_pow unbounded (by linarith : 0 < 1-rate ε)
    (by positivity : (0:ℝ) < 1/C) 1] with j hp hq h
  rw [pow_one,log_size,one_div,inv_mul_eq_div,le_div_iff₀ pos] at h
  refine ⟨hp.1.trans (le_max_left ..),?_⟩
  rw [Nat.cast_max]
  apply max_le
  · have n : (1:ℝ) ≤ (dyadic j).n := by rw [dyadic_size]; exact_mod_cast Nat.one_le_pow _ 2 (by decide)
    exact hp.2.trans (Real.rpow_le_rpow_of_exponent_le n (sub_le_sub_left (min_le_left _ _) _))
  · exact (show (q j:ℝ) ≤ C*((j:ℝ)+3) by exact_mod_cast hq).trans (by rwa [mul_comm])

/-- Losing a factor of two on the highest set bit still leaves an exponential
    lower bound at a smaller fixed exponent. -/
theorem halve {a : ℝ} (ha : 0 < a) : ∀ᶠ j in atTop,
    2*⌊((dyadic j).n:ℝ)^(a/2)⌋₊ ≤ ⌊((dyadic j).n:ℝ)^a⌋₊ := by
  filter_upwards [pay_log_pow unbounded (half_pos ha) (by norm_num : (0:ℝ) < 1/2) 0] with j high
  rw [pow_zero] at high
  have npos : 0 < ((dyadic j).n:ℝ) := by rw [dyadic_size]; positivity
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have pos : 0 ≤ ((dyadic j).n:ℝ)^(a/2) := by positivity
  refine (mul_le_mul (by linarith : (2:ℝ) ≤ ((dyadic j).n:ℝ)^(a/2))
    (Nat.floor_le pos) (Nat.cast_nonneg _) pos).trans_eq ?_
  rw [← Real.rpow_add npos,add_halves]

end Multi.Hard.LogRows
