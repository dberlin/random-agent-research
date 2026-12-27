module

public import Mathlib

@[expose] public section

namespace VectorScores

open Finset

theorem union_bound_of_cost {b s S d k I : ℕ} (hb : 1 ≤ b) (hbd : 64 * b ≤ d * k)
    (hsd : 64 * s ≤ d * k)
    (hI : I ≤ ∑ j ∈ range (b + 1), 2 ^ j * S.choose j)
    (h : (32 / 17 : ℝ) ^ (d * k) ≤ (2 : ℝ) ^ b * 3 ^ (2 * s) * I) :
    (b : ℝ) * ((4 : ℝ) ^ k) ^ ((2 * d : ℝ) / (5 * b)) < S := by
  by_contra hcon
  rw [not_lt] at hcon
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have h4k : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((4 : ℝ) ^ k) ^ ((2 * d : ℝ) / (5 * b)) := ⟨_, rfl⟩
  rw [← hT] at hcon
  have hT1 : 1 ≤ T := by
    rw [hT]
    exact Real.one_le_rpow h4k (by positivity)
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT1
  have hT5 : T ^ (5 * b) = (16 : ℝ) ^ (d * k) := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (2 * d : ℝ) / (5 * b) * ((5 * b : ℕ) : ℝ) = ((2 * d : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_natCast, ← pow_mul]
    rw [show k * (2 * d) = 2 * (d * k) by ring, pow_mul]
    norm_num
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = T⁻¹ := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact inv_pos.mpr hT0
  have hy1 : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ hT1
  have hTy : T * y = 1 := by rw [hy]; exact mul_inv_cancel₀ hT0.ne'
  have hSy : (S : ℝ) * y ≤ b := by
    have := mul_le_mul_of_nonneg_right hcon hy0.le
    rwa [mul_assoc, hTy, mul_one] at this
  have hsumeq : ∀ M, S ≤ M →
      ∑ j ∈ range (M + 1), y ^ j * (S.choose j : ℝ) = (y + 1) ^ S := by
    intro M hM
    rw [add_pow]
    symm
    simp only [one_pow, mul_one]
    apply Finset.sum_subset
    · intro j hj
      simp only [mem_range] at *
      omega
    · intro j _ hj
      simp only [mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hsum : (∑ j ∈ range (b + 1), (2 : ℝ) ^ j * (S.choose j : ℝ))
      ≤ (2 * T) ^ b * Real.exp 1 ^ b := by
    calc (∑ j ∈ range (b + 1), (2 : ℝ) ^ j * (S.choose j : ℝ))
        ≤ ∑ j ∈ range (b + 1), (2 * T) ^ b * (y ^ j * (S.choose j : ℝ)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjb : j ≤ b := by
            simp only [mem_range] at hj
            omega
          have h1 : (2 : ℝ) ^ j ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hjb
          have h2 : y ^ b ≤ y ^ j := pow_le_pow_of_le_one hy0.le hy1 hjb
          have h3 : (2 : ℝ) ^ j ≤ (2 * T) ^ b * y ^ j := by
            calc (2 : ℝ) ^ j ≤ 2 ^ b * (T ^ b * y ^ b) := by
                  rw [← mul_pow, hTy, one_pow, mul_one]
                  exact h1
              _ ≤ 2 ^ b * (T ^ b * y ^ j) := by gcongr
              _ = (2 * T) ^ b * y ^ j := by ring
          calc (2 : ℝ) ^ j * (S.choose j : ℝ)
              ≤ ((2 * T) ^ b * y ^ j) * (S.choose j : ℝ) := by gcongr
            _ = (2 * T) ^ b * (y ^ j * (S.choose j : ℝ)) := by ring
      _ = (2 * T) ^ b * ∑ j ∈ range (b + 1), y ^ j * (S.choose j : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (2 * T) ^ b * ∑ j ∈ range (max b S + 1), y ^ j * (S.choose j : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            simp only [mem_range] at *
            omega
          · intro j _ _
            positivity
      _ = (2 * T) ^ b * (y + 1) ^ S := by rw [hsumeq _ (le_max_right _ _)]
      _ ≤ (2 * T) ^ b * Real.exp 1 ^ b := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (y + 1) ^ S ≤ (Real.exp y) ^ S :=
                pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp y) S
            _ = Real.exp (S * y) := (Real.exp_nat_mul y S).symm
            _ ≤ Real.exp b := Real.exp_le_exp.mpr hSy
            _ = Real.exp 1 ^ b := by rw [← Real.exp_nat_mul, mul_one]
  have hI' : (I : ℝ) ≤ (2 * T) ^ b * Real.exp 1 ^ b :=
    le_trans (by exact_mod_cast hI) hsum
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp 1 := ⟨_, rfl⟩
  rw [← hE] at hI'
  have hE1 : 1 ≤ E := by
    rw [hE]
    linarith [Real.add_one_le_exp 1]
  have hEu : E < 2.7182818286 := by
    rw [hE]
    exact Real.exp_one_lt_d9
  have h1 : (32 / 17 : ℝ) ^ (d * k) ≤ 2 ^ b * 9 ^ s * ((2 * T) ^ b * E ^ b) := by
    calc (32 / 17 : ℝ) ^ (d * k) ≤ (2 : ℝ) ^ b * 3 ^ (2 * s) * I := h
      _ = 2 ^ b * 9 ^ s * I := by
          rw [pow_mul]
          norm_num
      _ ≤ 2 ^ b * 9 ^ s * ((2 * T) ^ b * E ^ b) := by gcongr
  have h2 := pow_le_pow_left₀ (by positivity) h1 320
  have h3 : (2 ^ b * 9 ^ s * ((2 * T) ^ b * E ^ b)) ^ 320
      = (2 * E) ^ (320 * b) * 2 ^ (320 * b) * 9 ^ (320 * s) * (T ^ (5 * b)) ^ 64 := by
    ring
  have hP : 320 * b ≤ 5 * (d * k) := by omega
  have hR : 320 * s ≤ 5 * (d * k) := by omega
  have h2E : (1 : ℝ) ≤ 2 * E := by linarith
  have h4 : (2 * E) ^ (320 * b) * 2 ^ (320 * b) * 9 ^ (320 * s) * (T ^ (5 * b)) ^ 64
      ≤ (2 * E) ^ (5 * (d * k)) * 2 ^ (5 * (d * k)) * 9 ^ (5 * (d * k))
        * ((16 : ℝ) ^ (d * k)) ^ 64 := by
    rw [hT5]
    have a1 : (2 * E) ^ (320 * b) ≤ (2 * E) ^ (5 * (d * k)) := pow_le_pow_right₀ h2E hP
    have a2 : (2 : ℝ) ^ (320 * b) ≤ 2 ^ (5 * (d * k)) :=
      pow_le_pow_right₀ (by norm_num) hP
    have a3 : (9 : ℝ) ^ (320 * s) ≤ 9 ^ (5 * (d * k)) :=
      pow_le_pow_right₀ (by norm_num) hR
    gcongr
  have h5 : (2 * E) ^ (5 * (d * k)) * 2 ^ (5 * (d * k)) * 9 ^ (5 * (d * k))
        * ((16 : ℝ) ^ (d * k)) ^ 64
      = ((2 * E) ^ 5 * 2 ^ 5 * 9 ^ 5 * 16 ^ 64) ^ (d * k) := by
    rw [pow_mul (2 * E) 5, pow_mul (2 : ℝ) 5, pow_mul (9 : ℝ) 5, ← pow_mul (16 : ℝ),
      mul_comm (d * k) 64, pow_mul (16 : ℝ) 64, ← mul_pow, ← mul_pow, ← mul_pow]
  have hbase : (2 * E) ^ 5 * 2 ^ 5 * 9 ^ 5 * 16 ^ 64 < (32 / 17 : ℝ) ^ 320 := by
    calc (2 * E) ^ 5 * 2 ^ 5 * 9 ^ 5 * 16 ^ 64
        ≤ (2 * 2.7182818286) ^ 5 * 2 ^ 5 * 9 ^ 5 * 16 ^ 64 := by gcongr
      _ < (32 / 17 : ℝ) ^ 320 := by
          set_option exponentiation.threshold 400 in norm_num
  have hN : d * k ≠ 0 := by omega
  have h6 : ((2 * E) ^ 5 * 2 ^ 5 * 9 ^ 5 * 16 ^ 64) ^ (d * k)
      < ((32 / 17 : ℝ) ^ 320) ^ (d * k) :=
    pow_lt_pow_left₀ hbase (by positivity) hN
  have h7 : ((32 / 17 : ℝ) ^ (d * k)) ^ 320 = ((32 / 17 : ℝ) ^ 320) ^ (d * k) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h8 : ((32 / 17 : ℝ) ^ 320) ^ (d * k) < ((32 / 17 : ℝ) ^ 320) ^ (d * k) :=
    calc ((32 / 17 : ℝ) ^ 320) ^ (d * k)
        = ((32 / 17 : ℝ) ^ (d * k)) ^ 320 := h7.symm
      _ ≤ (2 ^ b * 9 ^ s * ((2 * T) ^ b * E ^ b)) ^ 320 := h2
      _ = (2 * E) ^ (320 * b) * 2 ^ (320 * b) * 9 ^ (320 * s) * (T ^ (5 * b)) ^ 64 := h3
      _ ≤ (2 * E) ^ (5 * (d * k)) * 2 ^ (5 * (d * k)) * 9 ^ (5 * (d * k))
          * ((16 : ℝ) ^ (d * k)) ^ 64 := h4
      _ = ((2 * E) ^ 5 * 2 ^ 5 * 9 ^ 5 * 16 ^ 64) ^ (d * k) := h5
      _ < ((32 / 17 : ℝ) ^ 320) ^ (d * k) := h6
  exact lt_irrefl _ h8

end VectorScores
