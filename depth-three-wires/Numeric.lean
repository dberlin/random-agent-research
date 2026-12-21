import Mathlib
import Words
import Rectangle

/-!
# Arithmetic and asymptotics for the headline bound
-/

namespace DepthThree

/-! ### Pell numbers -/

theorem pell_add_two (h : ℕ) : pell (h + 2) = 2 * pell (h + 1) + pell h := rfl

theorem pell_le_succ (h : ℕ) : pell h ≤ pell (h + 1) := by
  cases h with
  | zero => simp [pell]
  | succ h => rw [pell_add_two]; omega

theorem pell_succ_le (h : ℕ) : pell (h + 1) ≤ 3 * pell h := by
  cases h with
  | zero => simp [pell]
  | succ h =>
    have := pell_le_succ h
    rw [pell_add_two]; omega

theorem two_pow_le_pell : ∀ h, 2 ^ h ≤ pell h
  | 0 => by simp [pell]
  | 1 => by simp [pell]
  | (h + 2) => by
    have := two_pow_le_pell (h + 1)
    rw [pell_add_two, pow_succ]
    omega

theorem pell_pos (h : ℕ) : 0 < pell h := lt_of_lt_of_le (by positivity) (two_pow_le_pell h)

theorem lt_pell (h : ℕ) : h < pell h := lt_of_lt_of_le Nat.lt_two_pow_self (two_pow_le_pell h)

/-- The height: `n ^ 32 ≤ 2 ^ pell h < n ^ 96`. -/
theorem exists_height (n : ℕ) (hn : 2 ≤ n) :
    ∃ h, n ^ 32 ≤ 2 ^ pell h ∧ 2 ^ pell h < n ^ 96 := by
  classical
  have hex : ∃ h, n ^ 32 ≤ 2 ^ pell h := by
    refine ⟨32 * n, ?_⟩
    calc n ^ 32 ≤ (2 ^ n) ^ 32 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 32
      _ = 2 ^ (32 * n) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ pell (32 * n) := Nat.pow_le_pow_right (by norm_num) (lt_pell _).le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hh : Nat.find hex with _ | h'
  · exfalso
    have h1 := Nat.find_spec hex
    rw [hh] at h1
    have h2 : 2 ^ 32 ≤ n ^ 32 := Nat.pow_le_pow_left hn 32
    have h3 : pell 0 = 1 := rfl
    rw [h3] at h1
    omega
  · have hmin : ¬ n ^ 32 ≤ 2 ^ pell h' := Nat.find_min hex (by omega)
    push Not at hmin
    calc 2 ^ pell (h' + 1) ≤ 2 ^ (pell h' * 3) :=
          Nat.pow_le_pow_right (by norm_num) (by have := pell_succ_le h'; omega)
      _ = (2 ^ pell h') ^ 3 := by rw [pow_mul]
      _ < (n ^ 32) ^ 3 := Nat.pow_lt_pow_left hmin (by norm_num)
      _ = n ^ 96 := by rw [← pow_mul]

/-! ### The slot length -/

theorem exists_q (n P : ℕ) (hP : 0 < P) (hn : 600 * P + 2 ≤ n) :
    ∃ q', 8 ≤ q' ∧ 1 + P * (2 + 32 * q') ≤ n ∧ n ≤ 64 * (P * q') ∧ q' ≤ n := by
  have hP32 : 0 < 32 * P := by omega
  refine ⟨(n - 1 - 2 * P) / (32 * P), ?_⟩
  set q' := (n - 1 - 2 * P) / (32 * P) with hq'
  have ha : 32 * P * q' ≤ n - 1 - 2 * P := Nat.mul_div_le _ _
  have hb : n - 1 - 2 * P < 32 * P * (q' + 1) := Nat.lt_mul_div_succ _ hP32
  have ha' : 32 * (P * q') ≤ n - 1 - 2 * P := by
    calc 32 * (P * q') = 32 * P * q' := by ring
      _ ≤ _ := ha
  have hb' : n - 1 - 2 * P < 32 * (P * q') + 32 * P := by
    calc n - 1 - 2 * P < 32 * P * (q' + 1) := hb
      _ = _ := by ring
  have h8 : 8 ≤ q' := by
    by_contra hcon
    have h1 : q' + 1 ≤ 8 := by omega
    have h2 : 32 * P * (q' + 1) ≤ 32 * P * 8 := Nat.mul_le_mul_left _ h1
    omega
  have hqP : q' ≤ P * q' := Nat.le_mul_of_pos_left _ hP
  have he : P * (2 + 32 * q') = 2 * P + 32 * (P * q') := by ring
  refine ⟨h8, ?_, ?_, ?_⟩
  · rw [he]; omega
  · omega
  · omega

/-! ### The final counting contradiction -/

theorem smallSets_pos (k a : ℕ) : 1 ≤ smallSets k a := by
  unfold smallSets
  exact Finset.card_pos.2 ⟨∅, by simp⟩

theorem no_small (k s Xv N : ℕ) (h1 : 2 ^ k ≤ (s + 1) * Xv) (hs : 1 ≤ s)
    (h2 : 3 ^ k * s ≤ 3 ^ (k / 4) * 4 ^ k) (hX : 2 * Xv < N) (hN : N ^ 16 ≤ 8 ^ k) : False := by
  have hA : 2 ^ k ≤ 2 * Xv * s := by
    calc 2 ^ k ≤ (s + 1) * Xv := h1
      _ ≤ (s + s) * Xv := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * Xv * s := by ring
  have hB : 6 ^ k ≤ 2 * Xv * (3 ^ (k / 4) * 4 ^ k) := by
    calc 6 ^ k = 3 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
      _ ≤ 3 ^ k * (2 * Xv * s) := Nat.mul_le_mul_left _ hA
      _ = 2 * Xv * (3 ^ k * s) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  have e6 : (6 ^ k) ^ 4 = 27 ^ k * (3 ^ k * 16 ^ k) := by
    rw [pow_right_comm, ← mul_pow, ← mul_pow]; norm_num
  have e4 : (4 ^ k) ^ 4 = 16 ^ k * 16 ^ k := by
    rw [pow_right_comm, ← mul_pow]; norm_num
  have e3 : (3 ^ (k / 4)) ^ 4 ≤ 3 ^ k := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC : 27 ^ k * (3 ^ k * 16 ^ k) ≤ ((2 * Xv) ^ 4 * 16 ^ k) * (3 ^ k * 16 ^ k) := by
    calc 27 ^ k * (3 ^ k * 16 ^ k) = (6 ^ k) ^ 4 := e6.symm
      _ ≤ (2 * Xv * (3 ^ (k / 4) * 4 ^ k)) ^ 4 := Nat.pow_le_pow_left hB 4
      _ = (2 * Xv) ^ 4 * ((3 ^ (k / 4)) ^ 4 * (4 ^ k) ^ 4) := by
          rw [mul_pow (2 * Xv), mul_pow (3 ^ (k / 4))]
      _ ≤ (2 * Xv) ^ 4 * (3 ^ k * (16 ^ k * 16 ^ k)) :=
          Nat.mul_le_mul_left _ (by rw [e4]; exact Nat.mul_le_mul_right _ e3)
      _ = _ := by ring
  have hD : 27 ^ k ≤ (2 * Xv) ^ 4 * 16 ^ k := Nat.le_of_mul_le_mul_right hC (by positivity)
  have e27 : 8 ^ k * (16 ^ k) ^ 4 ≤ (27 ^ k) ^ 4 := by
    rw [pow_right_comm 27, pow_right_comm 16, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) k
  have hE : 8 ^ k * (16 ^ k) ^ 4 ≤ (2 * Xv) ^ 16 * (16 ^ k) ^ 4 := by
    calc 8 ^ k * (16 ^ k) ^ 4 ≤ (27 ^ k) ^ 4 := e27
      _ ≤ ((2 * Xv) ^ 4 * 16 ^ k) ^ 4 := Nat.pow_le_pow_left hD 4
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hF : 8 ^ k ≤ (2 * Xv) ^ 16 := Nat.le_of_mul_le_mul_right hE (by positivity)
  have hG : (2 * Xv) ^ 16 < N ^ 16 := Nat.pow_lt_pow_left hX (by norm_num)
  omega

/-! ### Real estimates -/

section Reals

open Real

theorem lam_sq : (1 + √2) ^ 2 = 2 * (1 + √2) + 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination h

theorem lam_pow_le (h : ℕ) :
    (1 + √2) ^ h ≤ (1 + √2) * pell h ∧ (1 + √2) ^ (h + 1) ≤ (1 + √2) * pell (h + 1) := by
  have hl : (0:ℝ) ≤ √2 := Real.sqrt_nonneg 2
  induction h with
  | zero =>
    have h0 : pell 0 = 1 := rfl
    have h1 : pell 1 = 2 := rfl
    constructor
    · rw [h0]; norm_num
    · rw [zero_add, h1]; norm_num; linarith
  | succ h ih =>
    refine ⟨ih.2, ?_⟩
    have e : (1 + √2) ^ (h + 1 + 1) = 2 * (1 + √2) ^ (h + 1) + (1 + √2) ^ h := by
      rw [pow_succ, pow_succ]
      linear_combination (1 + √2) ^ h * lam_sq
    have e2 : ((pell (h + 1 + 1) : ℕ) : ℝ) = 2 * (pell (h + 1) : ℝ) + (pell h : ℝ) := by
      rw [pell_add_two]; push_cast; ring
    rw [e, e2]
    linarith [ih.1, ih.2]

theorem four_pow_le (h : ℕ) :
    (4:ℝ) ^ h ≤ 4 * (pell h : ℝ) ^ (2 * logb (1 + √2) 2) := by
  have hl0 : (0:ℝ) < 1 + √2 := by linarith [Real.sqrt_nonneg 2]
  have hl1 : (1:ℝ) < 1 + √2 := by linarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
  have hβ : 0 ≤ 2 * logb (1 + √2) 2 := by
    have := Real.logb_pos hl1 (show (1:ℝ) < 2 by norm_num)
    linarith
  have hlβ : (1 + √2) ^ (2 * logb (1 + √2) 2) = 4 := by
    rw [mul_comm, Real.rpow_mul hl0.le, Real.rpow_logb hl0 hl1.ne' (by norm_num)]
    norm_num
  have e1 : (4:ℝ) ^ h = ((1 + √2) ^ h) ^ (2 * logb (1 + √2) 2) := by
    rw [← Real.rpow_natCast ((1 + √2)) h, ← Real.rpow_mul hl0.le, mul_comm,
      Real.rpow_mul hl0.le, hlβ, Real.rpow_natCast]
  rw [e1]
  calc ((1 + √2) ^ h) ^ (2 * logb (1 + √2) 2)
      ≤ ((1 + √2) * pell h) ^ (2 * logb (1 + √2) 2) :=
        Real.rpow_le_rpow (by positivity) (lam_pow_le h).1 hβ
    _ = (1 + √2) ^ (2 * logb (1 + √2) 2) * (pell h : ℝ) ^ (2 * logb (1 + √2) 2) :=
        Real.mul_rpow hl0.le (Nat.cast_nonneg _)
    _ = _ := by rw [hlβ]

theorem lt_log_of_pow_lt (n k e : ℕ) (hn : 2 ≤ n) (hup : 2 ^ k < n ^ e) :
    (k : ℝ) < e * logb 2 n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : ((2:ℝ) ^ k) < (n:ℝ) ^ e := by exact_mod_cast hup
  have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h1
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  exact h2

theorem pell_lt_log (n h : ℕ) (hn : 2 ≤ n) (hup : 2 ^ pell h < n ^ 96) :
    (pell h : ℝ) < 96 * logb 2 n := by
  have h1 := lt_log_of_pow_lt n (pell h) 96 hn hup
  have h2 : ((96:ℕ):ℝ) = 96 := by norm_num
  rw [h2] at h1
  exact h1

theorem eventually_log_sq : ∃ n₁ : ℕ, ∀ n ≥ n₁, 600 * (96 * Real.logb 2 n) ^ 2 + 2 ≤ (n:ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε : 0 < Real.log 2 ^ 2 / (2 * 600 * 96 ^ 2) := by positivity
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).def hε
  have h' : ∀ᶠ x : ℝ in Filter.atTop, 600 * (96 * Real.logb 2 x) ^ 2 + 2 ≤ x := by
    filter_upwards [h, Filter.eventually_ge_atTop (4:ℝ)] with x hx hx4
    have hx0 : 0 ≤ x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg hx0, abs_of_nonneg (by positivity)]
      at hx
    have h3 : (Real.log x / Real.log 2) ^ 2 ≤ x / (2 * 600 * 96 ^ 2) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc Real.log x ^ 2 ≤ Real.log 2 ^ 2 / (2 * 600 * 96 ^ 2) * x := hx
        _ = _ := by ring
    have h4 : 600 * (96 * Real.logb 2 x) ^ 2 = 600 * 96 ^ 2 * (Real.log x / Real.log 2) ^ 2 := by
      rw [← Real.log_div_log]; ring
    rw [h4]
    have h5 : 600 * 96 ^ 2 * (Real.log x / Real.log 2) ^ 2 ≤ x / 2 := by
      calc 600 * 96 ^ 2 * (Real.log x / Real.log 2) ^ 2
          ≤ 600 * 96 ^ 2 * (x / (2 * 600 * 96 ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = x / 2 := by ring
    linarith
  have h'' := tendsto_natCast_atTop_atTop.eventually h'
  exact Filter.eventually_atTop.1 h''

theorem real_bound (α : ℝ) (hα : α = 1 + 2 * logb (1 + √2) 2) (n h q' W ℓ : ℕ) (hn2 : 2 ≤ n)
    (hup : 2 ^ pell h < n ^ 96) (hnq : n ≤ 64 * (pell h * 2 ^ h * q'))
    (hW : q' ^ 2 * pell h < ℓ * W) (hℓ : 1 ≤ ℓ) :
    1 / (16384 * (96:ℝ) ^ α * ℓ) * (n:ℝ) ^ 2 / (logb 2 n) ^ α ≤ W := by
  have hk0 : (0:ℝ) < pell h := by exact_mod_cast pell_pos h
  have hL : (pell h : ℝ) < 96 * logb 2 n := pell_lt_log n h hn2 hup
  have hLpos : 0 < logb 2 n := by linarith
  have hl1 : (1:ℝ) < 1 + √2 := by linarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
  have hβ : 0 < logb (1 + √2) 2 := Real.logb_pos hl1 (by norm_num)
  have hα0 : 0 ≤ α := by rw [hα]; linarith
  have hnat : n ^ 2 ≤ 4096 * (pell h * 4 ^ h) * (ℓ * W) := by
    calc n ^ 2 ≤ (64 * (pell h * 2 ^ h * q')) ^ 2 := Nat.pow_le_pow_left hnq 2
      _ = 4096 * (pell h * 4 ^ h) * (q' ^ 2 * pell h) := by
          rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hW.le
  have hreal : (n:ℝ) ^ 2 ≤ 4096 * ((pell h : ℝ) * 4 ^ h) * ((ℓ : ℝ) * W) := by
    exact_mod_cast hnat
  have h4 : (pell h : ℝ) * 4 ^ h ≤ 4 * (96:ℝ) ^ α * (logb 2 n) ^ α := by
    have a1 := four_pow_le h
    have a2 : (pell h : ℝ) * (pell h : ℝ) ^ (2 * logb (1 + √2) 2) = (pell h : ℝ) ^ α := by
      rw [hα, Real.rpow_add hk0, Real.rpow_one]
    have a3 : (pell h : ℝ) ^ α ≤ (96 * logb 2 n) ^ α := Real.rpow_le_rpow hk0.le hL.le hα0
    have a4 : (96 * logb 2 n) ^ α = (96:ℝ) ^ α * (logb 2 n) ^ α :=
      Real.mul_rpow (by norm_num) hLpos.le
    calc (pell h : ℝ) * 4 ^ h ≤ pell h * (4 * (pell h : ℝ) ^ (2 * logb (1 + √2) 2)) :=
          mul_le_mul_of_nonneg_left a1 hk0.le
      _ = 4 * (pell h : ℝ) ^ α := by rw [← a2]; ring
      _ ≤ 4 * ((96:ℝ) ^ α * (logb 2 n) ^ α) := by rw [← a4]; linarith
      _ = _ := by ring
  have hD : 0 < (logb 2 n) ^ α := Real.rpow_pos_of_pos hLpos α
  have h96 : 0 < (96:ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hℓ' : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hW0 : (0:ℝ) ≤ W := Nat.cast_nonneg _
  rw [div_le_iff₀ hD, one_div, inv_mul_le_iff₀ (by positivity)]
  calc (n:ℝ) ^ 2 ≤ 4096 * ((pell h : ℝ) * 4 ^ h) * ((ℓ : ℝ) * W) := hreal
    _ ≤ 4096 * (4 * (96:ℝ) ^ α * (logb 2 n) ^ α) * ((ℓ : ℝ) * W) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num))
          (by positivity)
    _ = _ := by ring

end Reals

end DepthThree
