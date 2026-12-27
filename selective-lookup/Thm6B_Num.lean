module

public import Thm6B_Gen
public import Theorem6Statement

/-!
# Theorem 6, linear layers: numerical lemmas

Polynomials are eventually below `2^w` (`ev_pow_le`); conversions between the real
powers of the statement of `GoodBase` and powers of two (`rpow_eighth_ge`,
`rpow_fifth_ge`, `rpow_055_le`, `capH_le`, `div_rpow005_le`); the conditions of
`gen_exists` in a form adapted to powers of two (`hst1_of`, `hsum_single`, `tail_le`,
`E_pow`, `hE_of`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6B

open Finset

noncomputable section

/-- Polynomials are eventually below `2^w`. -/
theorem ev_pow_le (K : ℝ) (d : ℕ) : ∃ W : ℕ, ∀ w ≥ W, K * ((w : ℝ) + 1) ^ d ≤ 2 ^ w := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two : (1 : ℝ) < 2)
  have h' := h.comp (Filter.tendsto_add_atTop_nat 1)
  have hev := h'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (|K| + 1)) by positivity))
  obtain ⟨W, hW⟩ := Filter.eventually_atTop.mp hev
  refine ⟨W, fun w hw => ?_⟩
  have h1 := hW w hw
  simp only [Function.comp_apply] at h1
  push_cast at h1
  rw [div_lt_iff₀ (by positivity)] at h1
  have hK : 0 < |K| + 1 := by positivity
  have h2 : ((w : ℝ) + 1) ^ d ≤ 2 ^ w / (|K| + 1) := by
    have : 1 / (2 * (|K| + 1)) * (2 : ℝ) ^ (w + 1) = 2 ^ w / (|K| + 1) := by
      rw [pow_succ]
      field_simp
    linarith
  have h3 : 0 ≤ ((w : ℝ) + 1) ^ d := by positivity
  calc K * ((w : ℝ) + 1) ^ d ≤ |K| * ((w : ℝ) + 1) ^ d :=
        mul_le_mul_of_nonneg_right (le_abs_self K) h3
    _ ≤ (|K| + 1) * ((w : ℝ) + 1) ^ d := by nlinarith
    _ ≤ (|K| + 1) * (2 ^ w / (|K| + 1)) := mul_le_mul_of_nonneg_left h2 hK.le
    _ = 2 ^ w := by field_simp

theorem two_pow_real (b : ℕ) (r : ℝ) : ((2 : ℝ) ^ b) ^ r = (2 : ℝ) ^ ((b : ℝ) * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- `b^(-1/8) ≥ 2^(-(5w+5))` when `b < 2^(40w+40)`. -/
theorem rpow_eighth_ge (b w : ℕ) (hb1 : 1 ≤ b) (hb : b < 2 ^ (40 * w + 40)) :
    (1 / 2 : ℝ) ^ (5 * w + 5) ≤ (b : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hbr : (b : ℝ) ≤ ((2 : ℝ) ^ (5 * w + 5)) ^ (8 : ℕ) := by
    rw [← pow_mul]
    have : (b : ℝ) < (2 : ℝ) ^ (40 * w + 40) := by exact_mod_cast hb
    rw [show (5 * w + 5) * 8 = 40 * w + 40 by ring]
    exact this.le
  have h8 : (b : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (5 * w + 5) := by
    have := Real.rpow_le_rpow hb0.le hbr (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast (((2 : ℝ) ^ (5 * w + 5))), ← Real.rpow_mul (by positivity)] at this
    norm_num at this
    exact this
  rw [Real.rpow_neg hb0.le, one_div_pow, one_div]
  exact inv_anti₀ (by positivity) h8

/-- `M^(-1/5) ≥ 2^(-(b/5 + 1))`. -/
theorem rpow_fifth_ge (b : ℕ) :
    (1 / 2 : ℝ) ^ (b / 5 + 1) ≤ ((2 : ℝ) ^ b) ^ (-(1 / 5 : ℝ)) := by
  rw [two_pow_real, one_div_pow, ← Real.rpow_natCast, one_div, ← Real.rpow_neg (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : ((b / 5 : ℕ) : ℝ) + 1 ≥ (b : ℝ) / 5 := by
    have h1 : b < 5 * (b / 5 + 1) := by omega
    have h2 : (b : ℝ) < 5 * ((b / 5 : ℕ) + 1 : ℝ) := by exact_mod_cast h1
    linarith
  push_cast
  linarith

/-- `M^0.55 ≤ 2^(11b/20 + 1)`. -/
theorem rpow_055_le (b : ℕ) : ((2 : ℝ) ^ b) ^ (0.55 : ℝ) ≤ (2 : ℝ) ^ (11 * b / 20 + 1) := by
  rw [two_pow_real, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h1 : 11 * b < 20 * (11 * b / 20 + 1) := by omega
  have h2 : (11 * b : ℝ) < 20 * ((11 * b / 20 : ℕ) + 1 : ℝ) := by exact_mod_cast h1
  push_cast
  norm_num
  linarith

/-- `capH b ≤ 2^(b - 20w)` when `2^(40w) ≤ b`. -/
theorem capH_le (b w : ℕ) (hb : 2 ^ (40 * w) ≤ b) : Thm6.capH b ≤ 2 ^ (b - 20 * w) := by
  have hb1 : 1 ≤ b := le_trans Nat.one_le_two_pow hb
  have hwb : 20 * w ≤ b := by
    have : 40 * w < 2 ^ (40 * w) := Nat.lt_two_pow_self
    omega
  unfold Thm6.capH
  apply Nat.floor_le_of_le
  have hsq : (2 : ℝ) ^ (20 * w) ≤ Real.sqrt b := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _), ← pow_mul]
    rw [show 20 * w * 2 = 40 * w by ring]
    exact_mod_cast hb
  have hs0 : (0 : ℝ) < Real.sqrt b := lt_of_lt_of_le (by positivity) hsq
  rw [div_le_iff₀ hs0]
  push_cast
  calc (2 : ℝ) ^ b = 2 ^ (b - 20 * w) * 2 ^ (20 * w) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (b - 20 * w) * Real.sqrt b := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- `M / b^0.05 ≤ 2^(b - 2w)` when `2^(40w) ≤ b`. -/
theorem div_rpow005_le (b w : ℕ) (hb : 2 ^ (40 * w) ≤ b) :
    (2 : ℝ) ^ b / (b : ℝ) ^ (0.05 : ℝ) ≤ 2 ^ (b - 2 * w) := by
  have hb1 : 1 ≤ b := le_trans Nat.one_le_two_pow hb
  have hwb : 2 * w ≤ b := by
    have : 40 * w < 2 ^ (40 * w) := Nat.lt_two_pow_self
    omega
  have hbr : ((2 : ℝ) ^ (2 * w)) ^ (20 : ℕ) ≤ b := by
    rw [← pow_mul, show 2 * w * 20 = 40 * w by ring]
    exact_mod_cast hb
  have h1 : (2 : ℝ) ^ (2 * w) ≤ (b : ℝ) ^ (0.05 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hbr (by norm_num : (0 : ℝ) ≤ 0.05)
    rw [← Real.rpow_natCast (((2 : ℝ) ^ (2 * w))), ← Real.rpow_mul (by positivity),
      show ((20 : ℕ) : ℝ) * (0.05 : ℝ) = 1 by norm_num, Real.rpow_one] at this
    exact this
  have h0 : (0 : ℝ) < (b : ℝ) ^ (0.05 : ℝ) := lt_of_lt_of_le (by positivity) h1
  rw [div_le_iff₀ h0]
  calc (2 : ℝ) ^ b = 2 ^ (b - 2 * w) * 2 ^ (2 * w) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (b - 2 * w) * (b : ℝ) ^ (0.05 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ### The conditions of `gen_exists` -/

/-- The first-layer condition for powers of two. -/
theorem hst1_of (b n m a g : ℕ) (K : ℝ) (hn : (n : ℝ) ≤ K * 2 ^ b) (hm : m ≤ b)
    (ha : b + 3 * m + g ≤ 4 * a) (hg : 2 ^ 47 * (K + 1) ≤ (2 : ℝ) ^ g) :
    2 ^ 47 * ((n : ℝ) + (2 ^ m : ℕ)) * (((2 ^ m : ℕ) : ℝ)) ^ 3 ≤ (((2 ^ a : ℕ) : ℝ)) ^ 4 := by
  push_cast
  have h1 : (n : ℝ) + 2 ^ m ≤ (K + 1) * 2 ^ b := by
    have : (2 : ℝ) ^ m ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hm
    nlinarith
  calc 2 ^ 47 * ((n : ℝ) + 2 ^ m) * ((2 : ℝ) ^ m) ^ 3 ≤ 2 ^ 47 * ((K + 1) * 2 ^ b) * ((2 : ℝ) ^ m) ^ 3 := by
        gcongr
    _ = (2 ^ 47 * (K + 1)) * 2 ^ (b + 3 * m) := by rw [← pow_mul, pow_add]; ring
    _ ≤ 2 ^ g * 2 ^ (b + 3 * m) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = 2 ^ (b + 3 * m + g) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (4 * a) := pow_le_pow_right₀ (by norm_num) ha
    _ = ((2 : ℝ) ^ a) ^ 4 := by rw [← pow_mul, mul_comm]

theorem exp_two_gt : (4 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  nlinarith

/-- The tail bound: `(∑_{t ≤ T} binom n t) · 2 e^{-E} ≤ 2 e^{-2}` when `T (1 + log A) + 2 ≤ E`
and `n + T ≤ A T`. -/
theorem tail_le (n T : ℕ) (hT : 1 ≤ T) (A E : ℝ) (hA : (n : ℝ) + T ≤ A * T)
    (hE : T * (1 + Real.log A) + 2 ≤ E) :
    (∑ t ∈ range (T + 1), ((n.choose t : ℕ) : ℝ)) * (2 * Real.exp (-E)) ≤ 2 * Real.exp (-2) := by
  have h1 := (sum_choose_le n T hT).trans (binom_bound_le n T hT A hA)
  calc (∑ t ∈ range (T + 1), ((n.choose t : ℕ) : ℝ)) * (2 * Real.exp (-E))
      ≤ Real.exp (T * (1 + Real.log A)) * (2 * Real.exp (-E)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * Real.exp (T * (1 + Real.log A) - E) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ 2 * Real.exp (-2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        linarith

theorem two_exp_neg_two_lt : 2 * Real.exp (-2) < 1 / 2 := by
  rw [Real.exp_neg]
  have := exp_two_gt
  have h0 : 0 < Real.exp 2 := Real.exp_pos 2
  rw [mul_inv_lt_iff₀ h0]
  linarith

theorem sum_Icc_le_range (n tlo T : ℕ) (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (∑ t ∈ Icc tlo T, ((n.choose t : ℕ) : ℝ) * f t) ≤ ∑ t ∈ range (T + 1), ((n.choose t : ℕ) : ℝ) * f t :=
  sum_le_sum_of_subset_of_nonneg (fun t ht => by
    rw [mem_range]; have := (mem_Icc.mp ht).2; omega) fun t _ _ => mul_nonneg (Nat.cast_nonneg _) (hf t)

/-- The Hoeffding condition for a constant tolerance. -/
theorem hsum_single (n tlo T : ℕ) (hT : 1 ≤ T) (A E : ℝ) (hA : (n : ℝ) + T ≤ A * T)
    (hE : T * (1 + Real.log A) + 2 ≤ E) :
    (∑ t ∈ Icc tlo T, ((n.choose t : ℕ) : ℝ) * (2 * Real.exp (-E))) < 1 := by
  refine lt_of_le_of_lt (sum_Icc_le_range n tlo T _ fun _ => by positivity) ?_
  rw [← sum_mul]
  have := tail_le n T hT A E hA hE
  have := two_exp_neg_two_lt
  linarith

/-- `2^a δ² / 2` for `δ = 2^(-k)`. -/
theorem E_pow (a k : ℕ) (h : 2 * k + 1 ≤ a) :
    ((2 ^ a : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 / 2 = (2 : ℝ) ^ (a - (2 * k + 1)) := by
  push_cast
  have : (2 : ℝ) ^ a = 2 ^ (a - (2 * k + 1)) * 2 ^ (2 * k + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [this, pow_succ, pow_mul]
  field_simp
  rw [← pow_mul, ← pow_mul, mul_comm k 2, ← mul_pow]
  norm_num

/-- `log ((K+1) 2^d) ≤ log (K+1) + d`. -/
theorem log_le (K : ℝ) (hK : 0 ≤ K) (d : ℕ) :
    Real.log ((K + 1) * 2 ^ d) ≤ Real.log (K + 1) + d := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have := Real.log_two_lt_d9
  have : (d : ℝ) * Real.log 2 ≤ d := by
    have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  linarith

/-- The exponent condition for powers of two: `2^m (1 + log A) + 2 ≤ 2^e`. -/
theorem hE_of (K : ℝ) (hK : 0 ≤ K) (m d e g : ℕ) (hme : m + g ≤ e)
    (hg : 3 + Real.log (K + 1) + d ≤ (2 : ℝ) ^ g) :
    ((2 ^ m : ℕ) : ℝ) * (1 + Real.log ((K + 1) * 2 ^ d)) + 2 ≤ (2 : ℝ) ^ e := by
  have hl := log_le K hK d
  have hL : 0 ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
  push_cast
  have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  calc (2 : ℝ) ^ m * (1 + Real.log ((K + 1) * 2 ^ d)) + 2
      ≤ 2 ^ m * (1 + (Real.log (K + 1) + d)) + 2 ^ m * 2 := by
        have : (0 : ℝ) ≤ 2 ^ m := by positivity
        nlinarith
    _ = 2 ^ m * (3 + Real.log (K + 1) + d) := by ring
    _ ≤ 2 ^ m * 2 ^ g := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 2 ^ (m + g) := by rw [pow_add]
    _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) hme

end

end Thm6B

end SelectiveLookup
