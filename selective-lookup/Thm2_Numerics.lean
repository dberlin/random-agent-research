module

public import Depth4Numerics
public import Depth5Numerics

/-!
# Theorem 2: numerics shared by the three assertions

Constants: `lam = 2`, `m = 7 / 8`, `δ = 1 / 8`, description budget `D = M / 8`,
output proviso `τ = 1 / 16`. No circuits appear here.
-/

@[expose] public section

namespace SelectiveLookup

open Filter

theorem thm2_rho : (1 + Real.exp (-1)) / 2 ≤ Real.exp (-(1 / 4)) :=
  d5n_flag.trans (Real.exp_le_exp.2 (by norm_num))

theorem thm2_exp_four : Real.exp (-2 * 2) ≤ 1 / 16 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    rw [h4]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  rw [show (-2 * 2 : ℝ) = -4 by norm_num, Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h16

/-- The description budget `M / 8` is admissible for `lam = 2`, `m = 7/8`, `δ = 1/8`. -/
theorem thm2_hD (b : ℕ) :
    (2 : ℝ) ^ b / 8 ≤
      2 ^ b * (Real.log 2 - Real.exp (-2 * 2) - 2 * (1 + 1 / 8 - 7 / 8)) := by
  have h1 := thm2_exp_four
  have h2 := Real.log_two_gt_d9
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have : (1 : ℝ) / 8 ≤ Real.log 2 - Real.exp (-2 * 2) - 2 * (1 + 1 / 8 - 7 / 8) := by
    norm_num at h2 ⊢
    linarith
  calc (2 : ℝ) ^ b / 8 = 2 ^ b * (1 / 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hM.le

theorem thm2_rpow_eq (x : ℝ) (b : ℕ) : ((2 : ℝ) ^ b) ^ x = (2 : ℝ) ^ (x * b) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

theorem thm2_two_pow_floor_le (x : ℝ) (hx : 0 ≤ x) (b : ℕ) :
    (2 : ℝ) ^ ⌊x * b⌋₊ ≤ ((2 : ℝ) ^ b) ^ x := by
  rw [thm2_rpow_eq, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))

theorem thm2_le_two_pow_floor (x : ℝ) (b : ℕ) :
    ((2 : ℝ) ^ b) ^ x ≤ 2 * 2 ^ ⌊x * b⌋₊ := by
  rw [thm2_rpow_eq, ← pow_succ', ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  exact (Nat.lt_floor_add_one _).le

theorem thm2_rpow_split (M : ℝ) (hM : 0 < M) (x y : ℝ) : M ^ x * M ^ (y - x) = M ^ y := by
  rw [← Real.rpow_add hM]
  congr 1
  ring

/-- The facts about `b` used by all three assertions. -/
theorem thm2_eventually (a α η c₀ : ℝ) (ha : 0 < a) (ha1 : a < 1) (hη : 0 < η)
    (hα : a + η < α) (hc₀ : 0 < c₀) :
    ∀ᶠ b : ℕ in atTop, 1 ≤ b ∧ 6 ≤ ((2 : ℝ) ^ b) ^ a ∧
      256 * b * ((2 : ℝ) ^ b) ^ a ≤ c₀ * ((2 : ℝ) ^ b) ^ α ∧
      24576 * (b : ℝ) ^ 2 * ((2 : ℝ) ^ b) ^ a * ((2 : ℝ) ^ b) ^ η ≤ c₀ * ((2 : ℝ) ^ b) ^ α ∧
      8192 * ((2 : ℝ) ^ b) ^ a ≤ η * c₀ * 2 ^ b := by
  filter_upwards [eventually_ge_atTop 1, d4n_eventually_pow_le a ha 6 0,
    d4n_eventually_pow_le (α - a) (by linarith) (256 / c₀) 1,
    d4n_eventually_pow_le (α - (a + η)) (by linarith) (24576 / c₀) 2,
    d4n_eventually_pow_le (1 - a) (by linarith) (8192 / (η * c₀)) 0] with b h1 h2 h3 h4 h5
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hN : (0 : ℝ) < ((2 : ℝ) ^ b) ^ a := by positivity
  have hE : (0 : ℝ) < ((2 : ℝ) ^ b) ^ η := by positivity
  refine ⟨h1, by simpa using h2, ?_, ?_, ?_⟩
  · rw [← thm2_rpow_split _ hM a α]
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc₀] at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 hN.le]
  · have e : ((2 : ℝ) ^ b) ^ a * ((2 : ℝ) ^ b) ^ η * ((2 : ℝ) ^ b) ^ (α - (a + η)) =
        ((2 : ℝ) ^ b) ^ α := by
      rw [← Real.rpow_add hM, ← Real.rpow_add hM]
      congr 1
      ring
    rw [← e]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₀] at h4
    have := mul_le_mul_of_nonneg_left h4 (mul_pos hN hE).le
    nlinarith
  · have e : ((2 : ℝ) ^ b) ^ a * ((2 : ℝ) ^ b) ^ (1 - a) = 2 ^ b := by
      rw [thm2_rpow_split _ hM a 1, Real.rpow_one]
    rw [pow_zero, mul_one, div_le_iff₀ (by positivity)] at h5
    have := mul_le_mul_of_nonneg_left h5 hN.le
    nlinarith

/-- From the lower bound on `μ` to the two consequences used by the tails. -/
theorem thm2_mu_facts {bR N A E μ c₀ R0 : ℝ} (hb : 1 ≤ bR) (hN : 1 ≤ N)
    (hR0 : 0 < R0) (hRE : R0 ≤ E)
    (h1 : c₀ * A / bR ≤ μ) (h3 : 256 * bR * N ≤ c₀ * A)
    (h4 : 24576 * bR ^ 2 * N * E ≤ c₀ * A) :
    256 * N ≤ μ ∧ bR + 2 * N ≤ μ / (8192 * R0) := by
  have hb0 : 0 < bR := by linarith
  have hE : 0 < E := lt_of_lt_of_le hR0 hRE
  constructor
  · refine le_trans ?_ h1
    rw [le_div_iff₀ hb0]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have hμ : c₀ * A ≤ μ * bR := by
      rw [div_le_iff₀ hb0] at h1
      exact h1
    have h5 : bR + 2 * N ≤ 3 * bR * N := by nlinarith
    have h6 : (bR + 2 * N) * (8192 * R0) ≤ 3 * bR * N * (8192 * E) := by
      apply mul_le_mul h5 (by linarith) (by positivity) (by positivity)
    have h7 : 3 * bR * N * (8192 * E) * bR ≤ μ * bR := by
      calc 3 * bR * N * (8192 * E) * bR = 24576 * bR ^ 2 * N * E := by ring
        _ ≤ c₀ * A := h4
        _ ≤ μ * bR := hμ
    have h8 : 3 * bR * N * (8192 * E) ≤ μ := le_of_mul_le_mul_right h7 hb0
    linarith

/-- The step tail exponent. -/
theorem thm2_steps {b B : ℕ} {η c₀ P N : ℝ} (hb : 1 ≤ b) (hη : 0 ≤ η)
    (hB : c₀ * 2 ^ b / b ≤ B) (hP : P ≤ η * c₀ * 2 ^ b / 2048) (hN : 1 ≤ N)
    (hNM : 8192 * N ≤ η * c₀ * 2 ^ b) :
    P - ((⌊(1 / 8 : ℝ) * ((⌊η * b⌋₊ : ℝ) + 1) * B / 32⌋₊ : ℕ) : ℝ) / 4 ≤ -(2 * N) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have h1 : η * b ≤ (⌊η * b⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hB' : c₀ * 2 ^ b ≤ B * b := by
    rw [div_le_iff₀ hb0] at hB
    exact hB
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have h2 : η * c₀ * 2 ^ b / 256 ≤ (1 / 8 : ℝ) * ((⌊η * b⌋₊ : ℝ) + 1) * B / 32 := by
    have : η * (c₀ * 2 ^ b) ≤ ((⌊η * b⌋₊ : ℝ) + 1) * B := by
      calc η * (c₀ * 2 ^ b) ≤ η * (B * b) := mul_le_mul_of_nonneg_left hB' hη
        _ = (η * b) * B := by ring
        _ ≤ ((⌊η * b⌋₊ : ℝ) + 1) * B := mul_le_mul_of_nonneg_right h1 hB0
    linarith
  have h3 : (1 / 8 : ℝ) * ((⌊η * b⌋₊ : ℝ) + 1) * B / 32 <
      ((⌊(1 / 8 : ℝ) * ((⌊η * b⌋₊ : ℝ) + 1) * B / 32⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

/-- **The six terms of `thm2_core` add up to less than `exp (-N)`.** -/
theorem thm2_sum_lt {b t r₀ : ℕ} {μ N P H : ℝ} (hN : 6 ≤ N) (hμN : 256 * N ≤ μ)
    (hμM : μ ≤ 2 ^ b / 1024) (h1 : P - (t : ℝ) / 4 ≤ -(2 * N))
    (h5 : (b : ℝ) + 2 * N ≤ μ / (8192 * 2 ^ r₀)) (hH : H * Real.log 2 ≤ μ / 128) :
    Real.exp P * ((1 + Real.exp (-1)) / 2) ^ t
        + Real.exp (-μ / 8) + Real.exp (-μ)
        + Real.exp (-(1 / 8 * μ) / 16)
        + 2 ^ b * Real.exp (-((1 / 8 : ℝ) ^ 2 * μ) / (128 * 2 ^ r₀))
        + Real.exp (H * Real.log 2 + μ / 4 * Real.log (7 / 8)
            + 18 * μ ^ 2 * Real.log 2 / (2 * (7 / 8) * 2 ^ b) * (1 + 2 / (2 * (7 / 8)))) <
      Real.exp (-N) := by
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hμ0 : 0 ≤ μ := by linarith
  have a1 : Real.exp P * ((1 + Real.exp (-1)) / 2) ^ t ≤ Real.exp (-(2 * N)) := by
    have hρ : ((1 + Real.exp (-1)) / 2) ^ t ≤ Real.exp (-(1 / 4)) ^ t :=
      pow_le_pow_left₀ (by positivity) thm2_rho t
    calc Real.exp P * ((1 + Real.exp (-1)) / 2) ^ t
        ≤ Real.exp P * Real.exp (-(1 / 4)) ^ t :=
          mul_le_mul_of_nonneg_left hρ (Real.exp_pos _).le
      _ = Real.exp (P - (t : ℝ) / 4) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-(2 * N)) := Real.exp_le_exp.2 h1
  have a2 : Real.exp (-μ / 8) ≤ Real.exp (-(2 * N)) := Real.exp_le_exp.2 (by linarith)
  have a3 : Real.exp (-μ) ≤ Real.exp (-(2 * N)) := Real.exp_le_exp.2 (by linarith)
  have a4 : Real.exp (-(1 / 8 * μ) / 16) ≤ Real.exp (-(2 * N)) :=
    Real.exp_le_exp.2 (by linarith)
  have a5 : (2 : ℝ) ^ b * Real.exp (-((1 / 8 : ℝ) ^ 2 * μ) / (128 * 2 ^ r₀)) ≤
      Real.exp (-(2 * N)) := by
    have h2b : (2 : ℝ) ^ b ≤ Real.exp b := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      calc (2 : ℝ) ^ b ≤ Real.exp 1 ^ b := pow_le_pow_left₀ (by norm_num) h2 b
        _ = Real.exp b := by rw [← Real.exp_nat_mul, mul_one]
    have he : -((1 / 8 : ℝ) ^ 2 * μ) / (128 * 2 ^ r₀) = -(μ / (8192 * 2 ^ r₀)) := by
      field_simp
      ring
    rw [he]
    calc (2 : ℝ) ^ b * Real.exp (-(μ / (8192 * 2 ^ r₀)))
        ≤ Real.exp b * Real.exp (-(μ / (8192 * 2 ^ r₀))) :=
          mul_le_mul_of_nonneg_right h2b (Real.exp_pos _).le
      _ = Real.exp (b - μ / (8192 * 2 ^ r₀)) := by rw [← Real.exp_add]; congr 1
      _ ≤ Real.exp (-(2 * N)) := Real.exp_le_exp.2 (by linarith)
  have a6 : Real.exp (H * Real.log 2 + μ / 4 * Real.log (7 / 8)
            + 18 * μ ^ 2 * Real.log 2 / (2 * (7 / 8) * 2 ^ b) * (1 + 2 / (2 * (7 / 8)))) ≤
      Real.exp (-(2 * N)) := by
    refine Real.exp_le_exp.2 ?_
    have hl : Real.log (7 / 8) ≤ -(1 / 8) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 8 by norm_num)
      linarith
    have hl2 := Real.log_two_lt_d9
    have hl2' : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hX : μ ^ 2 / 2 ^ b ≤ μ / 1024 := by
      rw [div_le_iff₀ hM]
      nlinarith
    have hX0 : 0 ≤ μ ^ 2 / 2 ^ b := by positivity
    have e : 18 * μ ^ 2 * Real.log 2 / (2 * (7 / 8) * 2 ^ b) * (1 + 2 / (2 * (7 / 8))) =
        1080 / 49 * Real.log 2 * (μ ^ 2 / 2 ^ b) := by
      field_simp
      ring
    rw [e]
    have h16 : 1080 / 49 * Real.log 2 ≤ 16 := by
      norm_num at hl2
      linarith
    have t3 : 1080 / 49 * Real.log 2 * (μ ^ 2 / 2 ^ b) ≤ μ / 64 := by
      calc 1080 / 49 * Real.log 2 * (μ ^ 2 / 2 ^ b) ≤ 16 * (μ ^ 2 / 2 ^ b) :=
            mul_le_mul_of_nonneg_right h16 hX0
        _ ≤ 16 * (μ / 1024) := mul_le_mul_of_nonneg_left hX (by norm_num)
        _ = μ / 64 := by ring
    have t2 : μ / 4 * Real.log (7 / 8) ≤ -(μ / 32) := by
      have := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ μ / 4 by positivity)
      linarith
    linarith
  have hlast : 6 * Real.exp (-(2 * N)) < Real.exp (-N) := by
    have e : Real.exp (-(2 * N)) = Real.exp (-N) * Real.exp (-N) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h7 : N + 1 ≤ Real.exp N := Real.add_one_le_exp N
    have hinv : Real.exp (-N) * Real.exp N = 1 := by rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp (-N) := Real.exp_pos _
    have h6 : 6 * Real.exp (-N) < 1 := by nlinarith
    rw [e]
    nlinarith
  linarith

end SelectiveLookup
