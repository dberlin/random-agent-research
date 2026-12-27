module

public import Depth4Numerics

/-!
# Numerics for the depth-five bound

Pure real analysis: the choice of the constants of Theorem 1 (depth five) and
the list of explicit inequalities, valid for all large `b`, that the depth-five
argument consumes.  No circuits appear here.

Constants, with `e₀ = η log 2`: `β = 1/2`, `lam = log (16 / e₀)`,
`c₁ = e₀ / (16 lam)`, `m = 1 - c₁`, `Γ = e₀ / 16`, `γ = e₀ / 1000`,
`δ = e₀ / 100`, and
`ζ = min (min (cρ δ c₀ ε / 7168) (ε e₀ / (48 log (max 4 q)))) (c₀ c₁ / 16)`
with `cρ = -log ((3 + e⁻¹) / 4)`.
-/

@[expose] public section

namespace SelectiveLookup

open Filter

/-- `logb 2 b` is eventually below any multiple of a positive power of `b`. -/
theorem d5n_eventually_logb_le_rpow (r : ℝ) (hr : 0 < r) (K : ℝ) :
    ∀ᶠ b : ℕ in atTop, K * Real.logb 2 b ≤ (b : ℝ) ^ r := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := ((isLittleO_log_rpow_atTop hr).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (c := Real.log 2 / (|K| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with b hb hb1
  have hb' : |Real.log (b : ℝ)| ≤ Real.log 2 / (|K| + 1) * |(b : ℝ) ^ r| := hb
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hbR
  have hpow : (0 : ℝ) ≤ (b : ℝ) ^ r := by positivity
  rw [abs_of_nonneg hlog, abs_of_nonneg hpow] at hb'
  have hK : K ≤ |K| + 1 := by linarith [le_abs_self K]
  have hK0 : 0 < |K| + 1 := by positivity
  have h1 : (|K| + 1) * Real.log b ≤ Real.log 2 * (b : ℝ) ^ r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hK0] at hb'
    linarith
  have h2 : K * Real.log b ≤ Real.log 2 * (b : ℝ) ^ r := by
    nlinarith [mul_le_mul_of_nonneg_right hK hlog]
  rw [← Real.log_div_log, ← mul_div_assoc, div_le_iff₀ hl2]
  linarith

/-- A polynomial in `b` is eventually below `x = 2 ^ (b ^ ε / 4)`. -/
theorem d5n_eventually_poly_le_x (ε : ℝ) (hε : 0 < ε) (K : ℝ) (n : ℕ) :
    ∀ᶠ b : ℕ in atTop, K * (b : ℝ) ^ n ≤ (2 : ℝ) ^ ((b : ℝ) ^ ε / 4) := by
  filter_upwards [d5n_eventually_logb_le_rpow ε hε (4 * ((n : ℝ) + 1)),
    eventually_ge_atTop (⌈|K|⌉₊ + 1)] with b h1 h2
  have h2R : ((⌈|K|⌉₊ : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast h2
  have hbR : (1 : ℝ) ≤ b := by linarith [Nat.cast_nonneg (α := ℝ) ⌈|K|⌉₊]
  have hKb : K ≤ b := by linarith [Nat.le_ceil |K|, le_abs_self K]
  have hbn : (0 : ℝ) ≤ (b : ℝ) ^ n := by positivity
  have e : (b : ℝ) ^ (n + 1) = (2 : ℝ) ^ (Real.logb 2 b * ((n + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
      Real.rpow_natCast]
  calc K * (b : ℝ) ^ n ≤ b * (b : ℝ) ^ n := mul_le_mul_of_nonneg_right hKb hbn
    _ = (b : ℝ) ^ (n + 1) := by ring
    _ = (2 : ℝ) ^ (Real.logb 2 b * ((n + 1 : ℕ) : ℝ)) := e
    _ ≤ (2 : ℝ) ^ ((b : ℝ) ^ ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith)

/-- The absorbing inequality: `N + 4 + b ≤ c N x` eventually, where
`N = 2^b / 2^(b^ε)` and `x = 2^(b^ε/4)`. -/
theorem d5n_eventually_E (ε c : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, (2 : ℝ) ^ b / (2 : ℝ) ^ ((b : ℝ) ^ ε) + 4 + b
      ≤ c * ((2 : ℝ) ^ b / (2 : ℝ) ^ ((b : ℝ) ^ ε)) * (2 : ℝ) ^ ((b : ℝ) ^ ε / 4) := by
  filter_upwards [d5n_eventually_poly_le_x ε hε (10 / c) 1, eventually_ge_atTop 1] with b h1 hb1
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc] at h1
  have hX : (0 : ℝ) < (2 : ℝ) ^ ((b : ℝ) ^ ε) := by positivity
  have hXM : (2 : ℝ) ^ ((b : ℝ) ^ ε) ≤ (2 : ℝ) ^ b := by
    rw [← Real.rpow_natCast 2 b]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := Real.rpow_le_rpow_of_exponent_le hbR hε1.le
    rwa [Real.rpow_one] at this
  have hN : 1 ≤ (2 : ℝ) ^ b / (2 : ℝ) ^ ((b : ℝ) ^ ε) := (one_le_div hX).2 hXM
  generalize (2 : ℝ) ^ b / (2 : ℝ) ^ ((b : ℝ) ^ ε) = N at hN ⊢
  generalize (2 : ℝ) ^ ((b : ℝ) ^ ε / 4) = x at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ N),
    mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 hbR)]

/-- `K b x ≤ 2 ^ ⌊b/8⌋` eventually, where `x = 2^(b^ε/4)`. -/
theorem d5n_eventually_sqrt (ε : ℝ) (hε1 : ε < 1) (K : ℝ) :
    ∀ᶠ b : ℕ in atTop, K * b * (2 : ℝ) ^ ((b : ℝ) ^ ε / 4) ≤ (2 : ℝ) ^ (b / 8) := by
  have h4 := ((tendsto_rpow_atTop (by linarith : 0 < 1 - ε)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4
  filter_upwards [d4n_eventually_pow_le (1 / 16) (by norm_num) (2 * K) 1, h4,
    eventually_ge_atTop 1] with b h1 h2 hb1
  have h2' : (4 : ℝ) ≤ (b : ℝ) ^ (1 - ε) := h2
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hb0 : (0 : ℝ) < b := by linarith
  have hsplit : (b : ℝ) ^ ε * (b : ℝ) ^ (1 - ε) = b := by
    rw [← Real.rpow_add hb0]
    have : ε + (1 - ε) = 1 := by ring
    rw [this, Real.rpow_one]
  have hpε : (0 : ℝ) ≤ (b : ℝ) ^ ε := by positivity
  have hε4 : (b : ℝ) ^ ε / 4 ≤ (b : ℝ) / 16 := by
    nlinarith [mul_le_mul_of_nonneg_left h2' hpε]
  have hx : (2 : ℝ) ^ ((b : ℝ) ^ ε / 4) ≤ (2 : ℝ) ^ ((b : ℝ) / 16) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hε4
  have hA : ((2 : ℝ) ^ b) ^ ((1 : ℝ) / 16) = (2 : ℝ) ^ ((b : ℝ) / 16) := by
    rw [← Real.rpow_natCast 2 b, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [pow_one, hA] at h1
  have hx0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) ^ ε / 4) := by positivity
  have e8 : (2 : ℝ) ^ ((b : ℝ) / 8 - 1)
      = (2 : ℝ) ^ ((b : ℝ) / 16) / 2 * (2 : ℝ) ^ ((b : ℝ) / 16) := by
    rw [Real.rpow_sub two_pos, Real.rpow_one, show (b : ℝ) / 8 = b / 16 + b / 16 by ring,
      Real.rpow_add two_pos]
    ring
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (2 : ℝ) ^ ((b : ℝ) / 16) := ⟨_, rfl⟩
  rw [← hAdef] at h1 hx e8
  have hA0 : 0 < A := by
    rw [hAdef]
    positivity
  have hdiv : (b : ℝ) / 8 - 1 ≤ ((b / 8 : ℕ) : ℝ) := by
    have h8 : b ≤ 8 * (b / 8) + 7 := by omega
    have h8R : (b : ℝ) ≤ 8 * ((b / 8 : ℕ) : ℝ) + 7 := by exact_mod_cast h8
    linarith
  calc K * b * (2 : ℝ) ^ ((b : ℝ) ^ ε / 4) ≤ A / 2 * (2 : ℝ) ^ ((b : ℝ) ^ ε / 4) :=
        mul_le_mul_of_nonneg_right (by linarith) hx0
    _ ≤ A / 2 * A := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = (2 : ℝ) ^ ((b : ℝ) / 8 - 1) := e8.symm
    _ ≤ (2 : ℝ) ^ ((b / 8 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
    _ = (2 : ℝ) ^ (b / 8) := Real.rpow_natCast _ _

/-- The constants `lam` and `c₁`. -/
theorem d5n_consts (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ lam c₁ : ℝ, 1 < lam ∧ 0 < c₁ ∧ c₁ < 1 ∧
      Real.exp (-lam) = η * Real.log 2 / 16 ∧ lam * c₁ = η * Real.log 2 / 16 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hprod : η * Real.log 2 < 1 := by nlinarith
  have hprod0 : 0 < η * Real.log 2 := by positivity
  have hA0 : 0 < 16 / (η * Real.log 2) := by positivity
  have hA : Real.exp 1 < 16 / (η * Real.log 2) := by
    rw [lt_div_iff₀ hprod0]
    have := Real.exp_one_lt_d9
    nlinarith [mul_pos (Real.exp_pos 1) (sub_pos.2 hprod)]
  have hlog : 1 < Real.log (16 / (η * Real.log 2)) := (Real.lt_log_iff_exp_lt hA0).2 hA
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (16 / (η * Real.log 2)) := ⟨_, rfl⟩
  rw [← hL] at hlog
  have hLne : L ≠ 0 := by linarith
  refine ⟨L, η * Real.log 2 / (16 * L), hlog, div_pos hprod0 (by linarith), ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by linarith)]
    linarith
  · rw [hL, Real.exp_neg, Real.exp_log hA0, inv_div]
  · field_simp

/-- The constant `cρ = -log ((3 + e⁻¹) / 4)`. -/
theorem d5n_rho : ∃ cρ : ℝ, 0 < cρ ∧ cρ ≤ 1 ∧
    ∀ t : ℕ, ((3 + Real.exp (-1)) / 4) ^ t = Real.exp (-(cρ * t)) := by
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have he1 : Real.exp (-1) < 1 := by
    have h := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at h
  have hρ0 : 0 < (3 + Real.exp (-1)) / 4 := by positivity
  have hρ1 : (3 + Real.exp (-1)) / 4 < 1 := by linarith
  refine ⟨-Real.log ((3 + Real.exp (-1)) / 4), by linarith [Real.log_neg hρ0 hρ1], ?_, ?_⟩
  · have : Real.log (Real.exp (-1)) ≤ Real.log ((3 + Real.exp (-1)) / 4) :=
      Real.log_le_log he0 (by linarith)
    rw [Real.log_exp] at this
    linarith
  · intro t
    rw [show -(-Real.log ((3 + Real.exp (-1)) / 4) * (t : ℝ))
        = (t : ℝ) * Real.log ((3 + Real.exp (-1)) / 4) by ring,
      Real.exp_nat_mul, Real.exp_log hρ0]

/-- `(1 + e⁻¹) / 2 ≤ e^(-5/16)`. -/
theorem d5n_flag : (1 + Real.exp (-1)) / 2 ≤ Real.exp (-5 / 16) := by
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have h37 : Real.exp (-1) ≤ 37 / 100 := by
    nlinarith [mul_nonneg he0.le (sub_nonneg.2 (show (2.71 : ℝ) ≤ Real.exp 1 by linarith))]
  have h36 : (36 : ℝ) / 100 ≤ Real.exp (-1) := by
    nlinarith [mul_nonneg he0.le (sub_nonneg.2 (show Real.exp 1 ≤ (2.72 : ℝ) by linarith))]
  have h5 : Real.exp (-5 / 16) ^ 16 = Real.exp (-1) ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have h16 : ((1 + Real.exp (-1)) / 2) ^ 16 ≤ Real.exp (-5 / 16) ^ 16 := by
    rw [h5]
    calc ((1 + Real.exp (-1)) / 2) ^ 16 ≤ ((137 : ℝ) / 200) ^ 16 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 16
      _ ≤ ((36 : ℝ) / 100) ^ 5 := by norm_num
      _ ≤ Real.exp (-1) ^ 5 := pow_le_pow_left₀ (by norm_num) h36 5
  exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num)).1 h16

theorem d5n_exp_three : Real.exp (-3) ≤ 1 / 8 := by
  have h1 := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    rw [h3]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h8

theorem d5n_final (E1 E2 μ δ γ E7 N : ℝ)
    (h1 : E1 ≤ Real.exp (-(N + 3))) (h2 : E2 ≤ Real.exp (-(N + 3)))
    (h3 : N + 3 ≤ μ / 8) (hμ : 0 ≤ μ) (h5 : N + 3 ≤ δ * μ / 16)
    (h6 : N + 3 ≤ γ ^ 2 * μ / 32) (h7 : E7 ≤ -(N + 3)) :
    E1 + E2 + Real.exp (-μ / 8) + Real.exp (-μ) + Real.exp (-(δ * μ) / 16)
      + 2 * Real.exp (-(γ ^ 2 * μ) / 32) + Real.exp E7 ≤ Real.exp (-N) := by
  have e3 : Real.exp (-μ / 8) ≤ Real.exp (-(N + 3)) := Real.exp_le_exp.2 (by linarith)
  have e4 : Real.exp (-μ) ≤ Real.exp (-(N + 3)) := Real.exp_le_exp.2 (by linarith)
  have e5 : Real.exp (-(δ * μ) / 16) ≤ Real.exp (-(N + 3)) := Real.exp_le_exp.2 (by linarith)
  have e6 : Real.exp (-(γ ^ 2 * μ) / 32) ≤ Real.exp (-(N + 3)) :=
    Real.exp_le_exp.2 (by linarith)
  have e7 : Real.exp E7 ≤ Real.exp (-(N + 3)) := Real.exp_le_exp.2 h7
  have hs : Real.exp (-(N + 3)) = Real.exp (-N) * Real.exp (-3) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h := d5n_exp_three
  have hN : 0 < Real.exp (-N) := Real.exp_pos _
  rw [hs] at h1 h2 e3 e4 e5 e6 e7
  nlinarith [mul_le_mul_of_nonneg_left h hN.le]

theorem d5n_term1 (medW W0b tR ζ M ε δ c₀ cρ N x bR : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hcρ0 : 0 < cρ) (hcρ : cρ ≤ 1) (hM : 0 ≤ M) (hb : 0 ≤ bR)
    (hζ : ζ ≤ cρ * δ * c₀ * ε / 7168)
    (hmed : medW ≤ 6 * ζ * M / ε) (hW0 : W0b ≤ ζ * M)
    (ht : δ * c₀ * M / 512 - 1 ≤ tR)
    (hE : N + 4 + bR ≤ cρ * δ * c₀ / 1024 * N * x) (hNx : N * x ≤ M) :
    medW + W0b - cρ * tR ≤ -(N + 3) := by
  have hk : 0 < cρ * δ * c₀ := by positivity
  have hζM := mul_le_mul_of_nonneg_right hζ hM
  have h1 : 6 * ζ * M / ε ≤ 6 * (cρ * δ * c₀) * M / 7168 := by
    rw [div_le_iff₀ hε]
    nlinarith [hζM]
  have h2 : ζ * M ≤ (cρ * δ * c₀) * M / 7168 := by
    nlinarith [hζM, mul_nonneg (sub_nonneg.2 hε1.le) (mul_nonneg hk.le hM)]
  have h3 : cρ * (δ * c₀ * M / 512 - 1) ≤ cρ * tR := mul_le_mul_of_nonneg_left ht hcρ0.le
  have h4 : (cρ * δ * c₀) * (N * x) ≤ (cρ * δ * c₀) * M :=
    mul_le_mul_of_nonneg_left hNx hk.le
  nlinarith [h1, h2, h3, h4, hmed, hW0, hE, hb, hcρ]

theorem d5n_term2 (B b v nd : ℕ) (δ N : ℝ) (hv : (v : ℝ) ≤ (b : ℝ) / 4)
    (hnd : δ * B / 64 - 1 ≤ nd) (hb : 3072 ≤ δ * b) (hN : N + 3 + (b : ℝ) / 16 ≤ 2 * B) :
    (2 : ℝ) ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd
      ≤ Real.exp (-(N + 3)) := by
  have hρ0 : 0 ≤ (1 + Real.exp (-1)) / 2 := by positivity
  have hbase : Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b ≤ Real.exp (-((b : ℝ) / 16)) := by
    calc Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b
        ≤ Real.exp ((b : ℝ) / 4) * Real.exp (-5 / 16) ^ b :=
          mul_le_mul (Real.exp_le_exp.2 hv) (pow_le_pow_left₀ hρ0 d5n_flag b) (by positivity)
            (Real.exp_pos _).le
      _ = Real.exp (-((b : ℝ) / 16)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring
  have hpow : (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd
      ≤ Real.exp ((nd : ℝ) * -((b : ℝ) / 16)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hbase nd
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2B : (2 : ℝ) ^ B ≤ Real.exp B := by
    calc (2 : ℝ) ^ B ≤ (Real.exp 1) ^ B := pow_le_pow_left₀ (by norm_num) h2e B
      _ = Real.exp B := by rw [← Real.exp_nat_mul, mul_one]
  calc (2 : ℝ) ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd
      ≤ Real.exp B * Real.exp ((nd : ℝ) * -((b : ℝ) / 16)) :=
        mul_le_mul h2B hpow (by positivity) (Real.exp_pos _).le
    _ = Real.exp (B + (nd : ℝ) * -((b : ℝ) / 16)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(N + 3)) := by
        apply Real.exp_le_exp.2
        have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
        nlinarith [mul_le_mul_of_nonneg_right hnd hb0, mul_le_mul_of_nonneg_right hb hB0]

theorem d5n_budget (M μ bR lo2 Whi Q Q2 medO η κ : ℝ) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hT : μ * bR ^ 3 ≤ κ * M) (hloT : lo2 * (μ * bR ^ 3) ≤ κ * M)
    (hmedO : medO * Q ≤ η * Real.log 2 / 8 * M) (hW : Whi ≤ κ * M)
    (hQ2 : Q2 ≤ κ * M) (hμb : μ * bR ≤ κ * M) (hQ : 0 ≤ Q)
    (hκ : κ * (7 * Real.log 2 + 3 * Q + 1) = η * Real.log 2 / 2) :
    3 * μ * bR ^ 3 * Real.log 2 + (lo2 * (3 * μ * bR ^ 3) + medO) * Q + Whi * Real.log 2
      + (1 - η) * M * Real.log 2 + Q2 + 3 * μ * bR * Real.log 2
      ≤ M * Real.log 2 * (1 - η / 4) := by
  have hl2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have h1 := mul_le_mul_of_nonneg_right hT hl2
  have h3 := mul_le_mul_of_nonneg_right hloT hQ
  have h4 := mul_le_mul_of_nonneg_right hW hl2
  have h5 := mul_le_mul_of_nonneg_right hμb hl2
  have hk : κ * M * (7 * Real.log 2 + 3 * Q + 1) = η * Real.log 2 / 2 * M := by
    rw [mul_right_comm, hκ]
  have h6 : 0 ≤ η * Real.log 2 * M := mul_nonneg (mul_nonneg hη hl2) hM
  nlinarith [h1, h3, h4, h5, hk, h6]

theorem d5n_sq (l : ℝ) (h : 1 ≤ l) : (1 + l) ^ 2 ≤ 4 * l ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)]

set_option maxHeartbeats 1600000 in
/-- **Numerics of the depth-five bound.** -/
theorem depth5_numerics (ε η c₀ C₀ : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (q : ℕ) (_hq : 2 ≤ q) :
    ∃ ζ > (0 : ℝ), ∃ lam m δ γ β Γ : ℝ, 0 < lam ∧ 0 < m ∧ m ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ γ ∧
      0 < β ∧ β < 1 ∧
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ, c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
    ∀ a Jn u v t nd : ℕ, a = Nat.clog 2 b → Jn = Nat.log 8 ⌊(b : ℝ) ^ ε / (80 * a)⌋₊ + 1 →
      u = b / 8 → v = b / 4 → nd = ⌊δ * B / 64⌋₊ →
      t = ⌊δ * B * ((v + 1 - u : ℕ) : ℝ) / 64⌋₊ →
    ∀ D : ℝ, D = 2 ^ b * Real.log 2 * (1 - η / 4) →
      1 ≤ b ∧ 0 < B ∧ 1 ≤ u ∧ u ≤ v ∧ 0 ≤ D ∧
      (nd : ℝ) + (t : ℝ) / ((v + 1 - u : ℕ) : ℝ) ≤ δ * B / 32 ∧
      ∀ j ∈ Finset.range Jn, ∀ W W0 medW medO : ℕ,
        (W : ℝ) ≤ ζ * 2 ^ b * Real.logb 2 b → W0 ≤ W → (medW + medO) * Jn ≤ W →
        ∀ r lo hi : ℕ, r = 20 * a * 8 ^ j → lo = 2 ^ (r / 3) → hi = 2 ^ (r + 4 * a) →
          13 * γ + δ + 5 * Real.sqrt (2 ^ b / ((B : ℝ) / 2 ^ r / 4 * 2 ^ u)) ≤ Γ ∧
          D ≤ 2 ^ b * (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)) ∧
          4 ≤ lam * m * 2 ^ b / (3 * ((B : ℝ) / 2 ^ r)) ∧
          3 * ((B : ℝ) / 2 ^ r) * b ^ 3 * Real.log 2
            + ((1 + (lo : ℝ)) ^ 2 * (3 * ((B : ℝ) / 2 ^ r) * b ^ 3) + (medO : ℝ))
                * Real.log ((max 4 q : ℕ) : ℝ)
            + (W : ℝ) / hi * Real.log 2 + (1 - η) * 2 ^ b * Real.log 2 + Real.log (q + 2)
            + 3 * ((B : ℝ) / 2 ^ r) * b * Real.log 2 ≤ D ∧
          Real.exp ((medW : ℝ) + (W0 : ℝ) / (b : ℝ) ^ 2) * ((3 + Real.exp (-1)) / 4) ^ t
            + 2 ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd
            + Real.exp (-((B : ℝ) / 2 ^ r) / 8) + Real.exp (-((B : ℝ) / 2 ^ r))
            + Real.exp (-(δ * ((B : ℝ) / 2 ^ r)) / 16)
            + 2 * Real.exp (-(γ ^ 2 * ((B : ℝ) / 2 ^ r)) / 32)
            + Real.exp ((W : ℝ) / hi * Real.log 2 + (B : ℝ) / 2 ^ r / 4 * Real.log m
                + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m)))
            ≤ Real.exp (-1 * 2 ^ b / (2 : ℝ) ^ ((b : ℝ) ^ ε)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  obtain ⟨lam, c₁, hlam, hc₁, hc₁1, hexp, hlamc⟩ := d5n_consts η hη hη1
  obtain ⟨cρ, hcρ0, hcρ1, hρ⟩ := d5n_rho
  have hlam0 : 0 < lam := by linarith only [hlam]
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = η * Real.log 2 := ⟨_, rfl⟩
  rw [← he₀] at hexp hlamc
  have he₀0 : 0 < e₀ := by
    rw [he₀]
    positivity
  have he₀1 : e₀ < 1 := by
    rw [he₀]
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 1 - c₁ := ⟨_, rfl⟩
  have hm0 : 0 < m := by linarith only [hm, hc₁1]
  have hm1 : m ≤ 1 := by linarith only [hm, hc₁]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / 2 := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = e₀ / 16 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = e₀ / 1000 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = e₀ / 100 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = e₀ / 200 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by linarith only [hγ, he₀0]
  have hδ0 : 0 < δ := by linarith only [hδ, he₀0]
  have hδ1 : δ ≤ 1 := by linarith only [hδ, he₀1]
  have hs0 : 0 < s := by linarith only [hs, he₀0]
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = Real.log ((max 4 q : ℕ) : ℝ) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQdef]
    exact Real.log_pos (Nat.one_lt_cast.2 (lt_of_lt_of_le (by norm_num) (le_max_left 4 q)))
  have hQ2 : 0 ≤ Real.log ((q : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) q])
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = min (min (cρ * δ * c₀ * ε / 7168) (ε * e₀ / (48 * Q)))
      (c₀ * c₁ / 16) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by
    rw [hζ]
    exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hζ1 : ζ ≤ cρ * δ * c₀ * ε / 7168 := by
    rw [hζ]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hζ2 : ζ ≤ ε * e₀ / (48 * Q) := by
    rw [hζ]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hζ3 : ζ ≤ c₀ * c₁ / 16 := by
    rw [hζ]
    exact min_le_right _ _
  obtain ⟨κb, hκb⟩ : ∃ κ : ℝ, κ = e₀ / 2 / (7 * Real.log 2 + 3 * Q + 1) := ⟨_, rfl⟩
  have hden : 0 < 7 * Real.log 2 + 3 * Q + 1 := by linarith only [hl2, hQ0]
  have hκb0 : 0 < κb := by
    rw [hκb]
    exact div_pos (by positivity) hden
  have hκbeq : κb * (7 * Real.log 2 + 3 * Q + 1) = e₀ / 2 := by
    rw [hκb]
    exact div_mul_cancel₀ _ hden.ne'
  have hκ30 : 0 < c₁ * lam * m / (288 * (1 + 2 / (lam * m))) := by positivity
  have hκ40 : 0 < lam * m / 12 := by positivity
  have hk1 : 0 ≤ 4 * C₀ / κb := by positivity
  have hk2 : 0 ≤ ζ / κb := by positivity
  have hk3 : 0 ≤ Real.log ((q : ℝ) + 2) / κb := div_nonneg hQ2 hκb0.le
  have hk4 : 0 ≤ C₀ / (lam * m / 12) := by positivity
  have hk5 : 0 ≤ C₀ / (c₁ * lam * m / (288 * (1 + 2 / (lam * m)))) := by positivity
  have hk6 : 0 ≤ 3072 / δ := by positivity
  have ev := (eventually_ge_atTop 8).and <|
    (d5n_eventually_poly_le_x ε hε 1 1).and <|
    (d5n_eventually_logb_le_rpow (ε / 2) (by positivity) 160).and <|
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (4 * C₀ / κb + ζ / κb + Real.log ((q : ℝ) + 2) / κb + C₀ / (lam * m / 12)
        + C₀ / (c₁ * lam * m / (288 * (1 + 2 / (lam * m)))) + 3072 / δ)).and <|
    (d5n_eventually_E ε (cρ * δ * c₀ / 1024) hε hε1 (by positivity)).and <|
    (d5n_eventually_E ε c₀ hε hε1 hc₀).and <|
    (d5n_eventually_E ε (c₀ / 8) hε hε1 (by positivity)).and <|
    (d5n_eventually_E ε (δ * c₀ / 16) hε hε1 (by positivity)).and <|
    (d5n_eventually_E ε (γ ^ 2 * c₀ / 32) hε hε1 (by positivity)).and <|
    (d5n_eventually_E ε (c₁ * c₀ / 8) hε hε1 (by positivity)).and
    (d5n_eventually_sqrt ε hε1 (4 / (s ^ 2 * c₀)))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 ev
  refine ⟨ζ, hζ0, lam, m, δ, γ, β, Γ, hlam0, hm0, hm1, hδ0, hδ1, hγ0.le, ?_, ?_, b₀, ?_⟩
  · rw [hβ]
    norm_num
  · rw [hβ]
    norm_num
  intro b hb B hB1 hB2 a Jn u v t nd ha hJn hu hv hnd ht D hD
  obtain ⟨h8b, hbx, hLp, hK, hE1, hE2, hE3, hE4, hE5, hE6, hE7⟩ := hb₀ b hb
  have hK1 : 4 * C₀ / κb ≤ b := by linarith only [hK, hk1, hk2, hk3, hk4, hk5, hk6]
  have hK2 : ζ / κb ≤ b := by linarith only [hK, hk1, hk2, hk3, hk4, hk5, hk6]
  have hK3 : Real.log ((q : ℝ) + 2) / κb ≤ b := by
    linarith only [hK, hk1, hk2, hk3, hk4, hk5, hk6]
  have hK4 : C₀ / (lam * m / 12) ≤ b := by linarith only [hK, hk1, hk2, hk3, hk4, hk5, hk6]
  have hK5 : C₀ / (c₁ * lam * m / (288 * (1 + 2 / (lam * m)))) ≤ b := by
    linarith only [hK, hk1, hk2, hk3, hk4, hk5, hk6]
  have hK6 : 3072 / δ ≤ b := by linarith only [hK, hk1, hk2, hk3, hk4, hk5, hk6]
  clear hK hb₀ ev
  rw [one_mul, pow_one] at hbx
  rw [← hu] at hE7
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ ((b : ℝ) ^ ε / 4) := ⟨_, rfl⟩
  rw [← hxdef] at hbx hE1 hE2 hE3 hE4 hE5 hE6 hE7
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (2 : ℝ) ^ ((b : ℝ) ^ ε) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ b := ⟨_, rfl⟩
  rw [← hMdef, ← hXdef] at hE1 hE2 hE3 hE4 hE5 hE6
  rw [← hMdef] at hB1 hB2 hD
  rw [← hMdef, ← hXdef, ← hQdef]
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = M / X := ⟨_, rfl⟩
  rw [← hNdef] at hE1 hE2 hE3 hE4 hE5 hE6
  -- basic facts
  have h2b : 2 ≤ b := by omega
  have hbR8 : (8 : ℝ) ≤ b := by exact_mod_cast h8b
  have hbpos : (0 : ℝ) < b := by linarith only [hbR8]
  have hb1 : (1 : ℝ) ≤ b := by linarith only [hbR8]
  have hM : 0 < M := by
    rw [hMdef]
    positivity
  have hbM : (b : ℝ) ≤ M := by
    rw [hMdef]
    exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  have hX0 : 0 < X := by
    rw [hXdef]
    positivity
  have hx4 : x ^ 4 = X := by
    rw [hxdef, hXdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hNx4 : N * x ^ 4 = M := by
    rw [hNdef, hx4]
    exact div_mul_cancel₀ _ hX0.ne'
  have hN0 : 0 < N := by
    rw [hNdef]
    positivity
  have hx1 : 1 ≤ x := by linarith only [hbx, hb1]
  have hNx : N * x ≤ M := by
    rw [← hNx4]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hx1 (by norm_num)) hN0.le
  have hgoal : -1 * M / X = -N := by
    rw [hNdef]
    ring
  rw [hgoal]
  -- a and the logarithm
  obtain ⟨ha1, hL1, ha2, ha0⟩ := d4n_clog b h2b
  rw [← ha] at ha1 ha2 ha0
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have haR0 : (0 : ℝ) < a := by linarith only [haR]
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.logb 2 b := ⟨_, rfl⟩
  rw [← hLdef] at hL1 ha2 hLp
  rw [← hLdef]
  have hLpos : 0 < L := by linarith only [hL1]
  have hLlog : Real.log b = L * Real.log 2 := by
    rw [hLdef, ← Real.log_div_log, div_mul_cancel₀ _ hl2.ne']
  have hLb : L ≤ b := by
    have h1 : Real.log b ≤ Real.log M := Real.log_le_log hbpos hbM
    rw [hMdef, Real.log_pow, hLlog] at h1
    exact le_of_mul_le_mul_right h1 hl2
  -- Jn
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = (b : ℝ) ^ (ε / 2) := ⟨_, rfl⟩
  rw [← hpdef] at hLp
  have hpp : p * p = (b : ℝ) ^ ε := by
    rw [hpdef, ← Real.rpow_add hbpos]
    congr 1
    ring
  have hp1 : 1 ≤ p := by linarith only [hLp, hL1]
  have hp0 : 0 < p := by linarith only [hp1]
  have hy0 : 0 ≤ (b : ℝ) ^ ε / (80 * a) := by positivity
  have hpy : p ≤ (b : ℝ) ^ ε / (80 * a) := by
    rw [le_div_iff₀ (by positivity), ← hpp]
    exact mul_le_mul_of_nonneg_left (by linarith only [hLp, ha2]) hp0.le
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ, F = ⌊(b : ℝ) ^ ε / (80 * a)⌋₊ := ⟨_, rfl⟩
  rw [← hFdef] at hJn
  have hFle : (F : ℝ) ≤ (b : ℝ) ^ ε / (80 * a) := by
    rw [hFdef]
    exact Nat.floor_le hy0
  have hFgt : (b : ℝ) ^ ε / (80 * a) < F + 1 := by
    rw [hFdef]
    exact Nat.lt_floor_add_one _
  have hF0 : F ≠ 0 := by
    have : 0 < F := by
      rw [hFdef]
      exact Nat.floor_pos.2 (hp1.trans hpy)
    omega
  have hJF : F < 8 ^ Jn := by
    rw [hJn]
    exact Nat.lt_pow_succ_log_self (by norm_num) F
  have hJgt : p < (8 : ℝ) ^ Jn := by
    have h1 : ((F + 1 : ℕ) : ℝ) ≤ ((8 ^ Jn : ℕ) : ℝ) := Nat.cast_le.2 hJF
    push_cast at h1
    linarith only [h1, hFgt, hpy]
  have hJlow : ε * L / 6 ≤ Jn := by
    have h1 := Real.log_lt_log hp0 hJgt
    rw [Real.log_pow, hpdef, Real.log_rpow hbpos, hLlog,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h1
    push_cast at h1
    have h2 : (ε / 2 * L) * Real.log 2 < (3 * Jn) * Real.log 2 := by linarith only [h1]
    have h3 := lt_of_mul_lt_mul_right h2 hl2.le
    linarith only [h3]
  -- u, v
  have hu1 : 1 ≤ u := by omega
  have huv : u ≤ v := by omega
  obtain ⟨w, hwdef⟩ : ∃ w : ℕ, w = v + 1 - u := ⟨_, rfl⟩
  rw [← hwdef] at ht
  rw [← hwdef]
  have hwb : b ≤ 8 * w := by omega
  have hwR : (b : ℝ) / 8 ≤ w := by
    have : (b : ℝ) ≤ 8 * (w : ℝ) := by exact_mod_cast hwb
    linarith only [this]
  have hw0 : (0 : ℝ) < w := by linarith only [hwR, hbpos]
  have hvR : (v : ℝ) ≤ (b : ℝ) / 4 := by
    have h4 : 4 * v ≤ b := by omega
    have : 4 * (v : ℝ) ≤ b := by exact_mod_cast h4
    linarith only [this]
  -- B, nd, t
  have hB0R : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB1
  have hB0 : 0 < B := by exact_mod_cast hB0R
  have hndle : (nd : ℝ) ≤ δ * B / 64 := by
    rw [hnd]
    exact Nat.floor_le (by positivity)
  have hndgt : δ * B / 64 < nd + 1 := by
    rw [hnd]
    exact Nat.lt_floor_add_one _
  have htle : (t : ℝ) ≤ δ * B * w / 64 := by
    rw [ht]
    exact Nat.floor_le (by positivity)
  have htgt : δ * B * w / 64 < t + 1 := by
    rw [ht]
    exact Nat.lt_floor_add_one _
  have hfl : (nd : ℝ) + (t : ℝ) / (w : ℝ) ≤ δ * B / 32 := by
    have h1 : (t : ℝ) / w ≤ δ * B / 64 := by
      rw [div_le_iff₀ hw0]
      linarith only [htle]
    linarith only [h1, hndle]
  have htlow : δ * c₀ * M / 512 - 1 ≤ t := by
    have h1 : c₀ * M / b * ((b : ℝ) / 8) ≤ B * w :=
      mul_le_mul hB1 hwR (by positivity) hB0R.le
    have e : c₀ * M / b * ((b : ℝ) / 8) = c₀ * M / 8 := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left h1 hδ0.le
    rw [e] at h2
    linarith only [h2, htgt]
  -- D
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (mul_nonneg hM.le hl2.le) (by linarith only [hη1])
  have hDle : D ≤ M * (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β)
      - lam * (1 - m)) := by
    have h1 : Real.exp (-2 * lam * (1 - β)) = e₀ / 16 := by
      rw [hβ, show -2 * lam * (1 - 1 / 2) = -lam by ring, hexp]
    have h2 : Γ / β = e₀ / 8 := by
      rw [hΓ, hβ]
      ring
    have h3 : lam * (1 - m) = e₀ / 16 := by
      rw [hm, ← hlamc]
      ring
    rw [hD, h1, h2, h3, he₀]
    apply le_of_eq
    ring
  refine ⟨by omega, hB0, hu1, huv, hD0, hfl, ?_⟩
  intro j hj W W0 medW medO hW hW0 hmed r lo hi hr hlo hhi
  rw [Finset.mem_range] at hj
  have h8j : 1 ≤ 8 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hr20 : 20 * a ≤ r := by
    rw [hr]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hjF : 8 ^ j ≤ F := by
    have h1 : j ≤ Nat.log 8 F := by omega
    exact (Nat.pow_le_pow_right (by norm_num) h1).trans (Nat.pow_log_le_self 8 hF0)
  have hjR : (8 : ℝ) ^ j ≤ (b : ℝ) ^ ε / (80 * a) := by
    have : ((8 ^ j : ℕ) : ℝ) ≤ F := Nat.cast_le.2 hjF
    push_cast at this
    linarith only [this, hFle]
  have hrle : (r : ℝ) ≤ (b : ℝ) ^ ε / 4 := by
    have e : 20 * (a : ℝ) * ((b : ℝ) ^ ε / (80 * a)) = (b : ℝ) ^ ε / 4 := by
      field_simp
      ring
    have h : 20 * (a : ℝ) * (8 : ℝ) ^ j ≤ 20 * a * ((b : ℝ) ^ ε / (80 * a)) :=
      mul_le_mul_of_nonneg_left hjR (by positivity)
    rw [hr]
    push_cast
    linarith only [h, e]
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ r := ⟨_, rfl⟩
  rw [← hRdef]
  have hRx : R ≤ x := by
    rw [hRdef, hxdef, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hrle
  have hr4 : 4 * a ≤ r := by omega
  have hA4 : (b : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * a) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ hbpos.le ha1 4
  have hRA : (2 : ℝ) ^ (4 * a) ≤ R := by
    rw [hRdef]
    exact pow_le_pow_right₀ one_le_two hr4
  have hb34 : (b : ℝ) ^ 3 ≤ (b : ℝ) ^ 4 := pow_le_pow_right₀ hb1 (by norm_num)
  have hb24 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 4 := pow_le_pow_right₀ hb1 (by norm_num)
  have hApos : 0 < (2 : ℝ) ^ (4 * a) := by positivity
  have hRpos : 0 < R := lt_of_lt_of_le hApos hRA
  have hR1 : 1 ≤ R := by
    rw [hRdef]
    exact one_le_pow₀ one_le_two
  have hloA : (2 : ℝ) ^ (4 * a) ≤ lo := by
    rw [hlo]
    push_cast
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hlo3 : (lo : ℝ) ^ 3 ≤ R := by
    rw [hlo, hRdef]
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (Nat.div_mul_le_self r 3)
  have hloR : (b : ℝ) ^ 3 ≤ lo := hb34.trans (hA4.trans hloA)
  have hlo1 : (1 : ℝ) ≤ lo := le_trans (one_le_pow₀ hb1) hloR
  have hhiR : (hi : ℝ) = R * (2 : ℝ) ^ (4 * a) := by
    rw [hhi, hRdef]
    push_cast
    rw [pow_add]
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = (B : ℝ) / R := ⟨_, rfl⟩
  rw [← hμdef]
  have hμ0 : 0 < μ := by
    rw [hμdef]
    positivity
  have hμB : μ ≤ B := by
    rw [hμdef]
    exact div_le_self hB0R.le hR1
  have hμC : μ ≤ C₀ * M / b := hμB.trans hB2
  have hμlow2 := (d4n_mu_lower B b R 1 x N M c₀ hB1 hRpos hRx one_pos hx1 hbpos hbx hx1
    hNx4 hc₀ hN0.le).1
  rw [← hμdef] at hμlow2
  have hT : μ * (b : ℝ) ^ 3 ≤ B := by
    rw [hμdef, div_mul_eq_mul_div, div_le_iff₀ hRpos]
    exact mul_le_mul_of_nonneg_left (hb34.trans (hA4.trans hRA)) hB0R.le
  have hlo2 : (1 + (lo : ℝ)) ^ 2 * (μ * (b : ℝ) ^ 3) ≤ 4 * B := by
    have h1 : (1 + (lo : ℝ)) ^ 2 ≤ 4 * (lo : ℝ) ^ 2 := d5n_sq _ hlo1
    have h2 : (lo : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ R := by
      calc (lo : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ (lo : ℝ) ^ 2 * lo :=
            mul_le_mul_of_nonneg_left hloR (by positivity)
        _ = (lo : ℝ) ^ 3 := by ring
        _ ≤ R := hlo3
    have hμb3 : 0 ≤ μ * (b : ℝ) ^ 3 := by positivity
    have e : 4 * (lo : ℝ) ^ 2 * (μ * (b : ℝ) ^ 3)
        = 4 * B * ((lo : ℝ) ^ 2 * (b : ℝ) ^ 3 / R) := by
      rw [hμdef]
      field_simp
    calc (1 + (lo : ℝ)) ^ 2 * (μ * (b : ℝ) ^ 3)
        ≤ 4 * (lo : ℝ) ^ 2 * (μ * (b : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h1 hμb3
      _ = 4 * B * ((lo : ℝ) ^ 2 * (b : ℝ) ^ 3 / R) := e
      _ ≤ 4 * B := mul_le_of_le_one_right (by positivity) ((div_le_one hRpos).2 h2)
  have hμb : μ * b ≤ B :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hb1 (by norm_num)) hμ0.le).trans hT
  -- W / hi
  have hWb : (W : ℝ) ≤ ζ * M * b := hW.trans (mul_le_mul_of_nonneg_left hLb (by positivity))
  have hhi_low : R * (b : ℝ) ^ 2 ≤ hi := by
    rw [hhiR]
    exact mul_le_mul_of_nonneg_left (hb24.trans hA4) hRpos.le
  have hWhi0 : 0 ≤ (W : ℝ) / hi := by positivity
  have hWhi : (W : ℝ) / hi ≤ ζ * (M / (R * b)) := by
    have h1 : (W : ℝ) / hi ≤ (ζ * M * b) / (R * (b : ℝ) ^ 2) :=
      div_le_div₀ (by positivity) hWb (by positivity) hhi_low
    have e : (ζ * M * b) / (R * (b : ℝ) ^ 2) = ζ * (M / (R * b)) := by
      field_simp
    linarith only [h1, e]
  have hMRb : c₀ * (M / (R * b)) ≤ μ := by
    rw [hμdef]
    have e : c₀ * (M / (R * b)) = c₀ * M / b / R := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hB1 hRpos.le
  have hWhiM : (W : ℝ) / hi ≤ ζ * M / b := by
    refine hWhi.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hM.le hbpos (le_mul_of_one_le_left hbpos.le hR1)) hζ0.le
  have hWhiμ : (W : ℝ) / hi ≤ c₁ * μ / 16 := by
    have h1 : ζ * (M / (R * b)) ≤ ζ / c₀ * μ := by
      have h := mul_le_mul_of_nonneg_left hMRb (div_nonneg hζ0.le hc₀.le)
      have e : ζ / c₀ * (c₀ * (M / (R * b))) = ζ * (M / (R * b)) := by
        field_simp
      linarith only [h, e]
    have h2 : ζ / c₀ ≤ c₁ / 16 := by
      rw [div_le_iff₀ hc₀]
      linarith only [hζ3]
    linarith only [hWhi, h1, mul_le_mul_of_nonneg_right h2 hμ0.le]
  -- budget
  have e4 : 4 * C₀ * M / b = 4 * (C₀ * M / b) := by ring
  have hTκ : μ * (b : ℝ) ^ 3 ≤ κb * M :=
    d4n_scale _ (4 * C₀) κb M b hκb0 hbpos hM.le (by linarith only [hT, hB2, e4, hB0R]) hK1
  have hloTκ : (1 + (lo : ℝ)) ^ 2 * (μ * (b : ℝ) ^ 3) ≤ κb * M :=
    d4n_scale _ (4 * C₀) κb M b hκb0 hbpos hM.le (by linarith only [hlo2, hB2, e4]) hK1
  have hμbκ : μ * b ≤ κb * M :=
    d4n_scale _ (4 * C₀) κb M b hκb0 hbpos hM.le (by linarith only [hμb, hB2, e4, hB0R]) hK1
  have hWκ : (W : ℝ) / hi ≤ κb * M :=
    d4n_scale _ ζ κb M b hκb0 hbpos hM.le hWhiM hK2
  have hQ2κ : Real.log ((q : ℝ) + 2) ≤ κb * M := by
    have h := hK3
    rw [div_le_iff₀ hκb0] at h
    linarith only [h, mul_le_mul_of_nonneg_right hbM hκb0.le]
  have hmedR : ((medW : ℝ) + medO) * Jn ≤ W := by exact_mod_cast hmed
  have hmedW0 : (0 : ℝ) ≤ medW := Nat.cast_nonneg _
  have hmedO0 : (0 : ℝ) ≤ medO := Nat.cast_nonneg _
  have hsum : (medW : ℝ) + medO ≤ 6 * ζ * M / ε := by
    rw [le_div_iff₀ hε]
    have h1 : ((medW : ℝ) + medO) * (ε * L / 6) ≤ ζ * M * L :=
      (mul_le_mul_of_nonneg_left hJlow (by linarith only [hmedW0, hmedO0])).trans
        (hmedR.trans hW)
    have h2 : (((medW : ℝ) + medO) * ε / 6) * L ≤ (ζ * M) * L := by linarith only [h1]
    have h3 := le_of_mul_le_mul_right h2 hLpos
    linarith only [h3]
  have hmed' : (medW : ℝ) ≤ 6 * ζ * M / ε := by linarith only [hsum, hmedO0]
  have hmedOQ : (medO : ℝ) * Q ≤ e₀ / 8 * M := by
    have a0 : (medO : ℝ) ≤ 6 * ζ * M / ε := by linarith only [hsum, hmedW0]
    have a1 : (medO : ℝ) * ε ≤ 6 * ζ * M := (le_div_iff₀ hε).1 a0
    have a2 : ζ * (48 * Q) ≤ ε * e₀ := (le_div_iff₀ (by positivity)).1 hζ2
    have a3 : ((medO : ℝ) * Q) * ε ≤ (e₀ / 8 * M) * ε := by
      linarith only [mul_le_mul_of_nonneg_right a1 hQ0.le,
        mul_le_mul_of_nonneg_right a2 hM.le]
    exact le_of_mul_le_mul_right a3 hε
  have budget := d5n_budget M μ b ((1 + (lo : ℝ)) ^ 2) ((W : ℝ) / hi) Q
    (Real.log ((q : ℝ) + 2)) medO η κb hM.le hη.le hTκ hloTκ
    (by rw [← he₀]; exact hmedOQ) hWκ hQ2κ hμbκ hQ0.le (by rw [← he₀]; exact hκbeq)
  have hθ := d4n_theta lam m M μ hμ0
    (d4n_scale μ C₀ (lam * m / 12) M b hκ40 hbpos hM.le hμC hK4)
  -- square root
  have hsq : 13 * γ + δ + 5 * Real.sqrt (M / (μ / 4 * (2 : ℝ) ^ u)) ≤ Γ := by
    obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = (2 : ℝ) ^ u := ⟨_, rfl⟩
    rw [← hUdef] at hE7 ⊢
    have hU0 : 0 < U := by
      rw [hUdef]
      positivity
    have k1 : 4 * (b : ℝ) * R ≤ s ^ 2 * c₀ * U := by
      have h1 : 4 / (s ^ 2 * c₀) * b * R ≤ U :=
        (mul_le_mul_of_nonneg_left hRx (by positivity)).trans hE7
      have e : 4 / (s ^ 2 * c₀) * b * R * (s ^ 2 * c₀) = 4 * b * R := by
        field_simp
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ s ^ 2 * c₀)
      linarith only [h2, e]
    have k2 : c₀ * M ≤ B * b := (div_le_iff₀ hbpos).1 hB1
    have k3 : (4 * R * M) * c₀ ≤ (s ^ 2 * B * U) * c₀ := by
      linarith only [mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 4 * R),
        mul_le_mul_of_nonneg_left k1 hB0R.le]
    have k4 : 4 * R * M ≤ s ^ 2 * B * U := le_of_mul_le_mul_right k3 hc₀
    have hz : M / (μ / 4 * U) ≤ s ^ 2 := by
      rw [div_le_iff₀ (by positivity), hμdef]
      have e : s ^ 2 * ((B : ℝ) / R / 4 * U) = s ^ 2 * B * U / (4 * R) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      linarith only [k4]
    have hsqrt : Real.sqrt (M / (μ / 4 * U)) ≤ s := Real.sqrt_le_iff.2 ⟨hs0.le, hz⟩
    rw [hγ, hδ, hΓ]
    rw [hs] at hsqrt
    linarith only [hsqrt, he₀0]
  -- first term
  have hW0R : (W0 : ℝ) ≤ W := by exact_mod_cast hW0
  have hW0b : (W0 : ℝ) / (b : ℝ) ^ 2 ≤ ζ * M := by
    rw [div_le_iff₀ (by positivity)]
    have h : ζ * M * b ≤ ζ * M * (b : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hb1 (by norm_num)) (by positivity)
    linarith only [hW0R.trans hWb, h]
  have hT1 := d5n_term1 medW ((W0 : ℝ) / (b : ℝ) ^ 2) t ζ M ε δ c₀ cρ N x b hε hε1 hδ0 hc₀
    hcρ0 hcρ1 hM.le hbpos.le hζ1 hmed' hW0b htlow hE1 hNx
  have hterm1 : Real.exp ((medW : ℝ) + (W0 : ℝ) / (b : ℝ) ^ 2)
      * ((3 + Real.exp (-1)) / 4) ^ t ≤ Real.exp (-(N + 3)) := by
    rw [hρ t, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hT1])
  -- flag term
  have hμlow : c₀ * N * x ≤ μ := by
    refine le_trans ?_ hμlow2
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hx1 (by norm_num)) (by positivity)
  have hδb : 3072 ≤ δ * b := by
    have h := (div_le_iff₀ hδ0).1 hK6
    linarith only [h]
  have hterm2 := d5n_term2 B b v nd δ N hvR (by linarith only [hndgt]) hδb
    (by linarith only [hE2, hμlow, hμB, hB0R, hbpos])
  -- remaining terms
  have h3 : N + 3 ≤ μ / 8 := by linarith only [hE3, hμlow, hbpos]
  have h5 : N + 3 ≤ δ * μ / 16 := by
    linarith only [hE4, mul_le_mul_of_nonneg_left hμlow hδ0.le, hbpos]
  have h6 : N + 3 ≤ γ ^ 2 * μ / 32 := by
    linarith only [hE5, mul_le_mul_of_nonneg_left hμlow (sq_nonneg γ), hbpos]
  have h7N : (N + 1) + 2 ≤ c₁ * μ / 8 := by
    linarith only [hE6, mul_le_mul_of_nonneg_left hμlow hc₁.le, hbpos]
  have h7 := d4n_term6 ((W : ℝ) / hi) μ m lam M c₁ (N + 1) hm hm0 hlam0 hM hμ0.le hWhi0 hWhiμ
    (d4n_scale μ C₀ (c₁ * lam * m / (288 * (1 + 2 / (lam * m)))) M b hκ30 hbpos hM.le hμC
      hK5) h7N
  refine ⟨hsq, hDle, hθ, ?_, ?_⟩
  · rw [hD]
    exact budget
  · exact d5n_final _ _ μ δ γ _ N hterm1 hterm2 h3 hμ0.le h5 h6 (by linarith only [h7])

end SelectiveLookup
