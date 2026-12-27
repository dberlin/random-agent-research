module

public import Mathlib

/-!
# Numerics for the depth-four bound

Pure real analysis: the choice of the constants of Theorem 1 and the list of
explicit inequalities, valid for all large `b`, that the depth-four argument
consumes.  No circuits appear here.

Constants: `lam = log (4 / (η log 2)) / 2`, `c₁ = η log 2 / (8 lam)`,
`m = 1 - c₁`, `δ = c₁`, `ζ = cρ c₁ ε² c₀ / 10^6` with
`cρ = -log ((1 + e⁻¹) / 2)`.
-/

@[expose] public section

namespace SelectiveLookup

open Filter

/-- A polynomial in `b` is eventually below any positive power of `2 ^ b`. -/
theorem d4n_eventually_pow_le (p : ℝ) (hp : 0 < p) (K : ℝ) (n : ℕ) :
    ∀ᶠ b : ℕ in atTop, K * (b : ℝ) ^ n ≤ ((2 : ℝ) ^ b) ^ p := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := ((isLittleO_pow_exp_pos_mul_atTop n (mul_pos hl2 hp)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (c := 1 / (|K| + 1)) (by positivity)
  filter_upwards [h] with b hb
  have hb' : |(b : ℝ) ^ n| ≤ 1 / (|K| + 1) * |Real.exp (Real.log 2 * p * b)| := hb
  have hbn : (0 : ℝ) ≤ (b : ℝ) ^ n := by positivity
  rw [abs_of_nonneg hbn, abs_of_pos (Real.exp_pos _)] at hb'
  have hexp : ((2 : ℝ) ^ b) ^ p = Real.exp (Real.log 2 * p * b) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
    ring
  rw [hexp]
  have hK : K ≤ |K| + 1 := by linarith [le_abs_self K]
  have hK0 : 0 < |K| + 1 := by positivity
  have h1 : (|K| + 1) * (b : ℝ) ^ n ≤ Real.exp (Real.log 2 * p * b) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hK0] at hb'
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hK hbn]

/-- `logb 2 b` is eventually below any positive multiple of `b`. -/
theorem d4n_eventually_logb_le (K : ℝ) :
    ∀ᶠ b : ℕ in atTop, K * Real.logb 2 b ≤ b := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (c := Real.log 2 / (|K| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with b hb hb1
  have hb' : |Real.log (b : ℝ)| ≤ Real.log 2 / (|K| + 1) * |(b : ℝ)| := hb
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hbR
  rw [abs_of_nonneg hlog, abs_of_nonneg (show (0 : ℝ) ≤ (b : ℝ) by linarith)] at hb'
  have hK : K ≤ |K| + 1 := by linarith [le_abs_self K]
  have hK0 : 0 < |K| + 1 := by positivity
  have h1 : (|K| + 1) * Real.log b ≤ Real.log 2 * b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hK0] at hb'
    linarith
  have h2 : K * Real.log b ≤ Real.log 2 * b := by
    nlinarith [mul_le_mul_of_nonneg_right hK hlog]
  rw [← Real.log_div_log, ← mul_div_assoc, div_le_iff₀ hl2]
  linarith

/-- The absorbing inequality: `N + 3 + b ≤ c N x` eventually, where
`N = (2^b)^(1-ε)` and `x = (2^b)^(ε/4)`. -/
theorem d4n_eventually_E (ε c : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, ((2 : ℝ) ^ b) ^ (1 - ε) + 3 + b
      ≤ c * ((2 : ℝ) ^ b) ^ (1 - ε) * ((2 : ℝ) ^ b) ^ (ε / 4) := by
  filter_upwards [d4n_eventually_pow_le (ε / 4) (by positivity) (3 / c) 0,
    d4n_eventually_pow_le (1 - ε) (by linarith) 1 1, eventually_ge_atTop 3] with b h1 h2 h3
  rw [pow_zero, mul_one, div_le_iff₀ hc] at h1
  rw [one_mul, pow_one] at h2
  have hb : (3 : ℝ) ≤ b := by exact_mod_cast h3
  have hN : 0 ≤ ((2 : ℝ) ^ b) ^ (1 - ε) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hN]

/-- Facts about `a = clog 2 b`. -/
theorem d4n_clog (b : ℕ) (hb : 2 ≤ b) :
    (b : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 b ∧ (1 : ℝ) ≤ Real.logb 2 b ∧
      (Nat.clog 2 b : ℝ) ≤ 2 * Real.logb 2 b ∧ 0 < Nat.clog 2 b := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : (b : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 b := by
    exact_mod_cast Nat.le_pow_clog one_lt_two b
  have h2 : (1 : ℝ) ≤ Real.logb 2 b := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hbR
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hpos : 0 < Nat.clog 2 b := Nat.clog_pos one_lt_two (by omega)
  have h3 : (2 : ℝ) ^ (Nat.clog 2 b - 1) < b := by
    have := Nat.pow_pred_clog_lt_self 2 (x := b) (by omega)
    rw [Nat.pred_eq_sub_one] at this
    exact_mod_cast this
  have h4 : ((Nat.clog 2 b - 1 : ℕ) : ℝ) ≤ Real.logb 2 b := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h3.le
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  rw [Nat.cast_sub hpos] at h4
  refine ⟨h1, h2, ?_, hpos⟩
  push_cast at h4
  linarith

/-- `2 ^ n ≤ (2 ^ b) ^ (ε / 4)` when `n ≤ ε b / 4`. -/
theorem d4n_pow_le_x (n b : ℕ) (ε : ℝ) (h : (n : ℝ) ≤ ε * b / 4) :
    (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ b) ^ (ε / 4) := by
  rw [← Real.rpow_natCast 2 b, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 n]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem d4n_Nx (M ε : ℝ) (hM : 0 < M) : M ^ (1 - ε) * (M ^ (ε / 4)) ^ 4 = M := by
  rw [← Real.rpow_natCast (M ^ (ε / 4)) 4, ← Real.rpow_mul hM.le, ← Real.rpow_add hM]
  have : 1 - ε + ε / 4 * ((4 : ℕ) : ℝ) = 1 := by
    push_cast
    ring
  rw [this, Real.rpow_one]

/-- The constants `lam` and `c₁`. -/
theorem d4n_consts (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ lam c₁ : ℝ, 1 / 2 < lam ∧ 0 < c₁ ∧ c₁ < 1 ∧
      Real.exp (-2 * lam) = η * Real.log 2 / 4 ∧ lam * (2 * c₁) = η * Real.log 2 / 4 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hprod : η * Real.log 2 < 1 := by nlinarith
  have hprod0 : 0 < η * Real.log 2 := by positivity
  have hA0 : 0 < 4 / (η * Real.log 2) := by positivity
  have hA : Real.exp 1 < 4 / (η * Real.log 2) := by
    rw [lt_div_iff₀ hprod0]
    have := Real.exp_one_lt_d9
    nlinarith [mul_pos (Real.exp_pos 1) (sub_pos.2 hprod)]
  have hlog : 1 < Real.log (4 / (η * Real.log 2)) := (Real.lt_log_iff_exp_lt hA0).2 hA
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (4 / (η * Real.log 2)) := ⟨_, rfl⟩
  rw [← hL] at hlog
  have hLne : L ≠ 0 := by linarith
  refine ⟨L / 2, η * Real.log 2 / (8 * (L / 2)), by linarith,
    div_pos hprod0 (by linarith), ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by linarith)]
    linarith
  · have : -2 * (L / 2) = -L := by ring
    rw [this, hL, Real.exp_neg, Real.exp_log hA0, inv_div]
  · field_simp
    norm_num

/-- The constant `cρ = -log ((1 + e⁻¹) / 2)`. -/
theorem d4n_rho : ∃ cρ : ℝ, 0 < cρ ∧ cρ ≤ 1 ∧
    ∀ t : ℕ, ((1 + Real.exp (-1)) / 2) ^ t = Real.exp (-(cρ * t)) := by
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have he1 : Real.exp (-1) < 1 := by
    have h := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at h
  have hρ0 : 0 < (1 + Real.exp (-1)) / 2 := by positivity
  have hρ1 : (1 + Real.exp (-1)) / 2 < 1 := by linarith
  refine ⟨-Real.log ((1 + Real.exp (-1)) / 2), by linarith [Real.log_neg hρ0 hρ1], ?_, ?_⟩
  · have : Real.log (Real.exp (-1)) ≤ Real.log ((1 + Real.exp (-1)) / 2) :=
      Real.log_le_log he0 (by linarith)
    rw [Real.log_exp] at this
    linarith
  · intro t
    rw [show -(-Real.log ((1 + Real.exp (-1)) / 2) * (t : ℝ))
        = (t : ℝ) * Real.log ((1 + Real.exp (-1)) / 2) by ring,
      Real.exp_nat_mul, Real.exp_log hρ0]

theorem d4n_scale (U c κ M b : ℝ) (hκ : 0 < κ) (hb : 0 < b) (hM : 0 ≤ M)
    (hU : U ≤ c * M / b) (hc : c / κ ≤ b) : U ≤ κ * M := by
  rw [div_le_iff₀ hκ] at hc
  refine hU.trans ?_
  rw [div_le_iff₀ hb]
  nlinarith [mul_le_mul_of_nonneg_right hc hM]

theorem d4n_budget (M μ bR lo Whi Q Q2 η κ : ℝ)
    (hT : μ * bR ^ 3 ≤ κ * M) (hloT : lo * (μ * bR ^ 3) ≤ κ * M) (hW : Whi ≤ κ * M)
    (hQ2 : Q2 ≤ κ * M) (hμb : μ * bR ≤ κ * M) (hQ : 0 ≤ Q)
    (hκ : κ * (7 * Real.log 2 + 6 * Q + 1) = η * Real.log 2 / 2) :
    3 * μ * bR ^ 3 * Real.log 2 + (1 + lo) * (3 * μ * bR ^ 3) * Q + Whi * Real.log 2
      + (1 - η) * M * Real.log 2 + Q2 + 3 * μ * bR * Real.log 2
      ≤ M * Real.log 2 * (1 - η / 2) := by
  have hl2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have h1 := mul_le_mul_of_nonneg_right hT hl2
  have h2 := mul_le_mul_of_nonneg_right hT hQ
  have h3 := mul_le_mul_of_nonneg_right hloT hQ
  have h4 := mul_le_mul_of_nonneg_right hW hl2
  have h5 := mul_le_mul_of_nonneg_right hμb hl2
  have hk : κ * M * (7 * Real.log 2 + 6 * Q + 1) = η * Real.log 2 / 2 * M := by
    rw [mul_right_comm, hκ]
  nlinarith [h1, h2, h3, h4, h5, hk]

theorem d4n_theta (lam m M μ : ℝ) (hμ : 0 < μ) (h : μ ≤ lam * m / 12 * M) :
    4 ≤ lam * m * M / (3 * μ) := by
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem d4n_exp_two : Real.exp (-2) ≤ 1 / 6 := by
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h3 : (6 : ℝ) ≤ Real.exp 2 := by
    rw [h2]
    nlinarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h3

theorem d4n_final (E1 μ δ M2 R0 E6 N : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hμ : 0 ≤ μ)
    (h1 : E1 ≤ Real.exp (-(N + 2))) (h2 : N + 2 ≤ δ * μ / 16)
    (h5 : M2 * Real.exp (-(δ ^ 2 * μ) / (128 * R0)) ≤ Real.exp (-(N + 2)))
    (h6 : E6 ≤ -(N + 2)) :
    E1 + Real.exp (-μ / 8) + Real.exp (-μ) + Real.exp (-(δ * μ) / 16)
      + M2 * Real.exp (-(δ ^ 2 * μ) / (128 * R0)) + Real.exp E6 ≤ Real.exp (-N) := by
  have hδμ : δ * μ ≤ μ := by nlinarith
  have hδμ0 : 0 ≤ δ * μ := mul_nonneg hδ0.le hμ
  have e2 : Real.exp (-μ / 8) ≤ Real.exp (-(N + 2)) := Real.exp_le_exp.2 (by linarith)
  have e3 : Real.exp (-μ) ≤ Real.exp (-(N + 2)) := Real.exp_le_exp.2 (by linarith)
  have e4 : Real.exp (-(δ * μ) / 16) ≤ Real.exp (-(N + 2)) := Real.exp_le_exp.2 (by linarith)
  have e6 : Real.exp E6 ≤ Real.exp (-(N + 2)) := Real.exp_le_exp.2 h6
  have hs : Real.exp (-(N + 2)) = Real.exp (-N) * Real.exp (-2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h := d4n_exp_two
  have hN : 0 < Real.exp (-N) := Real.exp_pos _
  rw [hs] at h1 e2 e3 e4 e6 h5
  nlinarith [mul_le_mul_of_nonneg_left h hN.le]

theorem d4n_term1 (medW W0b tR ζ M ε δ c₀ cρ N x bR : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hcρ0 : 0 < cρ) (hcρ : cρ ≤ 1) (hM : 0 ≤ M) (hb : 0 ≤ bR)
    (hζ : ζ = cρ * δ * ε ^ 2 * c₀ / 10 ^ 6)
    (hmed : medW ≤ 200 * ζ * M / ε) (hW0 : W0b ≤ ζ * M)
    (ht : δ * ε * c₀ * M / 128 - 1 ≤ tR)
    (hE : N + 3 + bR ≤ cρ * δ * ε * c₀ / 200 * N * x) (hNx : N * x ≤ M) :
    medW + W0b - cρ * tR ≤ -(N + 2) := by
  have hk : 0 < cρ * δ * ε * c₀ := by positivity
  have hεne : ε ≠ 0 := hε.ne'
  have h1 : 200 * ζ * M / ε = 200 * (cρ * δ * ε * c₀) * M / 10 ^ 6 := by
    rw [hζ]
    field_simp
  have hζ' : ζ * M = (cρ * δ * ε * c₀) * M * ε / 10 ^ 6 := by
    rw [hζ]
    ring
  have h2 : ζ * M ≤ (cρ * δ * ε * c₀) * M / 10 ^ 6 := by
    rw [hζ']
    nlinarith [mul_nonneg (sub_nonneg.2 hε1.le) (mul_nonneg hk.le hM)]
  have h3 : cρ * (δ * ε * c₀ * M / 128 - 1) ≤ cρ * tR := mul_le_mul_of_nonneg_left ht hcρ0.le
  have h4 : (cρ * δ * ε * c₀) * (N * x) ≤ (cρ * δ * ε * c₀) * M :=
    mul_le_mul_of_nonneg_left hNx hk.le
  rw [h1] at hmed
  nlinarith [h2, h3, h4, hmed, hW0, hE, hb, hcρ]

theorem d4n_term5 (M2 bR δ μ R0 c₀ N x : ℝ) (hM2 : M2 ≤ Real.exp bR)
    (hlow : c₀ * N * x ≤ μ / R0) (hE : N + 3 + bR ≤ δ ^ 2 * c₀ / 128 * N * x) :
    M2 * Real.exp (-(δ ^ 2 * μ) / (128 * R0)) ≤ Real.exp (-(N + 2)) := by
  have h1 : M2 * Real.exp (-(δ ^ 2 * μ) / (128 * R0)) ≤
      Real.exp bR * Real.exp (-(δ ^ 2 * μ) / (128 * R0)) :=
    mul_le_mul_of_nonneg_right hM2 (Real.exp_pos _).le
  refine h1.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have e : -(δ ^ 2 * μ) / (128 * R0) = -(δ ^ 2 / 128) * (μ / R0) := by ring
  have h2 := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ δ ^ 2 / 128)
  rw [e]
  linarith

theorem d4n_term6 (Whi μ m lam M c₁ N : ℝ) (hm : m = 1 - c₁) (hm0 : 0 < m) (hlam : 0 < lam)
    (hM : 0 < M) (hμ : 0 ≤ μ) (hW0 : 0 ≤ Whi) (hW : Whi ≤ c₁ * μ / 16)
    (hμM : μ ≤ c₁ * lam * m / (288 * (1 + 2 / (lam * m))) * M) (hN : N + 2 ≤ c₁ * μ / 8) :
    Whi * Real.log 2 + μ / 4 * Real.log m
      + 18 * μ ^ 2 * Real.log 2 / (lam * m * M) * (1 + 2 / (lam * m)) ≤ -(N + 2) := by
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlm : 0 < lam * m := mul_pos hlam hm0
  have hG0' : 0 < 1 + 2 / (lam * m) := by positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 + 2 / (lam * m) := ⟨_, rfl⟩
  rw [← hG] at hμM hG0' ⊢
  have hGne : G ≠ 0 := hG0'.ne'
  have hlogm : Real.log m ≤ -c₁ := by
    have := Real.log_le_sub_one_of_pos hm0
    linarith
  have t1 : Whi * Real.log 2 ≤ c₁ * μ / 16 := by
    nlinarith [mul_nonneg hW0 (sub_nonneg.2 hl2')]
  have t2 : μ / 4 * Real.log m ≤ -(c₁ * μ / 4) := by
    nlinarith [mul_le_mul_of_nonneg_left hlogm (by positivity : (0 : ℝ) ≤ μ / 4)]
  have hμM' : μ * (288 * G) ≤ c₁ * lam * m * M := by
    have h := mul_le_mul_of_nonneg_right hμM (by positivity : (0 : ℝ) ≤ 288 * G)
    have e : c₁ * lam * m / (288 * G) * M * (288 * G) = c₁ * lam * m * M := by
      field_simp
    linarith
  have t3 : 18 * μ ^ 2 * Real.log 2 / (lam * m * M) * G ≤ c₁ * μ / 16 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h0 : 0 ≤ 18 * μ ^ 2 * G := by positivity
    have a1 : 18 * μ ^ 2 * Real.log 2 * G ≤ 18 * μ ^ 2 * G := by
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hl2')]
    have a2 : μ * (μ * (288 * G)) ≤ μ * (c₁ * lam * m * M) :=
      mul_le_mul_of_nonneg_left hμM' hμ
    nlinarith
  linarith

theorem d4n_mu_lower (B bR R R0 x N M c₀ : ℝ) (hB : c₀ * M / bR ≤ B) (hR : 0 < R)
    (hRx : R ≤ x) (hR0 : 0 < R0) (hR0x : R0 ≤ x) (hb : 0 < bR) (hbx : bR ≤ x) (hx : 1 ≤ x)
    (hMN : N * x ^ 4 = M) (hc₀ : 0 < c₀) (hN : 0 ≤ N) :
    c₀ * N * x ^ 2 ≤ B / R ∧ c₀ * N * x ≤ B / R / R0 := by
  have hx0 : 0 < x := by linarith
  have h1 : c₀ * N * x ^ 3 ≤ B := by
    refine le_trans ?_ hB
    rw [le_div_iff₀ hb, ← hMN]
    have h0 : 0 ≤ c₀ * N * x ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hbx h0]
  have h2 : c₀ * N * x ^ 2 ≤ B / R := by
    rw [le_div_iff₀ hR]
    have h0 : 0 ≤ c₀ * N * x ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hRx h0]
  refine ⟨h2, ?_⟩
  rw [le_div_iff₀ hR0]
  have h0 : 0 ≤ c₀ * N * x := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hR0x h0]

/-- **Numerics of the depth-four bound.** -/
theorem depth4_numerics (ε η c₀ C₀ : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (q : ℕ) (hq : 2 ≤ q) :
    ∃ ζ > (0 : ℝ), ∃ lam m δ : ℝ, 0 < lam ∧ 0 < m ∧ m ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ, c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
    ∀ a S r₀ t : ℕ, a = Nat.clog 2 b → S = ⌊ε * b / (48 * a)⌋₊ → r₀ = ⌊ε * b / 4⌋₊ →
      t = ⌊δ * (r₀ + 1) * B / 32⌋₊ →
    ∀ D : ℝ, D = 2 ^ b * Real.log 2 * (1 - η / 2) →
      1 ≤ b ∧ 0 < B ∧ 3 ≤ S ∧ r₀ < b ∧ 0 ≤ D ∧
      (t : ℝ) ≤ δ * (r₀ + 1) * B / 32 ∧
      D ≤ 2 ^ b * (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + δ - m)) ∧
      ∀ s ∈ Finset.Icc 2 S, ∀ W W0 medW : ℕ,
        (W : ℝ) ≤ ζ * 2 ^ b * b / Real.logb 2 b → W0 ≤ W → medW * (S - 1) ≤ W0 →
        ∀ r lo hi : ℕ, r = 12 * a * s → lo = 2 ^ (r - 4 * a) → hi = 2 ^ (r + 4 * a) →
          4 ≤ lam * m * 2 ^ b / (3 * ((B : ℝ) / 2 ^ r)) ∧
          3 * ((B : ℝ) / 2 ^ r) * b ^ 3 * Real.log 2
            + (1 + lo) * (3 * ((B : ℝ) / 2 ^ r) * b ^ 3) * Real.log ((max 4 q : ℕ) : ℝ)
            + (W : ℝ) / hi * Real.log 2 + (1 - η) * 2 ^ b * Real.log 2 + Real.log (q + 2)
            + 3 * ((B : ℝ) / 2 ^ r) * b * Real.log 2 ≤ D ∧
          Real.exp ((medW : ℝ) + (W0 : ℝ) / (b : ℝ) ^ 2) * ((1 + Real.exp (-1)) / 2) ^ t
            + Real.exp (-((B : ℝ) / 2 ^ r) / 8) + Real.exp (-((B : ℝ) / 2 ^ r))
            + Real.exp (-(δ * ((B : ℝ) / 2 ^ r)) / 16)
            + 2 ^ b * Real.exp (-(δ ^ 2 * ((B : ℝ) / 2 ^ r)) / (128 * 2 ^ r₀))
            + Real.exp ((W : ℝ) / hi * Real.log 2 + (B : ℝ) / 2 ^ r / 4 * Real.log m
                + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b)
                  * (1 + 2 / (lam * m)))
            ≤ Real.exp (-((2 : ℝ) ^ b) ^ (1 - ε)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨lam, c₁, hlam, hc₁, hc₁1, hexp, hlamc⟩ := d4n_consts η hη hη1
  obtain ⟨cρ, hcρ0, hcρ1, hρ⟩ := d4n_rho
  have hlam0 : 0 < lam := by linarith only [hlam]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 1 - c₁ := ⟨_, rfl⟩
  have hm0 : 0 < m := by linarith only [hm, hc₁1]
  have hm1 : m ≤ 1 := by linarith only [hm, hc₁]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = cρ * c₁ * ε ^ 2 * c₀ / 10 ^ 6 := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by
    rw [hζ]
    positivity
  have hQ : 0 ≤ Real.log ((max 4 q : ℕ) : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.2 (le_trans (by norm_num) (le_max_left 4 q)))
  have hQ2 : 0 ≤ Real.log ((q : ℝ) + 2) := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact Real.log_nonneg (by linarith)
  obtain ⟨κb, hκb⟩ : ∃ κ : ℝ, κ = η * Real.log 2 / 2 /
      (7 * Real.log 2 + 6 * Real.log ((max 4 q : ℕ) : ℝ) + 1) := ⟨_, rfl⟩
  have hden : 0 < 7 * Real.log 2 + 6 * Real.log ((max 4 q : ℕ) : ℝ) + 1 := by linarith
  have hκb0 : 0 < κb := by
    rw [hκb]
    exact div_pos (by positivity) hden
  have hκbeq : κb * (7 * Real.log 2 + 6 * Real.log ((max 4 q : ℕ) : ℝ) + 1)
      = η * Real.log 2 / 2 := by
    rw [hκb]
    exact div_mul_cancel₀ _ hden.ne'
  have hκ30 : 0 < c₁ * lam * m / (288 * (1 + 2 / (lam * m))) := by positivity
  have hκ40 : 0 < lam * m / 12 := by positivity
  have hk1 : 0 ≤ C₀ / κb := by positivity
  have hk2 : 0 ≤ ζ / κb := by positivity
  have hk3 : 0 ≤ Real.log ((q : ℝ) + 2) / κb := div_nonneg hQ2 hκb0.le
  have hk4 : 0 ≤ C₀ / (lam * m / 12) := by positivity
  have hk5 : 0 ≤ C₀ / (c₁ * lam * m / (288 * (1 + 2 / (lam * m)))) := by positivity
  have ev := (eventually_ge_atTop 2).and <|
    (d4n_eventually_logb_le (400 / ε)).and <|
    (d4n_eventually_pow_le (ε / 4) (by positivity) 1 1).and <|
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (C₀ / κb + ζ / κb + Real.log ((q : ℝ) + 2) / κb + C₀ / (lam * m / 12)
        + C₀ / (c₁ * lam * m / (288 * (1 + 2 / (lam * m)))))).and <|
    (d4n_eventually_E ε (cρ * c₁ * ε * c₀ / 200) hε hε1 (by positivity)).and <|
    (d4n_eventually_E ε (c₁ * c₀ / 16) hε hε1 (by positivity)).and
    (d4n_eventually_E ε (c₁ ^ 2 * c₀ / 128) hε hε1 (by positivity))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 ev
  refine ⟨ζ, hζ0, lam, m, c₁, hlam0, hm0, hm1, hc₁, hc₁1.le, b₀, ?_⟩
  intro b hb B hB1 hB2 a S r₀ t ha hS hr₀ ht D hD
  obtain ⟨h2b, hL, hbx, hK, hE1, hE2, hE3⟩ := hb₀ b hb
  have hK1 : C₀ / κb ≤ b := by linarith only [hK, hk1, hk2, hk3, hk4, hk5]
  have hK2 : ζ / κb ≤ b := by linarith only [hK, hk1, hk2, hk3, hk4, hk5]
  have hK3 : Real.log ((q : ℝ) + 2) / κb ≤ b := by linarith only [hK, hk1, hk2, hk3, hk4, hk5]
  have hK4 : C₀ / (lam * m / 12) ≤ b := by linarith only [hK, hk1, hk2, hk3, hk4, hk5]
  have hK5 : C₀ / (c₁ * lam * m / (288 * (1 + 2 / (lam * m)))) ≤ b := by
    linarith only [hK, hk1, hk2, hk3, hk4, hk5]
  clear hK hb₀ ev
  rw [one_mul, pow_one] at hbx
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ b := ⟨_, rfl⟩
  rw [← hMdef] at hB1 hB2 hbx hE1 hE2 hE3 hD ⊢
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = M ^ (1 - ε) := ⟨_, rfl⟩
  rw [← hNdef] at hE1 hE2 hE3 ⊢
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = M ^ (ε / 4) := ⟨_, rfl⟩
  rw [← hxdef] at hbx hE1 hE2 hE3
  -- basic facts
  have hbR2 : (2 : ℝ) ≤ b := by exact_mod_cast h2b
  have hbpos : (0 : ℝ) < b := by linarith only [hbR2]
  have hb1 : (1 : ℝ) ≤ b := by linarith only [hbR2]
  have hM : 0 < M := by
    rw [hMdef]
    positivity
  have hbM : (b : ℝ) ≤ M := by
    rw [hMdef]
    exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  have hNx4 : N * x ^ 4 = M := by
    rw [hNdef, hxdef]
    exact d4n_Nx M ε hM
  have hN0 : 0 < N := by
    rw [hNdef]
    positivity
  have hx1 : 1 ≤ x := by linarith only [hbx, hb1]
  have hNx : N * x ≤ M := by
    rw [← hNx4]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hx1 (by norm_num)) hN0.le
  obtain ⟨ha1, hL1, ha2, ha0⟩ := d4n_clog b h2b
  rw [← ha] at ha1 ha2 ha0
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have hLpos : 0 < Real.logb 2 b := by linarith only [hL1]
  have hεb : 400 * Real.logb 2 b ≤ ε * b := by
    have h := mul_le_mul_of_nonneg_left hL hε.le
    have e : ε * (400 / ε * Real.logb 2 b) = 400 * Real.logb 2 b := by
      field_simp
    linarith only [h, e]
  have hB0R : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB1
  have hB0 : 0 < B := by exact_mod_cast hB0R
  -- S
  have hy0 : 0 ≤ ε * b / (48 * a) := by positivity
  have hSle : (S : ℝ) ≤ ε * b / (48 * a) := by
    rw [hS]
    exact Nat.floor_le hy0
  have hSgt : ε * b / (48 * a) < S + 1 := by
    rw [hS]
    exact Nat.lt_floor_add_one _
  have hy4 : 4 ≤ ε * b / (48 * a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hεb, ha2, hLpos]
  have hS3 : 3 ≤ S := by
    rw [hS]
    refine Nat.le_floor ?_
    have : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [this]
    linarith only [hy4]
  have hS1 : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hSlow : ε * b / (200 * Real.logb 2 b) ≤ (S : ℝ) - 1 := by
    have hz : 400 ≤ ε * b / Real.logb 2 b := by
      rw [le_div_iff₀ hLpos]
      linarith only [hεb]
    have h96 : ε * b / (96 * Real.logb 2 b) ≤ ε * b / (48 * a) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [ha2])
    have e1 : ε * b / (96 * Real.logb 2 b) = ε * b / Real.logb 2 b / 96 := by
      rw [div_div, mul_comm (Real.logb 2 b)]
    have e2 : ε * b / (200 * Real.logb 2 b) = ε * b / Real.logb 2 b / 200 := by
      rw [div_div, mul_comm (Real.logb 2 b)]
    rw [e2]
    rw [e1] at h96
    linarith only [h96, hz, hSgt]
  -- r₀
  have hr0le : (r₀ : ℝ) ≤ ε * b / 4 := by
    rw [hr₀]
    exact Nat.floor_le (by positivity)
  have hr0gt : ε * b / 4 < r₀ + 1 := by
    rw [hr₀]
    exact Nat.lt_floor_add_one _
  have hr0b : r₀ < b := by
    have h1 : ε * (b : ℝ) < b := (mul_lt_iff_lt_one_left hbpos).2 hε1
    have : (r₀ : ℝ) < b := by linarith only [hr0le, h1, hbpos]
    exact_mod_cast this
  have hR0x : (2 : ℝ) ^ r₀ ≤ x := by
    rw [hxdef, hMdef]
    exact d4n_pow_le_x r₀ b ε hr0le
  -- t
  have ht0 : 0 ≤ c₁ * ((r₀ : ℝ) + 1) * B / 32 := by positivity
  have htle : (t : ℝ) ≤ c₁ * ((r₀ : ℝ) + 1) * B / 32 := by
    rw [ht]
    exact Nat.floor_le ht0
  have htgt : c₁ * ((r₀ : ℝ) + 1) * B / 32 < t + 1 := by
    rw [ht]
    exact Nat.lt_floor_add_one _
  have htlow : c₁ * ε * c₀ * M / 128 - 1 ≤ t := by
    have h1 : ε * b / 4 * (c₀ * M / b) ≤ ((r₀ : ℝ) + 1) * B :=
      mul_le_mul hr0gt.le hB1 (by positivity) (by positivity)
    have e : ε * b / 4 * (c₀ * M / b) = ε * c₀ * M / 4 := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left h1 hc₁.le
    rw [e] at h2
    linarith only [h2, htgt]
  -- D
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (mul_nonneg hM.le hl2.le) (by linarith only [hη1])
  have hDle : D ≤ M * (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + c₁ - m)) := by
    have h : lam * (1 + c₁ - m) = η * Real.log 2 / 4 := by
      rw [hm, ← hlamc]
      ring
    rw [hD, hexp, h]
    apply le_of_eq
    ring
  refine ⟨by omega, hB0, hS3, hr0b, hD0, htle, hDle, ?_⟩
  intro s hs W W0 medW hW hW0 hmed r lo hi hr hlo hhi
  rw [Finset.mem_Icc] at hs
  have hSR : (s : ℝ) ≤ S := by exact_mod_cast hs.2
  have hr4 : 4 * a ≤ r := by
    rw [hr]
    exact le_trans (by omega) (Nat.mul_le_mul_left (12 * a) hs.1)
  have hrle : (r : ℝ) ≤ ε * b / 4 := by
    have e : 12 * (a : ℝ) * (ε * b / (48 * a)) = ε * b / 4 := by
      field_simp
      ring
    have h : 12 * (a : ℝ) * s ≤ 12 * a * (ε * b / (48 * a)) :=
      mul_le_mul_of_nonneg_left (hSR.trans hSle) (by positivity)
    rw [hr]
    push_cast
    linarith only [h, e]
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ r := ⟨_, rfl⟩
  rw [← hRdef]
  have hRx : R ≤ x := by
    rw [hRdef, hxdef, hMdef]
    exact d4n_pow_le_x r b ε hrle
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
  have hloR : (lo : ℝ) = R / (2 : ℝ) ^ (4 * a) := by
    rw [hlo, hRdef]
    push_cast
    rw [pow_sub₀ _ two_ne_zero hr4, div_eq_mul_inv]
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
  obtain ⟨hμlow2, hμlow1⟩ := d4n_mu_lower B b R ((2 : ℝ) ^ r₀) x N M c₀ hB1 hRpos hRx
    (by positivity) hR0x hbpos hbx hx1 hNx4 hc₀ hN0.le
  rw [← hμdef] at hμlow2 hμlow1
  have hT : μ * (b : ℝ) ^ 3 ≤ B := by
    rw [hμdef, div_mul_eq_mul_div, div_le_iff₀ hRpos]
    exact mul_le_mul_of_nonneg_left (hb34.trans (hA4.trans hRA)) hB0R.le
  have hloT : (lo : ℝ) * (μ * (b : ℝ) ^ 3) ≤ B := by
    have e : (lo : ℝ) * (μ * (b : ℝ) ^ 3) = B * ((b : ℝ) ^ 3 / (2 : ℝ) ^ (4 * a)) := by
      rw [hloR, hμdef]
      field_simp
    rw [e]
    exact mul_le_of_le_one_right hB0R.le ((div_le_one hApos).2 (hb34.trans hA4))
  have hμb : μ * b ≤ B :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hb1 (by norm_num)) hμ0.le).trans hT
  -- W / hi
  have hWb : (W : ℝ) ≤ ζ * M * b := hW.trans (div_le_self (by positivity) hL1)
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
      rw [hζ, div_le_iff₀ hc₀]
      have h3 : cρ * ε ^ 2 ≤ 1 := by
        have h := mul_le_mul hcρ1 (pow_le_one₀ (n := 2) hε.le hε1.le) (sq_nonneg ε) zero_le_one
        linarith only [h]
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos hc₁ hc₀).le
      linarith only [h4, mul_pos hc₁ hc₀]
    linarith only [hWhi, h1, mul_le_mul_of_nonneg_right h2 hμ0.le]
  -- budget
  have hTκ : μ * (b : ℝ) ^ 3 ≤ κb * M :=
    d4n_scale _ C₀ κb M b hκb0 hbpos hM.le (hT.trans hB2) hK1
  have hloTκ : (lo : ℝ) * (μ * (b : ℝ) ^ 3) ≤ κb * M :=
    d4n_scale _ C₀ κb M b hκb0 hbpos hM.le (hloT.trans hB2) hK1
  have hμbκ : μ * b ≤ κb * M :=
    d4n_scale _ C₀ κb M b hκb0 hbpos hM.le (hμb.trans hB2) hK1
  have hWκ : (W : ℝ) / hi ≤ κb * M :=
    d4n_scale _ ζ κb M b hκb0 hbpos hM.le hWhiM hK2
  have hQ2κ : Real.log ((q : ℝ) + 2) ≤ κb * M := by
    have h := hK3
    rw [div_le_iff₀ hκb0] at h
    linarith only [h, mul_le_mul_of_nonneg_right hbM hκb0.le]
  have budget := d4n_budget M μ b lo ((W : ℝ) / hi) (Real.log ((max 4 q : ℕ) : ℝ))
    (Real.log ((q : ℝ) + 2)) η κb hTκ hloTκ hWκ hQ2κ hμbκ hQ hκbeq
  have hθ := d4n_theta lam m M μ hμ0
    (d4n_scale μ C₀ (lam * m / 12) M b hκ40 hbpos hM.le hμC hK4)
  -- first term
  have hmedR : (medW : ℝ) * ((S : ℝ) - 1) ≤ W0 := by
    rw [← hS1]
    exact_mod_cast hmed
  have hW0R : (W0 : ℝ) ≤ W := by exact_mod_cast hW0
  have hmed' : (medW : ℝ) ≤ 200 * ζ * M / ε := by
    rw [le_div_iff₀ hε]
    have h1 : (medW : ℝ) * (ε * b / (200 * Real.logb 2 b)) ≤ ζ * M * b / Real.logb 2 b :=
      (mul_le_mul_of_nonneg_left hSlow (Nat.cast_nonneg _)).trans
        (hmedR.trans (hW0R.trans hW))
    have hpos : 0 < (b : ℝ) / (200 * Real.logb 2 b) := by positivity
    have e1 : (medW : ℝ) * (ε * b / (200 * Real.logb 2 b))
        = (medW * ε) * (b / (200 * Real.logb 2 b)) := by ring
    have e2 : ζ * M * b / Real.logb 2 b = (200 * ζ * M) * (b / (200 * Real.logb 2 b)) := by
      field_simp
    rw [e1, e2] at h1
    exact le_of_mul_le_mul_right h1 hpos
  have hW0b : (W0 : ℝ) / (b : ℝ) ^ 2 ≤ ζ * M := by
    rw [div_le_iff₀ (by positivity)]
    have h : ζ * M * b ≤ ζ * M * (b : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hb1 (by norm_num)) (by positivity)
    linarith only [hW0R.trans hWb, h]
  have hT1 := d4n_term1 medW ((W0 : ℝ) / (b : ℝ) ^ 2) t ζ M ε c₁ c₀ cρ N x b hε hε1 hc₁ hc₀
    hcρ0 hcρ1 hM.le hbpos.le hζ hmed' hW0b htlow hE1 hNx
  have hterm1 : Real.exp ((medW : ℝ) + (W0 : ℝ) / (b : ℝ) ^ 2)
      * ((1 + Real.exp (-1)) / 2) ^ t ≤ Real.exp (-(N + 2)) := by
    rw [hρ t, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hT1])
  -- terms 2-4
  have hμlow : c₀ * N * x ≤ μ := by
    refine le_trans ?_ hμlow2
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hx1 (by norm_num)) (by positivity)
  have h2 : N + 2 ≤ c₁ * μ / 16 := by
    linarith only [mul_le_mul_of_nonneg_left hμlow hc₁.le, hE2, hbpos]
  -- term 5
  have hM2 : M ≤ Real.exp b := by
    rw [hMdef]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith only [this]
    calc (2 : ℝ) ^ b ≤ (Real.exp 1) ^ b := pow_le_pow_left₀ (by norm_num) h2e b
      _ = Real.exp b := by rw [← Real.exp_nat_mul, mul_one]
  have h5 := d4n_term5 M b c₁ μ ((2 : ℝ) ^ r₀) c₀ N x hM2 hμlow1 hE3
  -- term 6
  have h6 := d4n_term6 ((W : ℝ) / hi) μ m lam M c₁ N hm hm0 hlam0 hM hμ0.le hWhi0 hWhiμ
    (d4n_scale μ C₀ (c₁ * lam * m / (288 * (1 + 2 / (lam * m)))) M b hκ30 hbpos hM.le hμC
      hK5) (by linarith only [h2, mul_pos hc₁ hμ0])
  refine ⟨hθ, ?_, ?_⟩
  · rw [hD]
    exact budget
  · exact d4n_final _ μ c₁ M ((2 : ℝ) ^ r₀) _ N hc₁ hc₁1.le hμ0.le hterm1 h2 h5 h6

end SelectiveLookup
