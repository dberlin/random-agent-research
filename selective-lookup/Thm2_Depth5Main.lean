module

public import Thm2_Depth5
public import Thm2_Depth4

/-!
# Theorem 2 at depth five: the choice of the scale and the numerics

See `Thm2_Depth5.lean` for the plan. If `X = (1 - α) b / (20 s) < 4` the linear
bound `theorem2_linear_at` suffices. Otherwise there are `I = ⌊log X⌋ ≥ 1`
scales with disjoint bands, one of them has few medium wires, and
`depth5_contra` applies at that scale.
-/

@[expose] public section

namespace SelectiveLookup

open Finset Filter
open scoped Classical

noncomputable section

set_option maxHeartbeats 3200000 in
open Thm2 in
/-- **Theorem 2, depth five**, with `τ = 1 / 16`. -/
theorem theorem2_depth5_at : Theorem2Depth5At (1 / 16) := by
  intro a c₀ C₀ ha ha1 hc₀ hC₀ q hq
  obtain ⟨κc, hκc, bc, hlin⟩ := theorem2_linear_at a c₀ C₀ ha ha1 hc₀ hC₀ q hq
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (1 + a) / 2 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1 - a) / 4 := ⟨_, rfl⟩
  have hη0 : 0 < η := by linarith
  have hη1 : η < 1 := by linarith
  have hαη : a + η < α := by linarith
  have hα1 : 0 < 1 - α := by linarith
  have hQ4 : (4 : ℝ) ≤ ((max 4 q : ℕ) : ℝ) := by exact_mod_cast le_max_left 4 q
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogQ : Real.log 2 ≤ Real.log ((max 4 q : ℕ) : ℝ) :=
    Real.log_le_log two_pos (by linarith)
  obtain ⟨LQ, hLQ⟩ : ∃ LQ : ℝ, LQ = Real.log 2 + Real.log ((max 4 q : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLQ43 : 4 / 3 ≤ LQ := by
    have := Real.log_two_gt_d9
    linarith
  have hLQ0 : 0 < LQ := by linarith
  obtain ⟨Kw, hKw⟩ : ∃ Kw : ℝ, Kw = 768 * C₀ * LQ + 1 := ⟨_, rfl⟩
  have hCL : 0 ≤ 768 * C₀ * LQ := by positivity
  have hKw1 : 1 ≤ Kw := by linarith
  have hKwge : 768 * C₀ * LQ ≤ Kw := by linarith
  obtain ⟨Kz, hKz⟩ : ∃ Kz : ℝ, Kz = 256 * Kw / c₀ + 1 := ⟨_, rfl⟩
  have hKz1 : 1 ≤ Kz := by
    have : 0 ≤ 256 * Kw / c₀ := by positivity
    linarith
  have hKzge : 256 * Kw ≤ c₀ * Kz := by
    rw [hKz, mul_add, mul_div_cancel₀ _ hc₀.ne', mul_one]
    linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = min (η * c₀ / 4096) (1 / (64 * LQ)) := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := by
    rw [hξ]
    exact lt_min (by positivity) (by positivity)
  have hξ1 : ξ ≤ η * c₀ / 4096 := by rw [hξ]; exact min_le_left _ _
  have hξ2 : ξ ≤ 1 / (64 * LQ) := by rw [hξ]; exact min_le_right _ _
  have hK''0 : 0 ≤ Real.logb 2 (1 + 20 / (1 - α)) := by
    have : 0 ≤ 20 / (1 - α) := by positivity
    exact Real.logb_nonneg one_lt_two (by linarith)
  obtain ⟨K₅, hK₅⟩ : ∃ K₅ : ℝ, K₅ = 3 + Real.logb 2 (1 + 20 / (1 - α)) := ⟨_, rfl⟩
  have hK₅3 : 3 ≤ K₅ := by linarith
  have hK₆0 : 0 ≤ Real.logb 2 (1 + 80 / (1 - α)) := by
    have : 0 ≤ 80 / (1 - α) := by positivity
    exact Real.logb_nonneg one_lt_two (by linarith)
  obtain ⟨K₆, hK₆⟩ : ∃ K₆ : ℝ, K₆ = 1 + Real.logb 2 (1 + 80 / (1 - α)) := ⟨_, rfl⟩
  have hK₆1 : 1 ≤ K₆ := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 2) (min (κc / K₆) (ξ / K₅)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact lt_min (by norm_num) (lt_min (div_pos hκc (by linarith)) (div_pos hξ0 (by linarith)))
  have hκ12 : κ ≤ 1 / 2 := by rw [hκ]; exact min_le_left _ _
  have hκ1 : κ ≤ κc / K₆ := by rw [hκ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ ξ / K₅ := by rw [hκ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hev := (thm2_eventually a α η c₀ ha ha1 hη0 hαη hc₀).and
    ((eventually_ge_atTop (max 2 bc)).and
    ((eventually_ge_atTop ⌈2 * Kz⌉₊).and
    ((d4n_eventually_pow_le ((1 - α) / 2) (by linarith) (2 * Kw) 2).and
    ((eventually_ge_atTop ⌈4096 / (η * c₀)⌉₊).and
    (d4n_eventually_pow_le 1 one_pos (128 * Real.log (q + 2)) 0)))))
  obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨κ, hκ0, b₀, ?_⟩
  intro b hb B hB1 hB2 C hC hCq hL hcorr
  obtain ⟨⟨hb1, hN6, hf3, hf4, hf5⟩, hF1, hF2, hF3, hF4, hF5⟩ := hb₀ b hb
  have hb2 : 2 ≤ b := (le_max_left 2 bc).trans hF1
  have hbbc : bc ≤ b := (le_max_right 2 bc).trans hF1
  have hWc := hlin b hbbc B hB1 hB2 5 (Or.inr rfl) C hC hCq hL hcorr
  rw [pow_zero, mul_one, Real.rpow_one] at hF5
  by_contra hW
  rw [not_le] at hW
  have hbR2 : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  have hbR : (1 : ℝ) ≤ b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hBpos : 0 < B := by
    have : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB1
    exact_mod_cast this
  have hBR : (0 : ℝ) < B := by exact_mod_cast hBpos
  have h2Kz : 2 * Kz ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast hF2)
  have hF4' : 4096 ≤ η * c₀ * b := by
    have h1 : 4096 / (η * c₀) ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast hF4)
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hS3nn : (0 : ℝ) ≤ (reach C 2 : ℝ) := Nat.cast_nonneg _
  have hW1nn : (0 : ℝ) ≤ (C.outWires 0 : ℝ) := Nat.cast_nonneg _
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 + (reach C 1 : ℝ) / 2 ^ b := ⟨_, rfl⟩
  have hσ1 : 1 ≤ σ := by
    have : (0 : ℝ) ≤ (reach C 1 : ℝ) / 2 ^ b := by positivity
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.logb 2 b + Real.logb 2 σ := ⟨_, rfl⟩
  rw [← hσ, ← hs] at hW
  have hlb1 : 1 ≤ Real.logb 2 b := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hb0, Real.rpow_one]
    exact hbR2
  have hs1 : 1 ≤ s := by
    have := Real.logb_nonneg one_lt_two hσ1
    linarith
  have hs0 : 0 < s := by linarith
  have hbs0 : 0 ≤ (b : ℝ) / s := by positivity
  have hLg0 : 0 ≤ Real.logb 2 (1 + b / s) := Real.logb_nonneg one_lt_two (by linarith)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (1 - α) * b / (20 * s) := ⟨_, rfl⟩
  have hbsX : (b : ℝ) / s = 20 / (1 - α) * X := by
    rw [hX]
    field_simp
  have h20 : 0 ≤ 20 / (1 - α) := by positivity
  by_cases hX4 : X < 4
  · have h1 : Real.logb 2 (1 + b / s) ≤ Real.logb 2 (1 + 80 / (1 - α)) := by
      apply Real.logb_le_logb_of_le one_lt_two (by linarith)
      rw [hbsX]
      have h2 : 20 / (1 - α) * X ≤ 20 / (1 - α) * 4 := mul_le_mul_of_nonneg_left hX4.le h20
      have e : 20 / (1 - α) * 4 = 80 / (1 - α) := by ring
      linarith
    have h2 : 1 + Real.logb 2 (1 + b / s) ≤ K₆ := by linarith
    have h3 : κ * 2 ^ b * (1 + Real.logb 2 (1 + b / s)) ≤ κc * 2 ^ b := by
      calc κ * 2 ^ b * (1 + Real.logb 2 (1 + b / s)) ≤ κc / K₆ * 2 ^ b * K₆ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hκ1 hM.le) h2 (by linarith) (by positivity)
        _ = κc * 2 ^ b := by field_simp
    linarith
  · rw [not_lt] at hX4
    have hX0 : 0 < X := by linarith
    have hlX2 : 2 ≤ Real.logb 2 X := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hX0, Real.rpow_two]
      norm_num
      exact hX4
    obtain ⟨I, hI⟩ : ∃ I : ℕ, I = ⌊Real.logb 2 X⌋₊ := ⟨_, rfl⟩
    have hIle : (I : ℝ) ≤ Real.logb 2 X := by
      rw [hI]
      exact Nat.floor_le (by linarith)
    have hIge : Real.logb 2 X - 1 ≤ I := by
      rw [hI]
      exact (Nat.sub_one_lt_floor _).le
    have hI1 : (1 : ℝ) ≤ I := by linarith
    have hIpos : 0 < I := by
      have : (0 : ℝ) < I := by linarith
      exact_mod_cast this
    -- the number of scales
    have hm1 : 1 + Real.logb 2 (1 + b / s) ≤ K₅ * I := by
      have h1 : 1 + (b : ℝ) / s ≤ (1 + 20 / (1 - α)) * X := by
        rw [hbsX]
        have e : (1 + 20 / (1 - α)) * X = X + 20 / (1 - α) * X := by ring
        linarith
      have h2 : Real.logb 2 (1 + b / s) ≤ Real.logb 2 (1 + 20 / (1 - α)) + Real.logb 2 X := by
        rw [← Real.logb_mul (by linarith) hX0.ne']
        exact Real.logb_le_logb_of_le one_lt_two (by linarith) h1
      have h3 := mul_le_mul_of_nonneg_left hI1 hK''0
      rw [hK₅]
      linarith
    -- crude bounds
    have hLgb : Real.logb 2 (1 + b / s) ≤ b := by
      have h1 : 1 + (b : ℝ) / s ≤ 2 ^ b := by
        have h2 : (b : ℝ) / s ≤ b := div_le_self hb0.le hs1
        have h3 : (b : ℝ) + 1 ≤ 2 ^ b := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := b))
        linarith
      calc Real.logb 2 (1 + b / s) ≤ Real.logb 2 ((2 : ℝ) ^ b) :=
            Real.logb_le_logb_of_le one_lt_two (by linarith) h1
        _ = b := by rw [← Real.rpow_natCast, Real.logb_rpow two_pos (by norm_num)]
    have hWS : (C.outWires 0 : ℝ) + (reach C 2 : ℝ) ≤ 2 ^ b * b := by
      have h1 : κ * 2 ^ b * (1 + Real.logb 2 (1 + b / s)) ≤ 1 / 2 * 2 ^ b * (2 * b) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hκ12 hM.le) (by linarith) (by linarith)
          (by positivity)
      linarith
    have hS2 : (reach C 1 : ℝ) = 2 ^ b * (σ - 1) := by
      rw [hσ, add_sub_cancel_left, mul_div_cancel₀ _ hM.ne']
    have hS23 : (reach C 1 : ℝ) + (reach C 2 : ℝ) ≤ 2 ^ b * b * σ := by
      rw [hS2]
      have := mul_nonneg hM.le (mul_nonneg (sub_nonneg.2 hbR) (sub_nonneg.2 hσ1))
      linarith
    -- the exponents `w` and `z`
    obtain ⟨w, hw1, hw2⟩ := exists_pow_two (Kw * (b : ℝ) ^ 2)
      (one_le_mul_of_one_le_of_one_le hKw1 (one_le_pow₀ hbR))
    obtain ⟨z, hz1, hz2⟩ := exists_pow_two (Kz * (b : ℝ) ^ 4 * σ)
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hKz1 (one_le_pow₀ hbR)) hσ1)
    have hzs : (z : ℝ) ≤ 5 * s := by
      rw [hs]
      exact z_le z hbR hσ1 h2Kz hz2
    have hwb : (w : ℝ) ≤ (1 - α) / 2 * b := w_le w b hw2 hF3
    -- the bands
    obtain ⟨lo, hlo⟩ : ∃ lo : ℕ → ℕ, ∀ i, lo i = 2 ^ ((2 ^ i - 1) * z) := ⟨_, fun _ => rfl⟩
    have hdis : ∀ u ∈ range I, ∀ u' ∈ range I, u < u' → lo (u + 1) ≤ lo u' := by
      intro u _ u' _ huu
      rw [hlo, hlo]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _
        (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) huu) 1))
    obtain ⟨i, hiT, hmed⟩ := exists_med5 C (range I) lo (fun i => lo (i + 1)) hdis
      (Finset.nonempty_range_iff.2 hIpos.ne')
    rw [Finset.card_range] at hmed
    have hiI : i < I := Finset.mem_range.1 hiT
    have hmedR : (medWires C (lo i) (lo (i + 1)) : ℝ) + (medOut C (lo i) (lo (i + 1)) : ℝ) ≤
        ξ * 2 ^ b := by
      have h1 : ((medWires C (lo i) (lo (i + 1)) : ℝ) + (medOut C (lo i) (lo (i + 1)) : ℝ)) * I ≤
          (C.outWires 0 : ℝ) + (reach C 2 : ℝ) := by exact_mod_cast hmed
      have h2 : κ * 2 ^ b * (1 + Real.logb 2 (1 + b / s)) ≤ ξ / K₅ * 2 ^ b * (K₅ * I) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hκ2 hM.le) hm1 (by linarith) (by positivity)
      have h3 : ξ / K₅ * 2 ^ b * (K₅ * I) = (ξ * 2 ^ b) * I := by field_simp
      have h4 : ((medWires C (lo i) (lo (i + 1)) : ℝ) + (medOut C (lo i) (lo (i + 1)) : ℝ)) * I ≤
          (ξ * 2 ^ b) * I := by linarith
      exact le_of_mul_le_mul_right h4 (by linarith)
    -- the scale
    obtain ⟨t, ht⟩ : ∃ t : ℕ, t = (2 ^ i - 1) * z := ⟨_, rfl⟩
    have hlo_i : lo i = 2 ^ t := by rw [hlo, ht]
    have hhi_i : lo (i + 1) = 2 ^ z * (2 ^ t) ^ 2 := by
      rw [hlo, ht, ← pow_mul, ← pow_add]
      congr 1
      have h1 := Nat.one_le_two_pow (n := i)
      have h2 : 2 ^ (i + 1) - 1 = 2 * (2 ^ i - 1) + 1 := by
        rw [pow_succ]
        omega
      rw [h2]
      ring
    have h2iX : (2 : ℝ) ^ i ≤ X := by
      have h1 : ((i : ℕ) : ℝ) ≤ Real.logb 2 X := le_trans (by exact_mod_cast hiI.le) hIle
      calc (2 : ℝ) ^ i = (2 : ℝ) ^ ((i : ℕ) : ℝ) := (Real.rpow_natCast 2 i).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 X) := Real.rpow_le_rpow_of_exponent_le one_le_two h1
        _ = X := Real.rpow_logb two_pos (by norm_num) hX0
    have htz : (t : ℝ) ≤ 2 ^ i * z := by
      rw [ht, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (2 ^ i) 1)
        (Nat.cast_nonneg z)
    have hr : ((2 * t + w : ℕ) : ℝ) ≤ (1 - α) * b := by
      push_cast
      have h1 : (2 : ℝ) ^ i * z ≤ X * (5 * s) :=
        mul_le_mul h2iX hzs (Nat.cast_nonneg z) hX0.le
      have h2 : X * (5 * s) = (1 - α) * b / 4 := by
        rw [hX]
        field_simp
        ring
      linarith
    have hμA := mu_lower (α := α) hb1 hr hB1
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (B : ℝ) / 2 ^ (2 * t + w) := ⟨_, rfl⟩
    rw [← hμ] at hμA
    have hμ0 : 0 < μ := by rw [hμ]; positivity
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (2 : ℝ) ^ t := ⟨_, rfl⟩
    have hl1 : 1 ≤ l := by rw [hl]; exact one_le_pow₀ one_le_two
    have hl0 : 0 < l := by linarith
    have hμB : μ * l ^ 2 * 2 ^ w = B := by
      rw [hμ, hl, pow_add, pow_mul']
      field_simp
    have hBb : (B : ℝ) * b ≤ C₀ * 2 ^ b := by
      rw [le_div_iff₀ hb0] at hB2
      exact hB2
    have hBb' : c₀ * 2 ^ b ≤ (B : ℝ) * b := by
      rw [div_le_iff₀ hb0] at hB1
      exact hB1
    have hU1 : μ * (l ^ 2 * (b : ℝ) ^ 3 * Kw) ≤ C₀ * 2 ^ b := by
      have h1 : μ * (l ^ 2 * (b : ℝ) ^ 3 * Kw) = μ * l ^ 2 * (Kw * (b : ℝ) ^ 2) * b := by ring
      have h2 : μ * l ^ 2 * (Kw * (b : ℝ) ^ 2) ≤ μ * l ^ 2 * 2 ^ w :=
        mul_le_mul_of_nonneg_left hw1 (by positivity)
      rw [h1]
      calc μ * l ^ 2 * (Kw * (b : ℝ) ^ 2) * b ≤ μ * l ^ 2 * 2 ^ w * b :=
            mul_le_mul_of_nonneg_right h2 hb0.le
        _ = B * b := by rw [hμB]
        _ ≤ C₀ * 2 ^ b := hBb
    have hU2 : c₀ * 2 ^ b ≤ μ * l ^ 2 * (2 * Kw * (b : ℝ) ^ 3) := by
      have h2 : μ * l ^ 2 * 2 ^ w ≤ μ * l ^ 2 * (2 * (Kw * (b : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hw2 (by positivity)
      calc c₀ * 2 ^ b ≤ B * b := hBb'
        _ = μ * l ^ 2 * 2 ^ w * b := by rw [hμB]
        _ ≤ μ * l ^ 2 * (2 * (Kw * (b : ℝ) ^ 2)) * b := mul_le_mul_of_nonneg_right h2 hb0.le
        _ = μ * l ^ 2 * (2 * Kw * (b : ℝ) ^ 3) := by ring
    have hμb : μ * b ≤ 2 ^ b / 1024 := by
      have h2 : 1024 * C₀ ≤ Kw := by
        have := mul_le_mul_of_nonneg_left hLQ43 (show (0 : ℝ) ≤ 768 * C₀ by positivity)
        linarith
      have h3 : (1 : ℝ) ≤ l ^ 2 * (b : ℝ) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl1) (one_le_pow₀ hbR)
      have h1 : 1024 * C₀ ≤ l ^ 2 * (b : ℝ) ^ 2 * Kw := by
        calc 1024 * C₀ ≤ Kw := h2
          _ = 1 * Kw := (one_mul _).symm
          _ ≤ l ^ 2 * (b : ℝ) ^ 2 * Kw := mul_le_mul_of_nonneg_right h3 (by linarith)
      have h4 : μ * b * (1024 * C₀) ≤ C₀ * 2 ^ b := by
        calc μ * b * (1024 * C₀) ≤ μ * b * (l ^ 2 * (b : ℝ) ^ 2 * Kw) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = μ * (l ^ 2 * (b : ℝ) ^ 3 * Kw) := by ring
          _ ≤ C₀ * 2 ^ b := hU1
      have h5 : (μ * b * 1024) * C₀ ≤ 2 ^ b * C₀ := by linarith
      have := le_of_mul_le_mul_right h5 hC₀
      linarith
    have hμM : μ ≤ 2 ^ b / 1024 := (le_mul_of_one_le_right hμ0.le hbR).trans hμb
    obtain ⟨hμN, h5⟩ := thm2_mu_facts (R0 := (2 : ℝ) ^ ⌊η * b⌋₊)
      (E := ((2 : ℝ) ^ b) ^ η) hbR (by linarith) (by positivity)
      (thm2_two_pow_floor_le _ hη0.le b) hμA hf3 hf4
    -- hubs
    have hhub : (hubTotal C (Hub5 C (lo (i + 1))) : ℝ) ≤ μ / 128 := by
      have h0 : ((lo (i + 1) : ℕ) : ℝ) = (2 : ℝ) ^ z * l ^ 2 := by
        rw [hhi_i, hl]
        push_cast
        ring
      have h1' : (hubTotal C (Hub5 C (lo (i + 1))) : ℝ) * ((lo (i + 1) : ℕ) : ℝ) ≤
          (reach C 1 : ℝ) + (reach C 2 : ℝ) := by
        exact_mod_cast hubTotal5_mul_le C (lo (i + 1))
      rw [h0] at h1'
      exact hub_le (Nat.cast_nonneg _) (by positivity : (0 : ℝ) < l ^ 2)
        (by linarith : (0 : ℝ) < σ) hb0 hc₀ (by linarith : (0 : ℝ) < Kw) h1' hS23 hz1 hU2 hKzge
    -- the total price
    have hW1 : (C.outWires 0 : ℝ) ≤ 2 ^ b * b := by linarith
    have hprice : (medWires C (lo i) (lo (i + 1)) : ℝ) + (C.outWires 0 : ℝ) / (b : ℝ) ^ 2 ≤
        η * c₀ * 2 ^ b / 2048 := by
      have h1 : (C.outWires 0 : ℝ) / (b : ℝ) ^ 2 ≤ 2 ^ b / b := by
        rw [div_le_div_iff₀ (by positivity) hb0]
        have := mul_le_mul_of_nonneg_right hW1 hb0.le
        linarith
      have h2 : (2 : ℝ) ^ b / b ≤ η * c₀ * 2 ^ b / 4096 := by
        rw [div_le_iff₀ hb0]
        have := mul_le_mul_of_nonneg_left hF4' hM.le
        linarith
      have h3 : ξ * 2 ^ b ≤ η * c₀ / 4096 * 2 ^ b := mul_le_mul_of_nonneg_right hξ1 hM.le
      have h4 : (0 : ℝ) ≤ (medOut C (lo i) (lo (i + 1)) : ℝ) := Nat.cast_nonneg _
      linarith
    -- the budget
    have hloR : ((lo i : ℕ) : ℝ) = l := by
      rw [hlo_i, hl]
      push_cast
      rfl
    have hbud : (b : ℝ) ^ 2 * (3 * μ * b) * Real.log 2
        + ((1 + ((lo i : ℕ) : ℝ)) ^ 2 * ((b : ℝ) ^ 2 * (3 * μ * b)) +
            medOut C (lo i) (lo (i + 1))) * Real.log ((max 4 q : ℕ) : ℝ)
        + μ / 128 * Real.log 2 + 2 ^ b / 16 + Real.log (q + 2)
        + 3 * μ * b * Real.log 2 ≤ 2 ^ b / 8 := by
      rw [hloR]
      have hlive := live_budget (l2 := Real.log 2) (lQ := Real.log ((max 4 q : ℕ) : ℝ))
        hμ0.le hl1 hbR hC₀ hlog2.le (hlog2.le.trans hlogQ) hLQ hU1 hKwge
      have hmo : (medOut C (lo i) (lo (i + 1)) : ℝ) * Real.log ((max 4 q : ℕ) : ℝ) ≤
          2 ^ b / 64 := by
        have h1 : (medOut C (lo i) (lo (i + 1)) : ℝ) ≤ ξ * 2 ^ b := by
          have : (0 : ℝ) ≤ (medWires C (lo i) (lo (i + 1)) : ℝ) := Nat.cast_nonneg _
          linarith
        have h2 : Real.log ((max 4 q : ℕ) : ℝ) ≤ LQ := by linarith
        have h3 : ξ * LQ ≤ 1 / 64 := by
          have := mul_le_mul_of_nonneg_right hξ2 hLQ0.le
          have e : 1 / (64 * LQ) * LQ = 1 / 64 := by field_simp
          linarith
        calc (medOut C (lo i) (lo (i + 1)) : ℝ) * Real.log ((max 4 q : ℕ) : ℝ)
            ≤ (ξ * 2 ^ b) * LQ := mul_le_mul h1 h2 (hlog2.le.trans hlogQ) (by positivity)
          _ = (ξ * LQ) * 2 ^ b := by ring
          _ ≤ 1 / 64 * 2 ^ b := mul_le_mul_of_nonneg_right h3 hM.le
          _ = 2 ^ b / 64 := by ring
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have a1 : μ / 128 * Real.log 2 ≤ μ / 128 := by
        have := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ μ / 128 by positivity)
        linarith
      have a2 : μ ≤ μ * b := le_mul_of_one_le_right hμ0.le hbR
      have a3 : 3 * μ * b * Real.log 2 ≤ 3 * μ * b := by
        have := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ 3 * μ * b by positivity)
        linarith
      have e : ((1 + l) ^ 2 * ((b : ℝ) ^ 2 * (3 * μ * b)) +
          (medOut C (lo i) (lo (i + 1)) : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ) =
          (1 + l) ^ 2 * ((b : ℝ) ^ 2 * (3 * μ * b)) * Real.log ((max 4 q : ℕ) : ℝ) +
            (medOut C (lo i) (lo (i + 1)) : ℝ) * Real.log ((max 4 q : ℕ) : ℝ) := by ring
      rw [e]
      linarith
    have hfin := depth5_contra C hC q hCq hb1 hBpos (lo i) (lo (i + 1)) (2 * t + w)
      (N := ((2 : ℝ) ^ b) ^ a) hη0.le hη1 hB1 hL hprice hN6 hf5
      (by rw [← hμ]; exact hμN) (by rw [← hμ]; exact hμM) (by rw [← hμ]; exact h5)
      (by rw [← hμ]; exact hhub) (by rw [← hμ]; exact hbud)
    exact absurd hcorr (not_le.2 hfin)

/-- **Theorem 2, depth five.** -/
theorem theorem2_depth5 : Theorem2Depth5 := ⟨1 / 16, by norm_num, theorem2_depth5_at⟩

end

end SelectiveLookup
