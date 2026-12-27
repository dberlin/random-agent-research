module

public import Theorem2

@[expose] public section

namespace SelectiveLookup

open Filter

private theorem reach_small_term {c : ℝ} (hc : c < 1) :
    ∀ᶠ b : ℕ in atTop, (b : ℝ) * ((2 : ℝ) ^ b) ^ (c - 1) ≤ 1 := by
  filter_upwards [d4n_eventually_pow_le (1-c) (by linarith) 1 1] with b h
  rw [pow_one, one_mul] at h
  rw [show c - 1 = -(1-c) by ring, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).2 h

/-- Linear reach at depth four forces Ω(M b) input wires. -/
theorem theorem2_linear_reach (a c c₀ C₀ K : ℝ) (ha : 0 < a) (hac : a < c)
    (hc : c < 1) (hlo : 0 < c₀) (hhi : 0 < C₀) (hK : 0 < K) (q : ℕ) (hq : 2 ≤ q) :
    ∃ k > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Circuit b B 4, C.WF → C.GroupOrderLe q →
        C.outputCost ≤ (1 / 16 : ℝ) * 2 ^ b →
        Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        (reach C 1 : ℝ) ≤ K * 2 ^ b → k * 2 ^ b * b ≤ (C.outWires 0 : ℝ) := by
  obtain ⟨κ, hk, N, h⟩ := theorem2_depth4_at a c c₀ C₀ ha hac hc hlo hhi q hq
  refine ⟨κ / (1 + K), by positivity, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop N, reach_small_term hc] with b hb ht
  intro B hl hu C hw hg ho he hr
  have hx := (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^b)).2 hr
  have hy := Real.log_le_sub_one_of_pos (show 0 < 1 + (reach C 1 : ℝ) / 2 ^ b by positivity)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (h b hb B hl hu C hw hg ho he).trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

/-- Linear input wiring at depth four forces reach at least M^(1+δ). -/
theorem theorem2_polynomial_reach (a c c₀ C₀ K : ℝ) (ha : 0 < a) (hac : a < c)
    (hc : c < 1) (hlo : 0 < c₀) (hhi : 0 < C₀) (hK : 0 < K) (q : ℕ) (hq : 2 ≤ q) :
    ∃ δ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Circuit b B 4, C.WF → C.GroupOrderLe q →
        C.outputCost ≤ (1 / 16 : ℝ) * 2 ^ b →
        Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        (C.outWires 0 : ℝ) ≤ K * 2 ^ b → ((2 : ℝ) ^ b) ^ (1 + δ) ≤ (reach C 1 : ℝ) := by
  obtain ⟨κ, hk, N, h⟩ := theorem2_depth4_at a c c₀ C₀ ha hac hc hlo hhi q hq
  let δ := κ / (2*K)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop N, reach_small_term hc,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 / δ)] with b hb ht hb'
  intro B hl hu C hw hg ho he hw'
  by_contra! hr
  let M := (2 : ℝ)^b
  have hm : 0 < M := by unfold M; positivity
  have hm1 : 1 ≤ M := one_le_pow₀ one_le_two
  have hx : (reach C 1 : ℝ) / M ≤ M ^ δ := by
    rw [div_le_iff₀ hm, mul_comm]
    change (reach C 1 : ℝ) < M ^ (1 + δ) at hr
    rw [Real.rpow_add hm, Real.rpow_one] at hr
    exact hr.le
  have hy : Real.log (1 + (reach C 1 : ℝ) / M) ≤ 1 + δ * b := by
    have hz := Real.one_le_rpow hm1 hd.le
    have ht2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    calc
      _ ≤ Real.log (2 * M ^ δ) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + δ * (b * Real.log 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hm]; unfold M; rw [Real.log_pow]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ht2 (show 0 ≤ δ * b by positivity)]
  have hb2 := (div_lt_iff₀ hd).mp hb'
  have heq : K * (2 * δ) = κ := by unfold δ; field_simp
  apply (lt_irrefl (κ * M * b))
  calc
    _ ≤ _ := h b hb B hl hu C hw hg ho he
    _ ≤ (C.outWires 0 : ℝ) * (2 + δ * b) :=
      mul_le_mul_of_nonneg_left (by change Real.log (1 + (reach C 1 : ℝ) / 2 ^ b) ≤ _ at hy; linarith)
        (Nat.cast_nonneg _)
    _ ≤ K * M * (2 + δ * b) := mul_le_mul_of_nonneg_right hw' (by positivity)
    _ < K * M * (2 * δ * b) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = κ * M * b := by rw [← heq]; ring

private theorem reach_gain {b σ S : ℝ} (hb : 2 ≤ b) (hS : 0 ≤ S)
    (hcap : S ≤ (2 : ℝ) ^ (b ^ σ)) (hl : Real.logb 2 b ≤ b ^ σ)
    (hp : 3 ≤ b ^ ((1-σ)/2)) :
    (1-σ)/2 * Real.logb 2 b ≤ 1 + Real.logb 2 (1 + b /
      (Real.logb 2 b + Real.logb 2 (1 + S))) := by
  have hb0 : 0 < b := by linarith
  have h1 : 1 ≤ Real.logb 2 b := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hb0, Real.rpow_one]; exact hb
  have h2 := Real.logb_nonneg one_lt_two (show 1 ≤ 1 + S by linarith)
  let s := Real.logb 2 b + Real.logb 2 (1 + S)
  have hs : 0 < s := by unfold s; linarith
  have h3 : Real.logb 2 (1 + S) ≤ 1 + b ^ σ := by
    have hx := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (show 0 ≤ b ^ σ by positivity)
    calc
      _ ≤ Real.logb 2 ((2 : ℝ) ^ (1 + b ^ σ)) := by
        apply Real.logb_le_logb_of_le one_lt_two (by positivity)
        rw [Real.rpow_add two_pos, Real.rpow_one]; linarith
      _ = _ := Real.logb_rpow two_pos (by norm_num)
  let d := (1-σ)/2
  have hs' : s ≤ b ^ d * b ^ σ := by
    calc
      s ≤ 3 * b ^ σ := by unfold s; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  have hx : b ^ d ≤ b / s := by
    rw [le_div_iff₀ hs]
    calc
      _ ≤ b ^ d * (b ^ d * b ^ σ) := mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = b := by rw [← Real.rpow_add hb0, ← Real.rpow_add hb0,
        show d + (d + σ) = 1 by unfold d; ring, Real.rpow_one]
  have hy := Real.logb_le_logb_of_le one_lt_two (show 0 < b ^ d by positivity)
    (show b ^ d ≤ 1 + b / s by linarith)
  rw [Real.logb, Real.log_rpow hb0, mul_div_assoc, ← Real.logb] at hy
  exact hy.trans (le_add_of_nonneg_left zero_le_one)

/-- Even S₂ ≤ M 2^(b^σ) forces Ω(M log₂ b) for W₁ + S₃ at depth five. -/
theorem theorem2_subpower_reach (a c₀ C₀ σ : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hlo : 0 < c₀) (hhi : 0 < C₀) (hσ : 0 < σ) (hσ1 : σ < 1) (q : ℕ) (hq : 2 ≤ q) :
    ∃ k > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Circuit b B 5, C.WF → C.GroupOrderLe q →
        C.outputCost ≤ (1 / 16 : ℝ) * 2 ^ b →
        Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        (reach C 1 : ℝ) ≤ 2 ^ b * (2 : ℝ) ^ ((b : ℝ) ^ σ) →
        k * 2 ^ b * Real.logb 2 b ≤ (C.outWires 0 : ℝ) + (reach C 2 : ℝ) := by
  obtain ⟨κ, hk, N, h⟩ := theorem2_depth5_at a c₀ C₀ ha ha1 hlo hhi q hq
  have hd : 0 < (1-σ)/2 := by linarith
  refine ⟨κ * ((1-σ)/2), mul_pos hk hd, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2,
    d5n_eventually_logb_le_rpow σ hσ 1,
    ((tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 3]
    with b hb hb2 hl hp
  intro B hB hB' C hw hg ho he hr
  rw [one_mul] at hl
  rw [mul_comm (2 ^ b : ℝ)] at hr
  have hx := reach_gain (S := (reach C 1 : ℝ) / 2 ^ b) (σ := σ)
    (by exact_mod_cast hb2 : (2 : ℝ) ≤ b) (by positivity)
    ((div_le_iff₀ (by positivity : 0 < (2 : ℝ)^b)).2 hr) hl hp
  refine le_trans ?_ (h b hb B hB hB' C hw hg ho he)
  convert mul_le_mul_of_nonneg_left hx (show 0 ≤ κ * 2 ^ b by positivity) using 1
  ring

#print axioms theorem2_linear_reach
#print axioms theorem2_polynomial_reach
#print axioms theorem2_subpower_reach

end SelectiveLookup
