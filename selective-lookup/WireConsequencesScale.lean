module

public import Depth5Numerics
public import Thm7_Linear

/-! Uniform passage from address width to actual input size, for both input laws. -/

@[expose] public section
namespace SelectiveLookup.Wire
open Filter
noncomputable section

/-- `true` selects depth five and `false` depth four. -/
def depth (five : Bool) : ℕ := if five then 5 else 4

def inputBits (masked : Bool) (b B : ℕ) : ℕ := 2 ^ b + B * b + if masked then B else 0

/-- The wire scale expressed in input bits, with binary logs. -/
def price (five : Bool) (N : ℝ) : ℝ :=
  if five then N * Real.logb 2 (Real.logb 2 N)
  else N * Real.logb 2 N / Real.logb 2 (Real.logb 2 N)

/-- The exponents in the abstract, not just a common weakened exponent. -/
def rate (five : Bool) (ε N : ℝ) : ℝ :=
  if five then N / (2 : ℝ) ^ ((Real.logb 2 N) ^ ε) else N ^ (1 - ε)

def allowance (five : Bool) (ζ : ℝ) (b : ℕ) : ℝ :=
  if five then ζ * 2 ^ b * Real.logb 2 b else ζ * 2 ^ b * b / Real.logb 2 b

def exponent (five : Bool) (κ ε : ℝ) (b : ℕ) : ℝ :=
  if five then -κ * 2 ^ b / (2 : ℝ) ^ ((b : ℝ) ^ ε)
  else -κ * ((2 : ℝ) ^ b) ^ (1 - ε)

/-- `N = Θ(M)` uniformly, including the extra B mask bits. -/
theorem length_bounds {b B : ℕ} (hb : 2 ≤ b) (masked : Bool) {C : ℝ}
    (hB : (B : ℝ) ≤ C * 2 ^ b / b) :
    (2 : ℝ) ^ b ≤ inputBits masked b B ∧
    (inputBits masked b B : ℝ) ≤ (1 + 2 * C) * 2 ^ b := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hu := (le_div_iff₀ (by linarith : (0 : ℝ) < b)).mp hB
  have hn : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  cases masked <;> simp only [inputBits, Bool.false_eq_true, ite_false, ite_true] <;>
    push_cast <;> constructor <;> nlinarith

private theorem price_bounds {b : ℕ} {N D ζ : ℝ} (hb : 2 ≤ b) (hz : 0 < ζ) (hD : 1 ≤ D)
    (hM : (2 : ℝ) ^ b ≤ N) (hN : N ≤ D * 2 ^ b) (hd : D ≤ 2 ^ b)
    (hl : Real.logb 2 b ≤ b) (five : Bool) :
    min ζ 1 / (2 * D) * price five N ≤ allowance five ζ b ∧
    min ζ 1 / (2 * D) * price five N ≤ 2 ^ b * b := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hD0 : 0 < D := by linarith
  have hp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hM
  have h₁ : (b : ℝ) ≤ Real.logb 2 N := by
    simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      using Real.logb_le_logb_of_le one_lt_two (by positivity) hM
  have h₂ : Real.logb 2 N ≤ 2 * b := by
    have hN' : N ≤ ((2 : ℝ) ^ b) ^ 2 := hN.trans (by rw [sq]; gcongr)
    have h := Real.logb_le_logb_of_le one_lt_two hp hN'
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    exact_mod_cast h
  have hlog := (d4n_clog b hb).2.1
  have hlog' : 0 < Real.logb 2 b := by linarith
  have h₃ := Real.logb_le_logb_of_le one_lt_two (by linarith : (0 : ℝ) < b) h₁
  have h₄ : Real.logb 2 (Real.logb 2 N) ≤ 2 * Real.logb 2 b := by
    have h := Real.logb_le_logb_of_le one_lt_two (by linarith) h₂
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at h
    linarith
  let z := min ζ 1
  have hz₀ : 0 < z := lt_min hz one_pos
  have hz₁ : z ≤ ζ := min_le_left _ _
  have hz₂ : z ≤ 1 := min_le_right _ _
  have hup : z / (2 * D) * price five N ≤ allowance five z b := by
    cases five
    · change z / (2 * D) * (N * Real.logb 2 N / Real.logb 2 (Real.logb 2 N)) ≤
        z * 2 ^ b * b / Real.logb 2 b
      calc _ ≤ z / (2 * D) * (D * 2 ^ b * (2 * b) / Real.logb 2 b) := by
                have hn : 0 < Real.logb 2 N := by linarith
                gcongr
           _ = _ := by field_simp
    · change z / (2 * D) * (N * Real.logb 2 (Real.logb 2 N)) ≤ z * 2 ^ b * Real.logb 2 b
      calc _ ≤ z / (2 * D) * (D * 2 ^ b * (2 * Real.logb 2 b)) := by
                have hn : 0 < Real.logb 2 (Real.logb 2 N) := by linarith
                gcongr
           _ = _ := by field_simp
  refine ⟨hup.trans ?_, hup.trans ?_⟩
  · cases five <;> simp only [allowance, Bool.false_eq_true, ite_false, ite_true] <;> gcongr
  · cases five
    · change z * 2 ^ b * b / Real.logb 2 b ≤ _
      rw [div_le_iff₀ hlog']
      calc _ ≤ (1 : ℝ) * 2 ^ b * b := by gcongr
        _ = (2 : ℝ) ^ b * b * 1 := by ring
        _ ≤ _ := by gcongr
    · change z * 2 ^ b * Real.logb 2 b ≤ _
      calc _ ≤ 1 * 2 ^ b * (b : ℝ) := by gcongr
        _ = _ := by ring

private theorem output_slack {η : ℝ} (hη : η < 1) {b : ℕ} (hb : 4 ≤ b)
    (hbη : 3 / (1 - η) ≤ (b : ℝ)) :
    Real.log (1 + 2 ^ b * (b : ℝ)) ≤ (1 - η) * 2 ^ b * Real.log 2 := by
  have hm := Thm7.real_sq_le_two_pow hb
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hM : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
  have h₁ : (1 : ℝ) + 2 ^ b * b ≤ ((2 : ℝ) ^ b) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) + b ≤ 2 ^ b by nlinarith)
      (show (0 : ℝ) ≤ 2 ^ b by positivity)]
  have h₂ : 2 * (b : ℝ) ≤ (1 - η) * 2 ^ b := by
    rw [div_le_iff₀ (by linarith)] at hbη
    nlinarith [mul_le_mul_of_nonneg_right hbη (Nat.cast_nonneg b),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ 1 - η by linarith)]
  refine (Real.log_le_log (by positivity) h₁).trans ?_
  rw [Real.log_pow, Real.log_pow]
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (Real.log_pos one_lt_two).le

private theorem exponent_bounds {ε κ D N : ℝ} {b : ℕ} (hε : 0 < ε) (he : ε < 1)
    (hκ : 0 < κ) (hD : 1 ≤ D) (hb : (2 : ℝ) ≤ b) (hM : (2 : ℝ) ^ b ≤ N)
    (hN : N ≤ D * 2 ^ b) (h4 : D / κ ≤ ((2 : ℝ) ^ b) ^ (ε / 2))
    (h5 : D / κ ≤ (2 : ℝ) ^ ((b : ℝ) ^ (ε / 2) / 4))
    (hhalf : 2 ≤ (b : ℝ) ^ (ε / 2)) (hs : 1 / ε ≤ (b : ℝ) ^ (1 - ε)) (five : Bool) :
    ((2 : ℝ) ^ b) ^ (1 - ε) ≤ N ^ (1 - ε) ∧ N ^ (1 - ε) ≤ rate five ε N ∧
    exponent five κ (ε / 2) b ≤ -rate five ε N := by
  have h₁ : 0 < N := lt_of_lt_of_le (by positivity) hM
  have h₂ : 0 < D := by linarith
  have he' : 0 < 1 - ε := by linarith
  refine ⟨Real.rpow_le_rpow (by positivity) hM he'.le, ?_⟩
  cases five
  · refine ⟨le_rfl, ?_⟩
    change -κ * ((2 : ℝ) ^ b) ^ (1 - ε / 2) ≤ -(N ^ (1 - ε))
    rw [neg_mul, neg_le_neg_iff]
    calc N ^ (1 - ε) ≤ (D * 2 ^ b) ^ (1 - ε) := Real.rpow_le_rpow h₁.le hN he'.le
      _ = D ^ (1 - ε) * ((2 : ℝ) ^ b) ^ (1 - ε) := Real.mul_rpow h₂.le (by positivity)
      _ ≤ D * ((2 : ℝ) ^ b) ^ (1 - ε) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le hD (show 1 - ε ≤ 1 by linarith)
      _ ≤ (((2 : ℝ) ^ b) ^ (ε / 2) * κ) * ((2 : ℝ) ^ b) ^ (1 - ε) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp h4) (by positivity)
      _ = _ := by
        rw [mul_comm _ κ, mul_assoc, ← Real.rpow_add (by positivity)]
        congr 2; ring
  · have hlog : (b : ℝ) ≤ Real.logb 2 N := by
      have h := Real.logb_le_logb_of_le one_lt_two (by positivity) hM
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    have hl : 0 < Real.logb 2 N := by linarith
    change N ^ (1 - ε) ≤ N / (2 : ℝ) ^ ((Real.logb 2 N) ^ ε) ∧
      -κ * 2 ^ b / (2 : ℝ) ^ ((b : ℝ) ^ (ε / 2)) ≤ -(N / (2 : ℝ) ^ ((Real.logb 2 N) ^ ε))
    constructor
    · have h₃ : (Real.logb 2 N) ^ ε ≤ Real.logb 2 N * ε := by
        have h := (div_le_iff₀ hε).mp (hs.trans (Real.rpow_le_rpow (by positivity) hlog he'.le))
        have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (Real.logb 2 N) ^ ε by positivity)
        rw [← mul_assoc, ← Real.rpow_add hl, show ε + (1 - ε) = 1 by ring, Real.rpow_one,
          mul_one] at h'
        exact h'
      rw [Real.rpow_sub h₁, Real.rpow_one]
      apply div_le_div_of_nonneg_left h₁.le (by positivity)
      calc _ ≤ (2 : ℝ) ^ (Real.logb 2 N * ε) := Real.rpow_le_rpow_of_exponent_le one_le_two h₃
        _ = _ := by rw [Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) h₁]
    · rw [neg_mul, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : (b : ℝ) ^ (ε / 2) / 4 + (b : ℝ) ^ (ε / 2) ≤ (Real.logb 2 N) ^ ε := by
        refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hlog hε.le)
        rw [show ε = ε / 2 + ε / 2 by ring]
        rw [show (ε / 2 + ε / 2) / 2 = ε / 2 by ring, Real.rpow_add (by linarith : (0 : ℝ) < b)]
        nlinarith
      calc _ ≤ (D * 2 ^ b) * (2 : ℝ) ^ ((b : ℝ) ^ (ε / 2)) := by gcongr
        _ ≤ (((2 : ℝ) ^ ((b : ℝ) ^ (ε / 2) / 4) * κ) * 2 ^ b) *
            (2 : ℝ) ^ ((b : ℝ) ^ (ε / 2)) := by
              have := (div_le_iff₀ hκ).mp h5
              gcongr
        _ = κ * 2 ^ b * (2 : ℝ) ^ ((b : ℝ) ^ (ε / 2) / 4 + (b : ℝ) ^ (ε / 2)) := by
              rw [Real.rpow_add two_pos]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hpow)
          (by positivity)

/-- The constants work for both possible input sizes, uniformly over all balanced B. -/
theorem scales (five : Bool) {ε η C ζ κ : ℝ} (hε : 0 < ε) (he : ε < 1) (hη : η < 1)
    (hC : 0 < C) (hz : 0 < ζ) (hκ : 0 < κ) :
    ∃ δ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ, (B : ℝ) ≤ C * 2 ^ b / b → ∀ masked : Bool,
      let N : ℝ := inputBits masked b B
      δ * price five N ≤ allowance five ζ b ∧ δ * price five N ≤ 2 ^ b * b ∧
      Real.log (1 + 2 ^ b * (b : ℝ)) ≤ (1 - η) * 2 ^ b * Real.log 2 ∧
      ((2 : ℝ) ^ b) ^ (1 - ε) ≤ N ^ (1 - ε) ∧ N ^ (1 - ε) ≤ rate five ε N ∧
      exponent five κ (ε / 2) b ≤ -rate five ε N := by
  let D := 1 + 2 * C
  have hD : 1 ≤ D := by unfold D; linarith
  have hD' : 0 < D := by linarith
  refine ⟨min ζ 1 / (2 * D), by positivity, ?_⟩
  rw [← eventually_atTop]
  have ht (r : ℝ) (hr : 0 < r) : Tendsto (fun b : ℕ => (b : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, d4n_eventually_logb_le 1,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop D,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (3 / (1 - η)),
    d4n_eventually_pow_le (ε / 2) (by positivity) (D / κ) 0,
    d5n_eventually_poly_le_x (ε / 2) (by positivity) (D / κ) 0,
    (ht (ε / 2) (by positivity)).eventually_ge_atTop 2,
    (ht (1 - ε) (by linarith)).eventually_ge_atTop (1 / ε)] with b hb hl hd hηb h4 h5 hr hs
  intro B hB masked
  rw [one_mul] at hl
  rw [pow_zero, mul_one] at h4 h5
  obtain ⟨hm, hn⟩ := length_bounds (by omega : 2 ≤ b) masked hB
  obtain ⟨h₁,h₂⟩ := price_bounds (by omega : 2 ≤ b) hz hD hm hn hd hl five
  exact ⟨h₁, h₂, output_slack hη hb hηb, exponent_bounds hε he hκ hD
    (by exact_mod_cast (show 2 ≤ b by omega)) hm hn h4 h5 hr hs five⟩

/-- Uniform little-o estimate: one threshold for all admissible B and both laws. -/
theorem advantage_scale {ε C : ℝ} (hε : 0 < ε) (he : ε < 1) (hC : 0 < C) :
    ∀ c > (0 : ℝ), ∀ᶠ b : ℕ in atTop, ∀ B : ℕ, (B : ℝ) ≤ C * 2 ^ b / b → ∀ masked : Bool,
      (inputBits masked b B : ℝ) ^ (1 - ε) ≤ c * ((2 : ℝ) ^ b) ^ (1 - ε / 2) := by
  intro c hc
  obtain ⟨_,_,m,h⟩ := scales false hε he (show (1 : ℝ) / 2 < 1 by norm_num) hC one_pos hc
  filter_upwards [eventually_ge_atTop m] with b hb
  intro B hB masked
  have h' := (h b hb B hB masked).2.2.2.2.2
  change -c * ((2 : ℝ) ^ b) ^ (1 - ε / 2) ≤ -((inputBits masked b B : ℝ) ^ (1 - ε)) at h'
  rwa [neg_mul, neg_le_neg_iff] at h'

end
end SelectiveLookup.Wire

#print axioms SelectiveLookup.Wire.advantage_scale
#print axioms SelectiveLookup.Wire.length_bounds
