module

public import Depth4Numerics

/-! # Lemma 4: simultaneous price, load, and selection estimates

The exposure price threshold is fixed before the balance constant and the
requested exponential rate. The same cutoffs work down to `k = M^α`. -/
set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup
open Filter Real
noncomputable section

namespace Lemma4Numerics

private theorem price_estimate {γ c K α : ℝ} {b B t : ℕ}
    (hγ : 0 < γ) (hc : 0 < c) (hb : 0 < (b : ℝ))
    (hB : c * (2 : ℝ)^b / b ≤ B)
    (ht : 8 * γ * B * b < (t : ℝ) + 1)
    (hp : (K+2) / (γ*c) ≤ ((2 : ℝ)^b)^(1-α)) (ha : 0 < α) :
    exp (γ * B * b) * ((1 + exp (-1)) / 2) ^ t ≤ exp (-K * ((2 : ℝ)^b)^α - 1) := by
  have h1 : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have hbase : (1 + exp (-1)) / 2 ≤ exp (-1/4) := by linarith [Real.add_one_le_exp (-1/4)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase t)
    (exp_pos (γ * B * b)).le).trans
  rw [← exp_nat_mul,← exp_add,Real.exp_le_exp]
  have hpow : 1 ≤ ((2 : ℝ)^b)^α := Real.one_le_rpow (one_le_pow₀ one_le_two) ha.le
  have h := mul_le_mul_of_nonneg_right hp (zero_le_one.trans hpow)
  rw [← Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ hb] at hB
  linarith [mul_le_mul_of_nonneg_left hB hγ.le]

private theorem load_estimate {α η c K : ℝ} {b B r : ℕ}
    (ha : 0 < α) (hc : 0 < c) (hK : 0 < K) (hb : 1 ≤ (b : ℝ))
    (hB : c * (2 : ℝ)^b / b ≤ B)
    (hr : (2 : ℝ)^r ≤ ((2 : ℝ)^b)^η)
    (hp : 4*(K+2)/c * (b : ℝ)^2 ≤ ((2 : ℝ)^b)^(1-α-η)) :
    (2 : ℝ)^b * exp (-(B : ℝ) / (4 * 2^r)) ≤ exp (-K * ((2 : ℝ)^b)^α - 1) := by
  have hb' : 0 < (b : ℝ) := by linarith
  have hpow : 1 ≤ ((2 : ℝ)^b)^α := Real.one_le_rpow (one_le_pow₀ one_le_two) ha.le
  have hlog : log ((2 : ℝ)^b) ≤ b := by
    rw [Real.log_pow]
    exact mul_le_of_le_one_right hb'.le (by linarith [Real.log_le_sub_one_of_pos two_pos])
  have hmass : log ((2 : ℝ)^b) + K * ((2 : ℝ)^b)^α + 1 ≤
      (K+2) * b * ((2 : ℝ)^b)^α := by
    have h₁ := le_mul_of_one_le_right hb'.le hpow
    have h₂ := le_mul_of_one_le_left (zero_le_one.trans hpow) hb
    linarith [mul_le_mul_of_nonneg_left h₂ hK.le]
  have hm := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ ((2 : ℝ)^b)^η * ((2 : ℝ)^b)^α by positivity)
  have hprod : ((2 : ℝ)^b)^(1-α-η) * (((2 : ℝ)^b)^η * ((2 : ℝ)^b)^α) = 2^b := by
    rw [← mul_assoc,← Real.rpow_add (by positivity),sub_add_cancel,
      ← Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one]
  rw [hprod,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hc] at hm
  have hbound : (K+2) * b * ((2 : ℝ)^b)^α * (4 * 2^r) ≤ B := by
    apply le_trans _ hB
    rw [le_div_iff₀ hb']
    calc
      _ ≤ (K+2) * b * ((2 : ℝ)^b)^α * (4 * ((2 : ℝ)^b)^η) * b := by gcongr
      _ ≤ _ := by linarith
  have he : log ((2 : ℝ)^b) + K * ((2 : ℝ)^b)^α + 1 ≤ (B : ℝ) / (4 * 2^r) :=
    hmass.trans ((le_div_iff₀ (by positivity)).mpr hbound)
  calc
    _ = exp (log ((2 : ℝ)^b) + -(B : ℝ) / (4 * 2^r)) := by
      rw [Real.exp_add,Real.exp_log (by positivity)]
    _ ≤ _ := by rw [Real.exp_le_exp,neg_div]; linarith

private theorem two_tails {u v x : ℝ} (hu : u ≤ Real.exp (x-1)) (hv : v ≤ Real.exp (x-1)) :
    u + v ≤ Real.exp x := by
  calc
    _ ≤ 2 * Real.exp (x-1) := by linarith
    _ ≤ Real.exp 1 * Real.exp (x-1) := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,show 1 + (x-1) = x by ring]

end Lemma4Numerics

open Lemma4Numerics in
theorem lemma4_numerics (α : ℝ) (ha : 0 < α) (ha1 : α < 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ cutoff : ℕ → ℕ, ∀ c : ℝ, 0 < c → ∀ K : ℝ, 0 < K →
      ∀ᶠ b : ℕ in Filter.atTop, ∀ B k : ℕ, c * (2 : ℝ)^b / b ≤ B → ((2 : ℝ)^b)^α ≤ k →
      let r := cutoff b
      ∃ t : ℕ,
        r < b ∧ 2 * t ≤ (r+1) * B ∧ (2:ℝ)^r * Real.log ((2:ℝ)^b) ≤ 12 * k ∧
        Real.exp (γ * B * b) * ((1 + Real.exp (-1)) / 2) ^ t +
          (2:ℝ)^b * Real.exp (- (B : ℝ) / (4 * 2^r)) ≤ Real.exp (-K * ((2:ℝ)^b)^α) := by
  let η := min α (1-α) / 4
  have hη : 0 < η := div_pos (lt_min ha (by linarith)) (by norm_num)
  have hηa : η < α := by unfold η; linarith [min_le_left α (1-α)]
  have hηb : η < 1-α := by unfold η; linarith [min_le_right α (1-α)]
  let γ := η / 16
  have hγ : 0 < γ := by unfold γ; positivity
  refine ⟨γ,hγ,fun b => ⌊η * b⌋₊,?_⟩
  intro c hc K hK
  filter_upwards [eventually_ge_atTop 1,
    d4n_eventually_pow_le (1-α) (by linarith) ((K+2)/(γ*c)) 0,
    d4n_eventually_pow_le (1-α-η) (by linarith) (4*(K+2)/c) 2,
    d4n_eventually_pow_le (α-η) (by linarith) 1 1] with b hb hp hl hs
  intro B k hB hk
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb' : (0 : ℝ) < b := by linarith
  let r := ⌊η * b⌋₊
  let t := ⌊8 * γ * B * b⌋₊
  have hr : (r : ℝ) ≤ η * b := Nat.floor_le (by positivity)
  have hr' : η * b < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : (t : ℝ) ≤ 8 * γ * B * b := Nat.floor_le (by positivity)
  have ht' : 8 * γ * B * b < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hH : (2 : ℝ)^r ≤ ((2 : ℝ)^b)^η := by
    rw [← Real.rpow_natCast 2 r,← Real.rpow_natCast 2 b,← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  refine ⟨t,?_,?_,?_,?_⟩
  · exact (Nat.cast_lt (α := ℝ)).mp (hr.trans_lt
      (mul_lt_of_lt_one_left hb' (hηa.trans ha1)))
  · have htB := mul_le_mul_of_nonneg_right hr'.le (Nat.cast_nonneg (α := ℝ) B)
    unfold γ at ht
    have h : 2 * (t : ℝ) ≤ (r + 1 : ℝ) * B := by linarith
    exact_mod_cast h
  · rw [pow_one,one_mul] at hs
    have hlog : Real.log ((2 : ℝ)^b) ≤ b := by
      rw [Real.log_pow]
      exact mul_le_of_le_one_right hb'.le (by linarith [Real.log_le_sub_one_of_pos two_pos])
    calc
      _ ≤ (2 : ℝ)^r * b := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ ((2 : ℝ)^b)^η * ((2 : ℝ)^b)^(α-η) := mul_le_mul hH hs hb'.le (by positivity)
      _ = ((2 : ℝ)^b)^α := by rw [← Real.rpow_add (by positivity),show η+(α-η) = α by ring]
      _ ≤ 12 * k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [pow_zero,mul_one] at hp
    exact two_tails (price_estimate hγ hc hb' hB ht' hp ha)
      (load_estimate ha hc hK hb1 hB hH hl)

#print axioms lemma4_numerics
end
end SelectiveLookup
