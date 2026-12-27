module

public import Depth5Numerics

/-! The exceptional mass is negligible at both Theorem 1 scales and at
any fixed sublinear power scale. All constants are chosen before `b,B`. -/
set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.ActiveMask
open Filter Real
noncomputable section

def scale4 (p : ℝ) (b : ℕ) : ℝ := ((2 : ℝ) ^ b) ^ p
def scale5 (ε : ℝ) (b : ℕ) : ℝ := 2 ^ b / (2 : ℝ) ^ ((b : ℝ) ^ ε)

def negligible (s : ℕ → ℝ) : Prop :=
  ∀ K c : ℝ, 0 < K → 0 < c → ∀ᶠ b : ℕ in atTop,
    K ≤ s b ∧ K * s b ≤ (c * 2 ^ b / b) / 20

theorem scale4_negligible {p : ℝ} (hp : 0 < p) (hp' : p < 1) : negligible (scale4 p) := by
  intro K c hK hc
  filter_upwards [d4n_eventually_pow_le p hp K 0,
    d4n_eventually_pow_le (1-p) (by linarith) (20*K/c) 1,
    eventually_ge_atTop 1] with b hl hu hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hc] at hu
  refine ⟨by simpa [scale4] using hl,?_⟩
  have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ scale4 p b by unfold scale4; positivity)
  unfold scale4 at h ⊢
  rw [mul_right_comm _ c,← Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one] at h
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ hb']; linarith

theorem scale5_negligible {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) : negligible (scale5 ε) := by
  intro K c hK hc
  have ht := ((tendsto_rpow_atTop (by linarith : 0 < 1 - ε)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [d4n_eventually_pow_le (1/2) (by norm_num) K 0,
    d5n_eventually_poly_le_x ε hε (20*K/c) 1, ht, eventually_ge_atTop 1] with b hl hu hb hb1
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
  have ht' : (2 : ℝ) ≤ (b : ℝ) ^ (1-ε) := hb
  have hhalf : (b : ℝ) ^ ε ≤ (b : ℝ) * (1/2) := by
    have h := mul_le_mul_of_nonneg_left ht' (show 0 ≤ (b : ℝ) ^ ε by positivity)
    rw [← Real.rpow_add hb',show ε + (1-ε) = 1 by ring,Real.rpow_one] at h
    linarith
  have hx : (2 : ℝ) ^ ((b : ℝ) ^ ε) ≤ ((2 : ℝ) ^ b) ^ (1/2 : ℝ) := by
    rw [← Real.rpow_natCast 2 b,← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hhalf
  have hxx : ((2 : ℝ) ^ b) ^ (1/2 : ℝ) * ((2 : ℝ) ^ b) ^ (1/2 : ℝ) = 2 ^ b := by
    rw [← Real.rpow_add (by positivity),show (1:ℝ)/2 + 1/2 = 1 by norm_num,Real.rpow_one]
  rw [pow_zero,mul_one] at hl
  unfold scale5
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul hl hx (by positivity) (by positivity)).trans_eq hxx
  · have hu' := hu.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (show (b : ℝ) ^ ε / 4 ≤ (b : ℝ) ^ ε by linarith [show 0 ≤ (b : ℝ)^ε by positivity]))
    rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hc] at hu'
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),
      div_mul_eq_mul_div,le_div_iff₀ hb']
    linarith [mul_le_mul_of_nonneg_right hu' (show 0 ≤ (2 : ℝ)^b by positivity)]

theorem absorb {s : ℕ → ℝ} (hs : negligible s) {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, ∀ B : ℕ, c * 2 ^ b / b ≤ B →
      exp (-(B : ℝ) / 20) + exp (-k * s b) ≤ exp (-(k / 2) * s b) := by
  filter_upwards [hs (k + 2/k) c (by positivity) hc] with b hb
  intro B hB
  have hp : 0 ≤ s b := le_trans (by positivity) hb.1
  have ht : k * s b ≤ (B : ℝ) / 20 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp).trans
      (hb.2.trans (by linarith))
  have ht' : 2 ≤ k * s b := by
    have : 2/k ≤ s b := by linarith [hb.1]
    rw [div_le_iff₀ hk] at this; linarith
  calc
    _ ≤ exp (-k * s b) + exp (-k * s b) := by gcongr; linarith
    _ = 2 * exp (-k * s b) := by ring
    _ ≤ exp (k / 2 * s b) * exp (-k * s b) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith [Real.add_one_le_exp (k / 2 * s b)]
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem split_power {a p c : ℝ} (ha : 0 < a) (hap : a < p) (hp : p < 1) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, ∀ B : ℕ, c * 2 ^ b / b ≤ B →
      exp (-(B : ℝ) / 20) + exp (-scale4 p b) < exp (-scale4 a b) := by
  filter_upwards [absorb (scale4_negligible (ha.trans hap) hp) one_pos hc,
    d4n_eventually_pow_le (p-a) (by linarith) 3 0] with b h hgap
  intro B hB
  have he := h B hB
  rw [neg_one_mul] at he
  apply he.trans_lt
  rw [Real.exp_lt_exp]
  rw [pow_zero,mul_one] at hgap
  have h := mul_le_mul_of_nonneg_right hgap (show 0 ≤ ((2 : ℝ) ^ b) ^ a by positivity)
  rw [← Real.rpow_add (by positivity),sub_add_cancel] at h
  unfold scale4
  linarith [show 0 < ((2 : ℝ) ^ b) ^ a by positivity]

end
end SelectiveLookup.ActiveMask
