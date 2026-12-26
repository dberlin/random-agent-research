module

public import LookupExact

@[expose] public section

namespace PrimeLookup

open Filter Finset
open scoped Topology

/-- The odd number of addresses and the total input length in Theorem 1. -/
def lookupBlocks (b : ℕ) : ℕ := 2 * (2 ^ b / (2 * b)) + 1

def lookupSize (b : ℕ) : ℕ := 2 ^ b + lookupBlocks b * b

noncomputable def lookupCost (b r : ℕ) : ℝ :=
  lookupBlocks b * ((2 : ℝ) ^ b) ^ (1 / (r : ℝ))

/-- The scale in terms of total input length, with the paper's binary logarithm. -/
noncomputable def lookupScale (b r : ℕ) : ℝ :=
  (lookupSize b : ℝ) ^ (1 + 1 / (r : ℝ)) / Real.logb 2 (lookupSize b)

variable {b r : ℕ}

private theorem length_over_table : Tendsto (fun b : ℕ => (b : ℝ) / 2 ^ b) atTop (𝓝 0) := by
  simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)

theorem lookupBlocks_tendsto : Tendsto lookupBlocks atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  have h := length_over_table.const_mul (k * 2 : ℝ)
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop 0, h.eventually_lt_const zero_lt_one] with b hb hsmall
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, mul_assoc] at hsmall
  have hdiv : k ≤ 2 ^ b / (2 * b) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
    exact_mod_cast hsmall.le)
  unfold lookupBlocks
  omega

/-- Rounding the block count changes the address length by at most one block. -/
theorem lookupBlocks_rounding (hb : 0 < b) :
    2 ^ b < lookupBlocks b * b + b ∧ lookupBlocks b * b ≤ 2 ^ b + b := by
  have h := Nat.lt_mul_div_succ (2 ^ b) (show 0 < 2 * b by positivity)
  have h' := Nat.mul_div_le (2 ^ b) (2 * b)
  unfold lookupBlocks
  constructor <;> linarith only [h, h']

private theorem address_ratio :
    Tendsto (fun b : ℕ => (lookupBlocks b : ℝ) * b / 2 ^ b) atTop (𝓝 1) := by
  have hlo := length_over_table.const_sub 1
  have hhi := length_over_table.const_add 1
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_gt_atTop 0] with b hb
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast (lookupBlocks_rounding hb).1.le
  · filter_upwards [eventually_gt_atTop 0] with b hb
    rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (by positivity), one_mul, sub_le_iff_le_add]
    exact_mod_cast (lookupBlocks_rounding hb).2

theorem lookupSize_ratio :
    Tendsto (fun b : ℕ => (lookupSize b : ℝ) / 2 ^ b) atTop (𝓝 2) := by
  have h := address_ratio.const_add 1
  rw [one_add_one_eq_two] at h
  apply h.congr'
  filter_upwards with b
  simp only [lookupSize, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, add_div,
    div_self (by positivity : (2 : ℝ) ^ b ≠ 0)]

private theorem log_ratio :
    Tendsto (fun b : ℕ => Real.logb 2 (lookupSize b) / b) atTop (𝓝 1) := by
  have h := ((lookupSize_ratio.logb (b := 2) (by norm_num)).div_atTop
    tendsto_natCast_atTop_atTop).add_const 1
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hn : 0 < (lookupSize b : ℝ) := by unfold lookupSize; positivity
  have htwo : Real.logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [Real.logb_div hn.ne' (by positivity), Real.logb_pow, htwo, mul_one, sub_div,
    div_self (by positivity : (b : ℝ) ≠ 0), sub_add_cancel]

/-- The sharp conversion factor, before relaxing to two constant inequalities. -/
theorem lookupScale_limit (r : ℕ) :
    Tendsto (fun b => lookupCost b r / lookupScale b r) atTop
      (𝓝 (1 / (2 : ℝ) ^ (1 + 1 / (r : ℝ)))) := by
  have h := (address_ratio.mul log_ratio).div
    (lookupSize_ratio.rpow_const (p := 1 + 1 / (r : ℝ)) (Or.inl (by norm_num))) (by positivity)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hn : 0 < (lookupSize b : ℝ) := by unfold lookupSize; positivity
  have hm : 0 < (2 : ℝ) ^ b := by positivity
  unfold lookupCost lookupScale
  rw [Pi.div_apply, Real.div_rpow hn.le hm.le, Real.rpow_add hm, Real.rpow_one,
    div_div_eq_mul_div, div_div_eq_mul_div]
  field_simp

theorem lookupScale_bounds (r : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b in atTop,
      c * lookupScale b r ≤ lookupCost b r ∧ lookupCost b r ≤ C * lookupScale b r := by
  let K := 1 / (2 : ℝ) ^ (1 + 1 / (r : ℝ))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K / 2, K + 1, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (lookupScale_limit r).eventually_const_lt (half_lt_self hK),
    (lookupScale_limit r).eventually_lt_const (lt_add_one K)] with b hb hlo hhi
  have hn : 1 < (lookupSize b : ℝ) := by
    have h : b < 2 ^ b := Nat.lt_two_pow_self
    exact_mod_cast (show 1 < lookupSize b by unfold lookupSize; omega)
  have hs : 0 < lookupScale b r := div_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.logb_pos (by norm_num) hn)
  exact ⟨(le_div_iff₀ hs).mp hlo.le, (div_le_iff₀ hs).mp hhi.le⟩

/-- The two rounding estimates used to charge the table and the chunk indicators.
They also hold when some chunks are empty. -/
private theorem chunk_rounding (b : ℕ) (hr : 1 ≤ r) :
    (b : ℝ) ≤ r * ((2 : ℝ) ^ b) ^ (1 / (r : ℝ)) ∧
    (2 : ℝ) ^ (b ⌈/⌉ r) ≤ 2 * ((2 : ℝ) ^ b) ^ (1 / (r : ℝ)) := by
  have hq : (2 : ℝ) ^ (b / r) ≤ ((2 : ℝ) ^ b) ^ (1 / (r : ℝ)) := by
    rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self b r
  have h := Nat.lt_mul_div_succ b hr
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by positivity))
    exact_mod_cast h.le.trans (Nat.mul_le_mul_left r (Nat.succ_le_iff.mpr Nat.lt_two_pow_self))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_comm, ← pow_succ]
    apply pow_le_pow_right₀ (by norm_num)
    rw [Nat.ceilDiv_eq_add_pred_div, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hr]
    linarith only [h, Nat.sub_le (b + r) 1]

/-- An explicit uniform constant for the ceiling bound on bottom-output wires. -/
theorem chunkedWire_bound (hb : 0 < b) (hr : 1 ≤ r) :
    (2 : ℝ) ^ b + (lookupBlocks b : ℝ) * r * 2 ^ (b ⌈/⌉ r) ≤ 4 * r * lookupCost b r := by
  obtain ⟨hw, hc⟩ := chunk_rounding b hr
  have hm : (2 : ℝ) ^ b ≤ 2 * lookupBlocks b * b := by
    have hb' : b ≤ lookupBlocks b * b := Nat.le_mul_of_pos_left b (by unfold lookupBlocks; omega)
    exact_mod_cast (show 2 ^ b ≤ 2 * lookupBlocks b * b by
      linarith only [(lookupBlocks_rounding hb).1, hb'])
  unfold lookupCost
  linarith only [hm, mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ 2 * lookupBlocks b),
    mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ lookupBlocks b * (r : ℝ))]

theorem chunkedWireCount (hb : 0 < b) (hr : 1 ≤ r) :
    (Fintype.card (Σ _ : Chunks.Signal (Fin (lookupBlocks b)) b r, Unit) : ℝ) ≤
      4 * r * lookupCost b r := by
  have h := Chunks.wireCount_le (Fin (lookupBlocks b)) b r
  rw [Fintype.card_fin] at h
  exact le_trans (by exact_mod_cast h) (chunkedWire_bound hb hr)

/-- Charging by chunk width instead of the number of chunks bounds the actual
literal pins by five times the table size to the power `1 + 1/r`. -/
theorem chunkedPins_bound (hb : 0 < b) (hr : 1 ≤ r) :
    ((∑ e : Σ _ : Chunks.Signal (Fin (lookupBlocks b)) b r, Unit,
        (Chunks.wire hr e).pinCount : ℕ) : ℝ) ≤ 5 * ((2 : ℝ) ^ b) ^ (1 + 1 / (r : ℝ)) := by
  have hw : (∑ j : Fin r, Chunks.width b j * 2 ^ Chunks.width b j) ≤ b * 2 ^ (b ⌈/⌉ r) := by
    calc
      _ ≤ ∑ j : Fin r, Chunks.width b j * 2 ^ (b ⌈/⌉ r) :=
        sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (Chunks.width_le b j))
      _ = _ := by rw [← sum_mul, Chunks.sum_width b hr]
  have hB : lookupBlocks b * b ≤ 2 * 2 ^ b := by
    have h : b < 2 ^ b := Nat.lt_two_pow_self
    have := (lookupBlocks_rounding hb).2
    omega
  have h := Nat.mul_le_mul_left (lookupBlocks b) hw
  rw [← mul_assoc] at h
  have hcost := h.trans (Nat.mul_le_mul_right _ hB)
  rw [Chunks.inputCount _ _ hr, Fintype.card_fin, Real.rpow_add (by positivity), Real.rpow_one]
  refine le_trans (b := (2 : ℝ) ^ b + 2 * 2 ^ b * 2 ^ (b ⌈/⌉ r))
    (by exact_mod_cast Nat.add_le_add_left hcost (2 ^ b)) ?_
  have hc := (chunk_rounding b hr).2
  have h1 : 1 ≤ ((2 : ℝ) ^ b) ^ (1 / (r : ℝ)) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 ^ b),
    mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ b)]

/-- The degree-zero construction uses exactly `B M` wires and `(b+1) B M` pins. -/
theorem directCosts (b : ℕ) :
    (Fintype.card (Σ _ : Direct.Signal (Fin (lookupBlocks b)) b, Unit) : ℝ) = lookupCost b 1 ∧
    ((∑ e : Σ _ : Direct.Signal (Fin (lookupBlocks b)) b, Unit,
        (Direct.wire e).pinCount : ℕ) : ℝ) = (b + 1 : ℝ) * lookupCost b 1 := by
  simp only [Direct.wireCount, Direct.inputCount, Fintype.card_fin, lookupCost, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, div_one, Real.rpow_one, true_and]
  ring

end PrimeLookup
