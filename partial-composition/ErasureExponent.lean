module

public import ErasureHeight
public import LinearTranscript

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Erasure
open Filter Topology
variable {N : ℕ}

lemma bit_floor (large : 16 ≤ depth N) : depth N ≤ bits N := by
  have l := Nat.log_mono_right (b:=2) (Nat.le_self_pow (by decide : 8 ≠ 0) N)
  have g := (group_bound large).1
  have c := Nat.log_le_clog 2 (N^8)
  have m : Nat.log 2 N ≤ groups N := by unfold labels at g; omega
  have b := Nat.log_mono_right (b:=2) m
  rwa [groups,Nat.log_pow (by decide)] at b

theorem width_power (large : 32 ≤ depth N) : (groups N ^ (plan N).length) ^ depth N ≤ N := by
  rw [groups,← pow_mul,← pow_mul,← Nat.mul_assoc,Nat.mul_comm _ (depth N)]
  exact power_bound (by omega) (width_exponent large)

lemma log_width (N : ℕ) : Nat.log 2 (groups N ^ (plan N).length) = bits N * (plan N).length := by
  rw [groups,← pow_mul,Nat.log_pow (by decide)]

lemma log_threshold (large : 16 ≤ depth N) :
    Nat.log 2 (threshold N) + 2 * (plan N).length = Nat.log 2 (groups N ^ (plan N).length) := by
  have ge : 2 ≤ bits N := by have := bit_floor large; omega
  have e : groups N / 4 = 2^(bits N - 2) := by
    have a : groups N = 2^(bits N - 2) * 4 := by
      change 2^bits N = 2^(bits N - 2) * 2^2
      rw [← pow_add,Nat.sub_add_cancel ge]
    rw [a,Nat.mul_div_cancel _ (by decide)]
  rw [threshold,e,← pow_mul,Nat.log_pow (by decide),log_width,← Nat.add_mul,Nat.sub_add_cancel ge]

/-- Binary logarithms are taken with floors as for the actual schedule. -/
theorem subpower : Tendsto
    (fun N => (Nat.log 2 (groups N ^ (plan N).length):ℝ) / Nat.log 2 N) atTop (𝓝 0) := by
  have high : Tendsto (fun N => (depth N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp depth_limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high.inv_tendsto_atTop
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [depth_limit.eventually (eventually_ge_atTop 32)] with N large
  have pos : 0 < Nat.log 2 N := Nat.log_pos (by decide)
    ((by decide : 2 ≤ 2^51).trans (base_size (by omega : 16 ≤ depth N)))
  have d : 0 < depth N := by omega
  change (Nat.log 2 (groups N ^ (plan N).length):ℝ) / Nat.log 2 N ≤ (depth N:ℝ)⁻¹
  rw [log_width,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast (width_exponent large).trans (Nat.sub_le (Nat.log 2 N) 67)

/-- The logarithmic loss of the quarter-distance bound is exactly 2h. -/
theorem threshold_rate : Tendsto
    (fun N => (Nat.log 2 (threshold N):ℝ) / Nat.log 2 (groups N ^ (plan N).length)) atTop (𝓝 1) := by
  have high : Tendsto (fun N => (bits N:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop.2
    intro k
    filter_upwards [depth_limit.eventually (eventually_ge_atTop (k+16))] with N h
    exact (show k ≤ depth N by omega).trans (bit_floor (by omega))
  have h : Tendsto (fun N => 1 - 2/(bits N:ℝ)) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero,sub_zero] using
      (high.inv_tendsto_atTop.const_mul (2:ℝ)).const_sub 1
  refine h.congr' ?_
  filter_upwards [depth_limit.eventually (eventually_ge_atTop 16)] with N large
  have b : 0 < bits N := lt_of_lt_of_le (by omega) (bit_floor large)
  have m := (plan_spec large).1
  have e := log_threshold large
  rw [log_width] at e ⊢
  have q : (Nat.log 2 (threshold N):ℝ) + 2 * (plan N).length = (bits N:ℝ) * (plan N).length := by
    exact_mod_cast e
  rw [Nat.cast_mul,eq_sub_of_add_eq q,sub_div,div_self (by positivity),
    mul_div_mul_right _ _ (by positivity)]

end PartialComposition.Secret.Linear.Erasure
