module

public import ErasureExponent
public import RouteDegree
public import SignalFixed
public import PadTree
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Erasure
open LocalRead Filter Topology
variable {N : ℕ}

/-- Totalized only at dimensions where there is no legal schedule. -/
def least (N : ℕ) := sInf {d | ∃ h : 16 ≤ depth N, Recovers h d}

theorem recovers_iff (large : 16 ≤ depth N) (d : ℕ) : Recovers large d ↔ least N ≤ d := by
  let S : Set ℕ := {m | ∃ h : 16 ≤ depth N, Recovers h m}
  refine ⟨fun h => Nat.sInf_le (s:=S) ⟨large,h⟩,fun h => ?_⟩
  obtain ⟨_,rows,size,read⟩ := Nat.sInf_mem (s:=S) ⟨_,large,RecoveryBound.upper large⟩
  exact ⟨rows,size.trans h,read⟩

theorem range (large : 16 ≤ depth N) :
    threshold N ≤ least N ∧ least N ≤ groups N ^ (plan N).length ∧
      11^(plan N).length * least N ≤ 7^(plan N).length * groups N ^ (plan N).length := by
  have recov := (recovers_iff large (least N)).mpr le_rfl
  have up := (recovers_iff large _).mp (RecoveryBound.upper large)
  refine ⟨?_,up.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _),
    (Nat.mul_le_mul_left _ up).trans (RecoveryBound.fraction large)⟩
  exact (Nat.pow_le_pow_left (by omega : groups N / 4 ≤ 4*groups N/11+1) (plan N).length).trans
    ((Signal.product_floor large).trans (Signal.lower large recov))

/-- The exact least number of addresses is o(w) even though its
    binary-log exponent relative to w tends to one. -/
theorem recovery_rate :
    Tendsto (fun N => (least N:ℝ) / (groups N ^ (plan N).length:ℕ)) atTop (𝓝 0) ∧
    Tendsto (fun N => (Nat.log 2 (least N):ℝ) / Nat.log 2 (groups N ^ (plan N).length)) atTop (𝓝 1) := by
  constructor
  · have shrink := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 7/11) (by norm_num)).comp height_limit
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds shrink
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [depth_limit.eventually (eventually_ge_atTop 16)] with N large
    have g : 0 < groups N := by unfold groups; positivity
    change (least N:ℝ) / (groups N ^ (plan N).length:ℕ) ≤ (7/11:ℝ)^(plan N).length
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
    exact_mod_cast (range large).2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' threshold_rate tendsto_const_nhds ?_ ?_
  · filter_upwards [depth_limit.eventually (eventually_ge_atTop 16)] with N large
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.log_mono_right (range large).1)) (by positivity)
  filter_upwards [depth_limit.eventually (eventually_ge_atTop 16)] with N large
  have h := Nat.log_mono_right (b:=2) (range large).2.1
  have b : 0 < bits N := lt_of_lt_of_le (by omega) (bit_floor large)
  have k := (plan_spec large).1
  have pos : 0 < Nat.log 2 (groups N ^ (plan N).length) := by rw [log_width]; positivity
  exact (div_le_one (by positivity : (0:ℝ) < Nat.log 2 (groups N ^ (plan N).length))).mpr
    (Nat.cast_le.mpr h)

end PartialComposition.Secret.Linear.Erasure
