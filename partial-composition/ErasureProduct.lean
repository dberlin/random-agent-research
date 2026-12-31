module

public import ErasureRecovery
public import SignalBound

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Erasure
open Filter Topology
variable {N : ℕ}

/-- Product of the actual zero-slot minima; totalized below the schedule
    threshold only to state the limit on natural dimensions. -/
def localProduct (N : ℕ) :=
  if h : 16 ≤ depth N then Signal.cost (valid h) 0 (plan N) else 0

lemma product_gap (large : 16 ≤ depth N) :
    0 < localProduct N ∧ localProduct N ≤ least N ∧
    groups N * (least N - localProduct N) ≤ 32 * (plan N).length * localProduct N := by
  obtain ⟨lower,upper,ratio,close⟩ := Signal.sandwich large
  have p := (recovers_iff large _).mp upper
  have u := lower _ ((recovers_iff large _).mpr le_rfl)
  have r := (Nat.mul_le_mul_left (groups N - 16*(plan N).length) p).trans ratio
  have z := close 1 (by omega)
  rw [Nat.one_mul] at z
  have q := Nat.mul_le_mul_left (16*(plan N).length) (p.trans z)
  rw [← Nat.mul_assoc,show 16*(plan N).length*2 = 32*(plan N).length by omega] at q
  rw [Nat.sub_mul] at r
  rw [localProduct,dite_eq_left large,Nat.mul_sub]
  exact ⟨lt_of_lt_of_le (by positivity) (Signal.product_floor large),u,by omega⟩

theorem relative_price (large : 16 ≤ depth N) :
    1 ≤ (least N:ℝ) / localProduct N ∧
    (least N:ℝ) / localProduct N ≤ 1 + 32 * ((plan N).length:ℝ) / groups N := by
  obtain ⟨pos,le,gap⟩ := product_gap large
  have a : 0 < (localProduct N:ℝ) := by positivity
  have b : 0 < (groups N:ℝ) := by unfold groups; positivity
  refine ⟨(one_le_div a).mpr (by exact_mod_cast le),?_⟩
  rw [add_comm,← sub_le_iff_le_add,← div_self a.ne',← sub_div,div_le_div_iff₀ a b,mul_comm]
  rw [← Nat.cast_sub le]
  exact_mod_cast gap

private lemma room {d : ℕ} (large : 16 ≤ d) : d * (1 + 4*(d+1)) ≤ 2^d := by
  induction d, large using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ]; nlinarith [Nat.mul_le_mul_right d hd]

lemma height_fraction : Tendsto (fun N => ((plan N).length:ℝ)/groups N) atTop (𝓝 0) := by
  have high : Tendsto (fun N => (depth N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp depth_limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high.inv_tendsto_atTop
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [depth_limit.eventually (eventually_ge_atTop 16)] with N large
  have b := (Nat.mul_le_mul_left (depth N) (plan_spec large).2.1).trans (room large)
  have h : depth N * (plan N).length ≤ groups N := b.trans
    (Nat.pow_le_pow_right (by decide) (bit_floor large))
  have d : 0 < depth N := by omega
  have k : 0 < groups N := by unfold groups; positivity
  change ((plan N).length:ℝ)/groups N ≤ (depth N:ℝ)⁻¹
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast h

theorem product_rate : Tendsto (fun N => (least N:ℝ)/localProduct N) atTop (𝓝 1) := by
  have h := (height_fraction.const_mul (32:ℝ)).const_add 1
  rw [mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [depth_limit.eventually (eventually_ge_atTop 16)] with N large
    exact (relative_price large).1
  filter_upwards [depth_limit.eventually (eventually_ge_atTop 16)] with N large
  simpa only [mul_div_assoc] using (relative_price large).2

end PartialComposition.Secret.Linear.Erasure
