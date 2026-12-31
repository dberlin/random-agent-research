module

public import ErasureSpace

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Erasure
open Slot Filter Topology

theorem depth_limit : Tendsto depth atTop atTop := by
  apply tendsto_atTop.2
  intro d
  filter_upwards [eventually_ge_atTop (2^(2^d):ℕ)] with N h
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.le_log_of_pow_le (by decide : 1 < 2) h)

theorem groups_limit : Tendsto groups atTop atTop := by
  apply tendsto_atTop.2
  intro d
  filter_upwards [depth_limit.eventually (eventually_ge_atTop 16),eventually_ge_atTop (2^d:ℕ)]
    with N large h
  have a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (h.trans ((Nat.le_self_pow (by decide : 8 ≠ 0) N).trans (label_bound N)))
  have b := (group_bound large).1
  omega

lemma width_limit : Tendsto (fun N => groups N ^ (plan N).length) atTop atTop := by
  apply tendsto_atTop.2
  intro d
  filter_upwards [depth_limit.eventually (eventually_ge_atTop 16),groups_limit.eventually
    (eventually_ge_atTop d)] with N large h
  exact h.trans (Nat.le_self_pow (plan_spec large).1.ne' _)

lemma vanishes {R : ℕ → ℕ} (h : ∀ N, 32 ≤ depth N → R N ≤ slotReserve N) :
    Tendsto (fun N => (R N:ℝ) / N) atTop (𝓝 0) := by
  have hg : Tendsto (fun N => (groups N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp groups_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg.inv_tendsto_atTop
    (Eventually.of_forall (fun _ => by positivity))
  filter_upwards [depth_limit.eventually (eventually_ge_atTop 32)] with N large
  have q := (Nat.mul_le_mul_left (groups N) (h N large)).trans (space large).2.2
  have n : 0 < N := lt_of_lt_of_le (by decide) (base_size (by omega : 16 ≤ depth N))
  have k : 0 < groups N := by unfold groups; positivity
  change (R N:ℝ) / N ≤ (groups N:ℝ)⁻¹
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast q

/-- The three manuscript little-o assertions for the very same plan. -/
theorem reserve_limits : Tendsto (fun N => (reserve N:ℝ) / N) atTop (𝓝 0) ∧
    Tendsto (fun N => (exactReserve N:ℝ) / N) atTop (𝓝 0) ∧
    Tendsto (fun N => (slotReserve N:ℝ) / N) atTop (𝓝 0) :=
  ⟨vanishes (R:=reserve) fun _ h => (space h).1.trans (space h).2.1,
    vanishes (R:=exactReserve) fun _ h => (space h).2.1,vanishes (R:=slotReserve) fun _ _ => le_rfl⟩

theorem eventually_regime {ε : ℝ} (lo : 0 ≤ ε) (hi : ε < 1) :
    ∀ᶠ N : ℕ in atTop, regime N ε := by
  have hg : Tendsto (fun N => (groups N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp groups_limit
  have h : Tendsto (fun N => ε * (1 + 1/(groups N:ℝ)^2)) atTop (𝓝 ε) := by
    simpa only [Pi.inv_apply,one_div,inv_pow,zero_pow (by decide : 2 ≠ 0),add_zero,mul_one] using
      ((hg.inv_tendsto_atTop.pow 2).const_add 1).const_mul ε
  exact (h.eventually (gt_mem_nhds hi)).mono (fun _ b => ⟨lo,b⟩)

end PartialComposition.Secret.Linear.Erasure
