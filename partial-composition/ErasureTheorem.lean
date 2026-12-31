module

public import ErasurePrinted

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Erasure
open Slot Unbounded Filter Topology

/-- Even the smallest of the three erasure budgets has log-rate one. -/
theorem exponent_rate :
    Tendsto (fun N => ((N-slotReserve N:ℕ):ℝ)/N) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub reserve_limits.2.2
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [depth_limit.eventually (eventually_ge_atTop 32),eventually_ge_atTop 1]
    with N large pos
  have k : 0 < groups N := by unfold groups; positivity
  have r := (Nat.le_mul_of_pos_left (slotReserve N) k).trans (space large).2.2
  have ne : (N:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub r,sub_div,div_self ne]

lemma eventually_room {α : ℝ} (ha : 0 ≤ α) (lt : α < 1) :
    ∀ᶠ N : ℕ in atTop, 2^⌊α*(N:ℝ)⌋₊ < (2:ℕ)^(N-slotReserve N) := by
  filter_upwards [exponent_rate.eventually (lt_mem_nhds lt),eventually_ge_atTop 1] with N gap pos
  have h : α < ((N-slotReserve N:ℕ):ℝ)/N := gap
  have f := (Nat.floor_le (show 0 ≤ α*(N:ℝ) by positivity)).trans_lt
    ((lt_div_iff₀ (by positivity : (0:ℝ) < N)).mp h)
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by exact_mod_cast f)

/-- Fix any constant accuracy strictly below one. Eventually every erasure
    set of the stated size, even one chosen after the printer is known,
    leaves both degrees growing, with the claimed half-width lower bound
    for approximation. The global bounded-degree claim is explicitly for
    the original promise, not for an arbitrary restriction of its domain. -/
theorem robust {ε α : ℝ} (lo : 0 ≤ ε) (hi : ε < 1) (ha : 0 ≤ α) (lt : α < 1) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ h : 16 ≤ depth N,
      N < 2^68 * bdeg (emitted h).promise ∧
      ∀ E : Finset (Cube (Fin N)), E.card ≤ 2^⌊α*(N:ℝ)⌋₊ →
        let F := erased h E
        let s := sdeg (ordinary _) F
        let u := udeg (ordinary _) F
        d ≤ s ∧ 2 * Width N ≤ 11*s ∧ (Plenty N → Width N ≤ 2*s) ∧
          s ≤ u ε ∧ Width N ≤ 2*u ε ∧ u ε ≤ u 0 ∧ u 0 ≤ Width N := by
  filter_upwards [depth_limit.eventually (eventually_ge_atTop 32),eventually_room ha lt,
    eventually_regime lo hi,width_limit.eventually (eventually_ge_atTop (11*d))]
    with N large room acc size
  obtain ⟨hard,all⟩ := printed large
  refine ⟨by omega,hard,fun E he => ?_⟩
  obtain ⟨bounds,_,_,lower⟩ := all E
  obtain ⟨s,p,q⟩ := lower (he.trans_lt room)
  obtain ⟨su,upper⟩ := bounds ε lo hi
  have w : 11*d ≤ Width N := size
  exact ⟨by omega,s,p,su,q ε acc,upper⟩

end PartialComposition.Secret.Linear.Erasure
