module
public import IncrementEntropy

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

/-- Independent lower bounds for complementary sequences determine a common
limit for the first sequence and its normalized profile when the paired
bounds asymptotically exhaust the sum. -/
theorem profile_limit (F G : ℕ → ℝ) (A B : ℝ → Set ℝ) (R : ℝ → ℝ)
    (hfg : Tendsto (fun n => F n + G n) atTop (𝓝 (1/2)))
    (ha : ∀ u : ℝ, 0 < u → 0 ∈ A u) (hb : ∀ u : ℝ, 0 < u → 0 ∈ B u)
    (hF : ∀ u : ℝ, 0 < u → ∀ x ∈ A u, ∀ t : ℝ, t < x/u → ∀ᶠ n in atTop, t < F n)
    (hG : ∀ u : ℝ, 0 < u → ∀ x ∈ B u, ∀ t : ℝ, t < x/u → ∀ᶠ n in atTop, t < G n)
    (hR : Tendsto R atTop (𝓝 (1/2)))
    (ht : ∀ᶠ u in atTop, ∃ x ∈ A u, ∃ y ∈ B u, R u ≤ x/u + y/u) :
    ∃ r : ℝ, Tendsto F atTop (𝓝 r) ∧ Tendsto (fun u => sSup (A u)/u) atTop (𝓝 r) := by
  let slopes (C : ℝ → Set ℝ) : Set ℝ := {p | ∃ u : ℝ, 0 < u ∧ ∃ x ∈ C u, p = x/u}
  let S := slopes A
  let T := slopes B
  have hS : (0 : ℝ) ∈ S := ⟨1, one_pos, 0, ha 1 one_pos, (zero_div _).symm⟩
  have hT : (0 : ℝ) ∈ T := ⟨1, one_pos, 0, hb 1 one_pos, (zero_div _).symm⟩
  have lowerF : ∀ p ∈ S, ∀ t < p, ∀ᶠ n in atTop, t < F n := by
    rintro _ ⟨u, hu, x, hx, rfl⟩
    exact hF u hu x hx
  have lowerG : ∀ q ∈ T, ∀ t < q, ∀ᶠ n in atTop, t < G n := by
    rintro _ ⟨v, hv, y, hy, rfl⟩
    exact hG v hv y hy
  have pair : ∀ p ∈ S, ∀ q ∈ T, p + q ≤ 1/2 := by
    intro p hp q hq
    apply le_of_forall_lt_imp_le_of_dense
    intro z hz
    obtain ⟨w, hw, hwp⟩ := exists_between (sub_lt_iff_lt_add.mpr hz)
    apply ge_of_tendsto hfg
    filter_upwards [lowerF p hp w hwp, lowerG q hq (z-w) (by linarith)] with n hn hn'
    linarith
  have bS : BddAbove S := ⟨1/2, fun p hp => by simpa using pair p hp 0 hT⟩
  have bT : BddAbove T := ⟨1/2, fun q hq => by simpa using pair 0 hS q hq⟩
  have hsum : sSup S + sSup T = 1/2 := by
    apply le_antisymm
    · refine le_sub_iff_add_le.mp (csSup_le ⟨0, hS⟩ fun p hp => ?_)
      refine le_sub_iff_add_le.mpr (le_sub_iff_add_le'.mp (csSup_le ⟨0, hT⟩ fun q hq => ?_))
      exact le_sub_iff_add_le'.mpr (pair p hp q hq)
    · apply le_of_tendsto hR
      filter_upwards [eventually_gt_atTop (0 : ℝ), ht] with u hu h
      obtain ⟨x, hx, y, hy, hxy⟩ := h
      exact hxy.trans (add_le_add (le_csSup bS ⟨u, hu, x, hx, rfl⟩)
        (le_csSup bT ⟨u, hu, y, hy, rfl⟩))
  refine ⟨sSup S, tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨p, hp, hzp⟩ := exists_lt_of_lt_csSup ⟨0, hS⟩ hz
    exact lowerF p hp z hzp
  · intro z hz
    obtain ⟨q, hq, hqz⟩ := exists_lt_of_lt_csSup ⟨0, hT⟩
      (show 1/2 - z < sSup T by linarith)
    obtain ⟨w, hw, hwq⟩ := exists_between hqz
    filter_upwards [lowerG q hq w hwq, hfg.eventually_lt_const
      (show 1/2 < z + w by linarith)] with n hn hn'
    linarith
  · have bound (u : ℝ) (hu : 0 < u) : ∀ x ∈ A u, x ≤ sSup S * u :=
      fun x hx => (div_le_iff₀ hu).mp (le_csSup bS ⟨u, hu, x, hx, rfl⟩)
    have hlow : Tendsto (fun u => R u - sSup T) atTop (𝓝 (sSup S)) := by
      rw [show sSup S = 1/2 - sSup T by linarith]
      exact hR.sub tendsto_const_nhds
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0 : ℝ), ht] with u hu h
      obtain ⟨x, hx, y, hy, hxy⟩ := h
      exact sub_le_iff_le_add.mpr (hxy.trans (add_le_add
        (div_le_div_of_nonneg_right (le_csSup ⟨_, bound u hu⟩ hx) hu.le)
        (le_csSup bT ⟨u, hu, y, hy, rfl⟩)))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact (div_le_iff₀ hu).mpr (csSup_le ⟨0, ha u hu⟩ (bound u hu))

end
end CriticalOverlap
