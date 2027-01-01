module

public import TiltCompactBounds
public import TiltStationaryInterval

@[expose] public section
namespace GaussianOrthoplex
open Set

/-- Moving the lower endpoint to the right strictly improves the cost on the far left. -/
private theorem lower_endpoint_improves {t : ℝ} (ht : 0 < t) (l : ℝ) :
    intervalObjective t (-3 * t / 2) l < intervalObjective t (-2 * t) l := by
  have ha : StrictAntiOn (fun b => intervalObjective t b l) (Iic (-3 * t / 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic _)
      (fun b _ => (hasDerivAt_objective_lower t b l).continuousAt.continuousWithinAt)
    intro b hb
    have hle : b ≤ -3 * t / 2 := interior_subset hb
    rw [(hasDerivAt_objective_lower t b l).deriv]
    apply div_neg_of_neg_of_pos _ (tiltIntegral_one_pos 0 ht)
    apply mul_neg_of_neg_of_pos (neg_neg_of_pos (intervalWeight_pos t l b))
    have hp := mul_pos (tiltMean_zero_sq_pos ht) (intervalA_pos ht (show b < t by linarith) l)
    have hq := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ t / 2 - b by linarith)
    linarith only [hp, hq, (tiltMean_zero_sq_bounds ht).2, sq_pos_of_pos ht]
  exact ha (show -2 * t ≤ -3 * t / 2 by linarith) le_rfl (by linarith)

private theorem interval_min_attained {t : ℝ} (ht : 0 < t) :
    ∃ b l : ℝ, -2 * t ≤ b ∧ b ≤ t / 2 ∧ intervalObjective t b l ≤ 0 ∧
      ∀ y u : ℝ, -2 * t ≤ y → y ≤ t / 2 → intervalObjective t b l ≤ intervalObjective t y u := by
  obtain ⟨L, hL, hbound⟩ := interval_tilt_bounded ht
  let S := Icc (-2 * t) (t / 2) ×ˢ Icc (-L) L
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have h0 : (-t, (0 : ℝ)) ∈ S := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hL.le⟩⟩
  obtain ⟨⟨b, l⟩, hp, hmin⟩ := hs.exists_isMinOn ⟨_, h0⟩ (continuous_intervalObjective t).continuousOn
  have hn : intervalObjective t b l ≤ 0 :=
    (isMinOn_iff.mp hmin _ h0).trans_eq (intervalObjective_center ht)
  refine ⟨b, l, hp.1.1, hp.1.2, hn, ?_⟩
  intro y u hy hy'
  rcases le_total (intervalObjective t y u) 0 with hu | hu
  · have h := hbound y u hy hy' hu
    exact isMinOn_iff.mp hmin (y, u) ⟨⟨hy, hy'⟩, h.1.le, h.2.le⟩
  · exact hn.trans hu

private theorem interval_min_center {t b l : ℝ} (ht : 0 < t) (hb : -2 * t ≤ b) (hb' : b ≤ t / 2)
    (hn : intervalObjective t b l ≤ 0)
    (hmin : ∀ y u : ℝ, -2 * t ≤ y → y ≤ t / 2 → intervalObjective t b l ≤ intervalObjective t y u) :
    b = -t ∧ l = 0 := by
  have hlo : -2 * t < b := by
    rcases hb.eq_or_lt with h | h
    · rw [← h] at hmin
      exact False.elim ((lower_endpoint_improves ht l).not_ge
        (hmin (-3 * t / 2) l (by linarith) (by linarith)))
    · exact h
  have hhi : b < t / 2 := by
    refine lt_of_le_of_ne hb' ?_
    intro h
    rw [h] at hn
    exact (upper_endpoint_positive ht l).not_ge hn
  have hmb : IsMinOn (fun y => intervalObjective t y l) (Icc (-2 * t) (t / 2)) b :=
    isMinOn_iff.mpr (fun y hy => hmin y l hy.1 hy.2)
  have hml : IsMinOn (intervalObjective t b) univ l :=
    isMinOn_iff.mpr (fun u _ => hmin b u hb hb')
  exact stationary_interval_unique ht (by linarith) hn (hmb.isLocalMin (Icc_mem_nhds hlo hhi))
    (hml.isLocalMin Filter.univ_mem)

/-- The sharp tilted-interval bound and its only equality case on the full secant strip. -/
theorem tiltedInterval_nonneg {t b : ℝ} (ht : 0 < t) (hb : -2 * t ≤ b) (hb' : b ≤ t / 2) (l : ℝ) :
    0 ≤ intervalObjective t b l ∧ (intervalObjective t b l = 0 → b = -t ∧ l = 0) := by
  obtain ⟨a, u, ha, ha', hn, hmin⟩ := interval_min_attained ht
  obtain ⟨rfl, rfl⟩ := interval_min_center ht ha ha' hn hmin
  rw [intervalObjective_center ht] at hmin
  refine ⟨hmin b l hb hb', fun h => interval_min_center ht hb hb' h.le ?_⟩
  intro y v hy hy'
  exact h.trans_le (hmin y v hy hy')

end GaussianOrthoplex
