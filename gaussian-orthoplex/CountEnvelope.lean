module

public import CountDefinitions
public import PressureEnvelope

@[expose] public section
open ProbabilityTheory MeasureTheory Set Filter Topology

namespace GaussianOrthoplex.Count

private theorem adjusted_tail {α : Type*} {U : Set α} {F : α → ℝ → ℝ} {j : ℝ → ℝ}
    (hj : Tendsto j atTop (𝓝 0)) (d : ℕ)
    (htail : ∀ a : ℝ, a < 1 → ∀ᶠ T in atTop, ∀ u ∈ U, a < F u T) :
    ∀ a : ℝ, a < 1 → ∀ᶠ T in atTop, ∀ u ∈ U, a < F u T * Real.exp (d * j T) := by
  intro a ha
  obtain ⟨c, hac, hc⟩ := exists_between ha
  have h : Tendsto (fun T => c * Real.exp (d * j T)) atTop (𝓝 c) := by
    simpa only [mul_zero, Real.exp_zero, mul_one] using
      (((hj.const_mul (d : ℝ)).rexp).const_mul c)
  filter_upwards [h.eventually (lt_mem_nhds hac), htail c hc] with T hT hF u hu
  exact lt_trans hT (mul_lt_mul_of_pos_right (hF u hu) (Real.exp_pos _))

/-- Multiply the measured mass by the tail correction and leave the original
scalar denominator unchanged. Only the fixed-tuple derivative is taken. -/
theorem adjusted_comparison {α : Type*} [TopologicalSpace α] {U : Set α}
    {F : α → ℝ → ℝ} {d m : ℕ} (hU : IsCompact U)
    (hc : ContinuousOn (fun z : α × ℝ => F z.1 z.2) (U ×ˢ Ioi 0))
    (hpos : ∀ u ∈ U, ∀ x, 0 < x → 0 < F u x)
    (htail : ∀ a : ℝ, a < 1 → ∀ᶠ T in atTop, ∀ u ∈ U, a < F u T)
    (hj : Tendsto (J (z d m)) atTop (𝓝 0))
    (hj' : ∀ t : ℝ, 0 < t → HasDerivAt (J (z d m)) (-(b (z d m) t / t)) t)
    (hcrit : ∀ u ∈ U, ∀ t, 0 < t → IsMinOn (fun v => F v t) U u →
      ∃ S, HasDerivAt (F u) (F u t * S) t ∧ t * S < d * (p t + b (z d m) t)) :
    ∀ u ∈ U, ∀ t : ℝ, 0 < t → benchmark d m t < F u t := by
  let G (u : α) (t : ℝ) := F u t * Real.exp (d * J (z d m) t)
  have hg : ContinuousOn (fun y : α × ℝ => G y.1 y.2) (U ×ˢ Ioi 0) := by
    have hcont : ContinuousOn (fun y : α × ℝ => J (z d m) y.2) (U ×ˢ Ioi 0) :=
      fun y hy => ((hj' y.2 hy.2).continuousAt.comp continuousAt_snd).continuousWithinAt
    have hscale : ContinuousOn (fun y : α × ℝ => (d : ℝ) * J (z d m) y.2) (U ×ˢ Ioi 0) :=
      continuousOn_const.mul hcont
    exact hc.mul hscale.rexp
  have hcrit' (u : α) (hu : u ∈ U) (t : ℝ) (ht : 0 < t) (hmin : IsMinOn (fun v => G v t) U u) :
      ∃ S, HasDerivAt (G u) (G u t * S) t ∧ (2 * d * gaussianPDFReal 0 1 t / q t ≤ S → False) := by
    have hm : IsMinOn (fun v => F v t) U u := isMinOn_iff.mpr fun v hv =>
      (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp (isMinOn_iff.mp hmin v hv)
    obtain ⟨S, hD, hs⟩ := hcrit u hu t ht hm
    refine ⟨S + (d : ℝ) * -(b (z d m) t / t), ?_, ?_⟩
    · refine (hD.mul ((hj' t ht).const_mul (d : ℝ)).exp).congr_deriv ?_
      unfold G
      ring
    · intro h
      apply hs.not_ge
      have H := mul_le_mul_of_nonneg_left h ht.le
      calc
        _ = t * (2 * d * gaussianPDFReal 0 1 t / q t) + d * b (z d m) t := by unfold p; ring
        _ ≤ t * (S + d * -(b (z d m) t / t)) + d * b (z d m) t := add_le_add H le_rfl
        _ = t * S := by rw [mul_add, mul_left_comm t (d : ℝ), mul_neg, mul_div_cancel₀ _ ht.ne']; ring
  intro u hu t ht
  obtain ⟨hle, heq⟩ := compact_ratio_comparison (d := d) (F := G) (q := q) (P := fun _ => False)
    (φ := gaussianPDFReal 0 1) hU hg (fun v hv s hs => mul_pos (hpos v hv s hs) (Real.exp_pos _))
    standard_mass_pos (fun _ _ => measureReal_le_one) standard_mass_hasDerivAt
    (adjusted_tail hj d htail) hcrit' (fun _ _ h => h.elim) u hu t ht
  have hlt : q t ^ d < G u t := lt_of_le_of_ne hle (fun he => heq.mp he.symm)
  rw [benchmark, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  exact hlt

end GaussianOrthoplex.Count
