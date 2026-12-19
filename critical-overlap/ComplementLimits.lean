module
public import BlockSums
public import WindowAverages
public import ProfileBounds

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology Classical

/-- The two families of disjoint-window tests exhaust the survival cost, so the
first marginal and its window profile have the same entropy rate. -/
theorem entropy_limits {ρ σ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hσ : 0 < σ)
    (hw : ∀ d : ℝ≥0, 0 < d → ∀ f : Trace × Trace → ℝ, Measurable f →
      (∃ C, ∀ z, |f z| ≤ C) → ∀ s : ℕ → ℝ≥0, interior σ s → Tendsto
        (fun n => observedMean (√ρ) (√(1-ρ)) σ n (s n) d f) atTop
        (𝓝 (blockMean (√ρ) (√(1-ρ)) d f)))
    (hr : ∃ R : ℝ → ℝ, Tendsto R atTop (𝓝 (1/2)) ∧ ∀ᶠ u in atTop,
      ∃ x ∈ windowTests (√ρ) (√(1-ρ)) (duration u), ∃ g : Trace × Trace → ℝ,
        condOK (X := Trace) (reference (duration u)) g ∧
        R u ≤ x/u + blockMean (√ρ) (√(1-ρ)) (duration u) g / u) :
    ∃ r : ℝ, Tendsto (fun n => survivorEntropy ρ σ n / logLength n) atTop (𝓝 r) ∧
      Tendsto (fun u => incrementEntropy ρ u / u) atTop (𝓝 r) ∧
      (∀ u, 0 < u → BddAbove (windowTests (√ρ) (√(1-ρ)) (duration u))) ∧
      ∀ u, 0 < u → ∀ g : Trace × Trace → ℝ, condOK (X := Trace) (reference (duration u)) g →
        blockMean (√ρ) (√(1-ρ)) (duration u) g / u ≤ 1/2-r := by
  let q (n : ℕ) := (WP.prod WP).real (survivor (√ρ) (√(1-ρ)) σ n)
  have hab : (√ρ)^2 + (√(1-ρ))^2 = 1 := by
    rw [sq_sqrt hρ.1.le, sq_sqrt (sub_nonneg.mpr hρ.2.le), add_sub_cancel]
  have hq : Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 * q n) atTop (𝓝 (√(2/π)/σ)) := by
    simpa only [q, survivor, zero_mul, add_zero] using path_survival (blend_motion hab) hσ 0
  have hc : 0 < √(2/π)/σ := by positivity
  have hp : ∀ᶠ n in atTop, 0 < q n := by
    filter_upwards [hq.eventually_const_lt hc] with n hn
    exact pos_of_mul_pos_right hn (by positivity)
  let F (n : ℕ) := survivorEntropy ρ σ n / logLength n
  let G (n : ℕ) := (-log (q n) - survivorEntropy ρ σ n) / logLength n
  let A (u : ℝ) := windowTests (√ρ) (√(1-ρ)) (duration u)
  let B (u : ℝ) := {y | ∃ g : Trace × Trace → ℝ, condOK (X := Trace) (reference (duration u)) g ∧
    y = blockMean (√ρ) (√(1-ρ)) (duration u) g}
  have hfg : Tendsto (fun n => F n + G n) atTop (𝓝 (1/2)) := by
    simpa only [F, G, ← add_div, add_sub_cancel] using conditioning_rate q hc hq
  have ha (u : ℝ) (_ : 0 < u) : 0 ∈ A u := by
    refine ⟨fun _ => 0, ⟨measurable_const, ⟨0, fun _ => by simp⟩, ?_⟩, ?_⟩
    · simp
    · simp [blockMean]
  have hb (u : ℝ) (_ : 0 < u) : 0 ∈ B u := by
    refine ⟨fun _ => 0, ⟨measurable_const, ⟨0, fun _ => by simp⟩, ?_⟩, ?_⟩
    · simp
    · simp [blockMean]
  have hF : ∀ u : ℝ, 0 < u → ∀ x ∈ A u, ∀ t : ℝ, t < x/u → ∀ᶠ n in atTop, t < F n := by
    rintro u hu _ ⟨f, hf, rfl⟩ t ht
    obtain ⟨C, hC⟩ := hf.2.1
    obtain ⟨k, s, hs, hsep, hlim⟩ := window_average hu hσ (fun z => f z.1)
      (hw _ (duration_pos hu) _ (hf.1.comp measurable_fst) ⟨C, fun z => hC z.1⟩)
    filter_upwards [hp, hlim.eventually_const_lt ht] with n hn hlt
    exact hlt.trans_le (div_le_div_of_nonneg_right
      (first_sum n hn (s n) _ (hs n) (hsep n) f hf) (logLength_nonneg n))
  have hG : ∀ u : ℝ, 0 < u → ∀ y ∈ B u, ∀ t : ℝ, t < y/u → ∀ᶠ n in atTop, t < G n := by
    rintro u hu _ ⟨g, hg, rfl⟩ t ht
    obtain ⟨k, s, hs, hsep, hlim⟩ := window_average hu hσ g
      (hw _ (duration_pos hu) g hg.1 hg.2.1)
    filter_upwards [hp, hlim.eventually_const_lt ht] with n hn hlt
    exact hlt.trans_le (div_le_div_of_nonneg_right
      (second_sum n hn (s n) _ (hs n) (hsep n) g hg) (logLength_nonneg n))
  obtain ⟨R, hR, ht⟩ := hr
  have hpair : ∀ᶠ u in atTop, ∃ x ∈ A u, ∃ y ∈ B u, R u ≤ x/u + y/u := by
    filter_upwards [ht] with u h
    obtain ⟨x, hx, g, hg, hle⟩ := h
    exact ⟨x, hx, _, ⟨g, hg, rfl⟩, hle⟩
  obtain ⟨r, hlim, hsup⟩ := profile_limit F G A B R hfg ha hb hF hG hR hpair
  have hglim : Tendsto G atTop (𝓝 (1/2-r)) := by
    simpa only [add_sub_cancel_left] using hfg.sub hlim
  refine ⟨r, hlim, hsup, fun u hu => ⟨r * u, fun x hx => (div_le_iff₀ hu).mp ?_⟩, ?_⟩
  · exact le_of_forall_lt_imp_le_of_dense fun t ht =>
      ge_of_tendsto hlim ((hF u hu x hx t ht).mono fun _ hn => hn.le)
  · intro u hu g hg
    exact le_of_forall_lt_imp_le_of_dense fun t ht =>
      ge_of_tendsto hglim ((hG u hu _ ⟨g, hg, rfl⟩ t ht).mono fun _ hn => hn.le)

end
end CriticalOverlap
