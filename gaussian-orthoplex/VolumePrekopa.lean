module

public import LinePrekopa

@[expose] public section
open MeasureTheory Set
open scoped ENNReal

namespace GaussianOrthoplex
noncomputable section

variable {a b : ℝ}

private theorem volume_push_mix {E F : Type} [MeasureSpace E] [MeasureSpace F]
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {e : E → F} (hp : MeasurePreserving e) (hl : ∀ x y, e (a • x + b • y) = a • e x + b • e y)
    {f g h : F → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hm : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y))
    (src : ∀ {u v w : E → ℝ≥0∞}, Measurable u → Measurable v → Measurable w →
      (∀ x y, u x ^ a * v y ^ b ≤ w (a • x + b • y)) →
      (∫⁻ x, u x) ^ a * (∫⁻ y, v y) ^ b ≤ ∫⁻ z, w z) :
    (∫⁻ x, f x) ^ a * (∫⁻ y, g y) ^ b ≤ ∫⁻ z, h z := by
  rw [← hp.lintegral_comp hf, ← hp.lintegral_comp hg, ← hp.lintegral_comp hh]
  refine src (hf.comp hp.measurable) (hg.comp hp.measurable) (hh.comp hp.measurable) fun x y => ?_
  simp only [hl]
  exact hm _ _

private theorem volume_pi_preKopa (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (d : ℕ)
    {f g h : (Fin d → ℝ) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hm : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ y, g y) ^ b ≤ ∫⁻ z, h z := by
  induction d with
  | zero =>
    rw [Measure.volume_pi_eq_dirac 0, lintegral_dirac' _ hf, lintegral_dirac' _ hg, lintegral_dirac' _ hh]
    simpa only [smul_zero, zero_add] using hm 0 0
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
    have hp : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
    refine volume_push_mix hp.symm ?_ hf hg hh hm ?_
    · have lin (x y) : e (a • x + b • y) = a • e x + b • e y := rfl
      intro x y
      apply e.injective
      rw [lin, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    intro u v w hu hv hw huv
    rw [Measure.volume_eq_prod, lintegral_prod _ hu.aemeasurable, lintegral_prod _ hv.aemeasurable,
      lintegral_prod _ hw.aemeasurable]
    refine linePrekopa ha hb hab hu.lintegral_prod_right' hv.lintegral_prod_right'
      hw.lintegral_prod_right' fun x y => ?_
    exact ih (hu.comp measurable_prodMk_left) (hv.comp measurable_prodMk_left)
      (hw.comp measurable_prodMk_left) fun z t => huv (x,z) (y,t)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

/-- Prékopa–Leindler for Lebesgue measure, including zero and infinite integrals. -/
theorem volumePrekopa (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {f g h : F → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hm : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ y, g y) ^ b ≤ ∫⁻ z, h z := by
  let B := stdOrthonormalBasis ℝ F
  refine volume_push_mix B.measurePreserving_repr_symm (by intros; simp) hf hg hh hm ?_
  intro u v w hu hv hw huv
  refine volume_push_mix (PiLp.volume_preserving_toLp _) (fun _ _ => rfl) hu hv hw huv ?_
  intro U V W hU hV hW hUV
  exact volume_pi_preKopa ha hb hab _ hU hV hW hUV

theorem volume_interpolate (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) {K L T : Set F}
    (hK : MeasurableSet K) (hL : MeasurableSet L) (hT : MeasurableSet T)
    (sub : ∀ x ∈ K, ∀ y ∈ L, a • x + b • y ∈ T) :
    volume K ^ a * volume L ^ b ≤ volume T := by
  rw [← lintegral_indicator_one hK, ← lintegral_indicator_one hL, ← lintegral_indicator_one hT]
  apply volumePrekopa ha hb hab (measurable_one.indicator hK) (measurable_one.indicator hL)
    (measurable_one.indicator hT)
  intro x y
  by_cases hx : x ∈ K
  · by_cases hy : y ∈ L
    · simp [hx, hy, sub x hx y hy]
    · simp [hy, ENNReal.zero_rpow_of_pos hb]
  · simp [hx, ENNReal.zero_rpow_of_pos ha]

theorem volume_section_logConcave {K : ℝ → Set F} (hc : ∀ s, IsCompact (K s))
    (hv : ∀ a b x y : ℝ, 0 < a → 0 < b → a+b=1 → ∀ v ∈ K x, ∀ w ∈ K y,
      a • v + b • w ∈ K (a*x+b*y)) (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    volume.real (K x) ^ a * volume.real (K y) ^ b ≤ volume.real (K (a*x+b*y)) := by
  have m := volume_interpolate ha hb hab (hc x).measurableSet (hc y).measurableSet
    (hc (a*x+b*y)).measurableSet (hv a b x y ha hb hab)
  rw [measureReal_def, measureReal_def, measureReal_def, ENNReal.toReal_rpow, ENNReal.toReal_rpow,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (hc _).measure_lt_top.ne m

end
end GaussianOrthoplex
