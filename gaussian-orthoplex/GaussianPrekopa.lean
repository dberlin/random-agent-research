module

public import LinePrekopa

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GaussianOrthoplex
noncomputable section

variable {a b : ℝ}

private theorem gaussian_density_mix (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (x y : ℝ) :
    gaussianPDF 0 1 x ^ a * gaussianPDF 0 1 y ^ b ≤ gaussianPDF 0 1 (a*x+b*y) := by
  have hsq : (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
    calc (a*x+b*y)^2 = (a+b)*(a*x^2+b*y^2)-a*b*(x-y)^2 := by ring
      _ ≤ a*x^2+b*y^2 := by rw [hab, one_mul]; exact sub_le_self _ (by positivity)
  simp only [gaussianPDF, ENNReal.ofReal_rpow_of_nonneg (gaussianPDFReal_nonneg _ _ _) ha.le,
    ENNReal.ofReal_rpow_of_nonneg (gaussianPDFReal_nonneg _ _ _) hb.le]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (gaussianPDFReal_nonneg _ _ _) _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have c : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  rw [Real.mul_rpow c.le (Real.exp_pos _).le, Real.mul_rpow c.le (Real.exp_pos _).le,
    mul_mul_mul_comm, ← Real.rpow_add c, hab, Real.rpow_one, ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ c.le
  exact Real.exp_le_exp.mpr (by linarith only [hsq])

section
variable {E F : Type} [MeasurableSpace E] [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace F] [AddCommMonoid F] [Module ℝ F] {μ : Measure E} {ν : Measure F}

private def IntegralMix (a b : ℝ) (μ : Measure E) : Prop :=
  ∀ {f g h : E → ℝ≥0∞}, Measurable f → Measurable g → Measurable h →
    (∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) →
    (∫⁻ x, f x ∂μ) ^ a * (∫⁻ y, g y ∂μ) ^ b ≤ ∫⁻ z, h z ∂μ

private theorem mix_push (m : IntegralMix a b μ) {e : E → F} (he : MeasurePreserving e μ ν)
    (lin : ∀ x y, e (a • x + b • y) = a • e x + b • e y) : IntegralMix a b ν := by
  intro f g h hf hg hh hm
  rw [← he.lintegral_comp hf, ← he.lintegral_comp hg, ← he.lintegral_comp hh]
  apply m (hf.comp he.measurable) (hg.comp he.measurable) (hh.comp he.measurable)
  intro x y
  simp only [Function.comp_apply, lin]
  exact hm _ _

private theorem mix_product [SFinite ν] (m : IntegralMix a b μ) (n : IntegralMix a b ν) :
    IntegralMix a b (μ.prod ν) := by
  intro f g h hf hg hh hm
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hg.aemeasurable,
    lintegral_prod _ hh.aemeasurable]
  refine m hf.lintegral_prod_right' hg.lintegral_prod_right' hh.lintegral_prod_right' fun x y => ?_
  exact n (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)
    (hh.comp measurable_prodMk_left) fun u v => hm (x,u) (y,v)

end

private theorem mix_gaussianReal (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    IntegralMix a b (gaussianReal 0 1) := by
  intro f g h hf hg hh hm
  have p := measurable_gaussianPDF 0 1
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ p hf,
    lintegral_withDensity_eq_lintegral_mul _ p hg, lintegral_withDensity_eq_lintegral_mul _ p hh]
  apply linePrekopa ha hb hab (p.mul hf) (p.mul hg) (p.mul hh)
  intro x y
  simp only [Pi.mul_apply]
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le, mul_mul_mul_comm]
  exact mul_le_mul' (gaussian_density_mix ha hb hab x y) (hm x y)

private theorem mix_gaussianPi (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (d : ℕ) :
    IntegralMix a b (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
  induction d with
  | zero =>
    rw [Measure.pi_of_empty _ 0]
    intro f g h hf hg hh hm
    rw [lintegral_dirac' _ hf, lintegral_dirac' _ hg, lintegral_dirac' _ hh]
    simpa only [smul_zero, zero_add] using hm 0 0
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
    have p := measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => gaussianReal 0 1) 0
    intro f g h hf hg hh hm
    refine mix_push (mix_product (mix_gaussianReal ha hb hab) ih) p.symm ?_ hf hg hh hm
    have lin (x y) : e (a • x + b • y) = a • e x + b • e y := rfl
    intro x y
    change e.symm (a • x + b • y) = a • e.symm x + b • e.symm y
    apply e.injective
    rw [lin, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem gaussianPrekopa (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) {f g h : E → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hm : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x ∂stdGaussian E) ^ a * (∫⁻ y, g y ∂stdGaussian E) ^ b ≤ ∫⁻ z, h z ∂stdGaussian E := by
  have p : MeasurePreserving (WithLp.toLp 2) (Measure.pi fun _ : Fin d => gaussianReal 0 1)
      (stdGaussian E) := ⟨WithLp.measurable_toLp _ _, map_pi_eq_stdGaussian⟩
  exact mix_push (mix_gaussianPi ha hb hab d) p (fun _ _ => rfl) hf hg hh hm

theorem gaussian_interpolate (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) {K L T : Set E}
    (hK : MeasurableSet K) (hL : MeasurableSet L) (hT : MeasurableSet T)
    (sub : ∀ x ∈ K, ∀ y ∈ L, a • x + b • y ∈ T) :
    (stdGaussian E).real K ^ a * (stdGaussian E).real L ^ b ≤ (stdGaussian E).real T := by
  have m : stdGaussian E K ^ a * stdGaussian E L ^ b ≤ stdGaussian E T := by
    rw [← lintegral_indicator_one hK, ← lintegral_indicator_one hL, ← lintegral_indicator_one hT]
    apply gaussianPrekopa ha hb hab (measurable_one.indicator hK) (measurable_one.indicator hL)
      (measurable_one.indicator hT)
    intro x y
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ L
      · simp [hx, hy, sub x hx y hy]
      · simp [hy, ENNReal.zero_rpow_of_pos hb]
    · simp [hx, ENNReal.zero_rpow_of_pos ha]
  rw [measureReal_def, measureReal_def, measureReal_def, ENNReal.toReal_rpow, ENNReal.toReal_rpow,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (measure_ne_top _ _) m

end
end GaussianOrthoplex
