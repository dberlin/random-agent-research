module

public import UniformSecantBound

@[expose] public section
open Set MeasureTheory
namespace GaussianOrthoplex
open Secant

private theorem integrable_bounded_section {g f : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (hm : Measurable g)
    (hb : ∃ C : ℝ, ∀ s, g s ≤ C) (hs : ∃ R : ℝ, ∀ s, R < |s| → g s = 0) (hf : Continuous f) :
    Integrable (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨R, hR⟩ := hs
  have hc : Continuous (fun x => ‖f x‖ * C) := by fun_prop
  have hi : Integrable ((Icc (-R) R).indicator (fun x => ‖f x‖ * C)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hc.integrableOn_Icc
  refine hi.mono' (hf.measurable.mul hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Icc (-R) R
  · rw [indicator_of_mem hx, norm_mul, Real.norm_eq_abs (g x), abs_of_nonneg (hg x)]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  · have hout := hR x (lt_of_not_ge (fun h => hx (abs_le.mp h)))
    rw [indicator_of_notMem hx, hout, mul_zero, norm_zero]

private theorem unscale_uniform {D c : ℝ} (hc : 0 < c) :
    c * (2 * (D / c) / 3 - (D / c) ^ 2 / 6) = 2 * D / 3 - D ^ 2 / (6 * c) := by
  have h := mul_div_cancel₀ D hc.ne'
  have hh : c * (D / c) ^ 2 = D ^ 2 / c := by
    rw [sq (D / c), ← mul_assoc, h, ← mul_div_assoc, sq]
  rw [div_mul_eq_div_div_swap]
  linarith only [h, hh]

/-- Uniform section inequality for a bounded compactly supported log-concave density.
Equality rules out even a single positive point to the left of `-1`. -/
theorem uniform_section_scalar (g : ℝ → ℝ) (hg : ∀ s, 0 ≤ g s) (hm : Measurable g)
    (hpos : ∀ s ∈ Ioc (-1 : ℝ) 1, 0 < g s) (hb : ∃ C : ℝ, ∀ s, g s ≤ C)
    (hs : ∃ R : ℝ, ∀ s, R < |s| → g s = 0)
    (hlc : ∀ a b x y : ℝ, 0 < a → 0 < b → a + b = 1 → g x ^ a * g y ^ b ≤ g (a * x + b * y)) :
    let D := ∫ x in Iic (1 : ℝ), g x
    let M := ∫ x in Iic (1 : ℝ), (x ^ 2 + x) * g x
    2 * D / 3 - D ^ 2 / (6 * g 1) ≤ M ∧
      (M = 2 * D / 3 - D ^ 2 / (6 * g 1) → ∀ x, x < -1 → g x = 0) := by
  intro D M
  have hp := hpos 1 ⟨by norm_num, le_rfl⟩
  have hh := normalized_hyp zero_lt_one hm hg (fun x hx => hpos x ⟨hx.1, hx.2.le⟩) hp hlc
  have hi : Integrable (normalized g 1) := by
    have h := integrable_bounded_section hg hm hb hs (f := fun _ => 1) continuous_const
    simp only [one_mul] at h
    exact h.div_const _
  have hk : Integrable (fun x => x * (x + 1) * normalized g 1 x) := by
    have h := integrable_bounded_section hg hm hb hs
      (show Continuous (fun x : ℝ => x * (x + 1)) by fun_prop)
    simp only [normalized, ← mul_div_assoc]
    exact h.div_const _
  obtain ⟨hle, heq⟩ := Uniform.normalized_bound hh hi hk
  have hd : raw 1 (normalized g 1) = D / g 1 := integral_div _ _
  have hm' : moment 1 (normalized g 1) = M / g 1 := by
    unfold moment normalized
    simp_rw [← mul_div_assoc, show ∀ x : ℝ, x * (x + 1) = x ^ 2 + x by intro x; ring]
    exact integral_div _ _
  rw [hd, hm'] at hle heq
  have hl := mul_le_mul_of_nonneg_left hle hp.le
  rw [unscale_uniform hp, mul_div_cancel₀ _ hp.ne'] at hl
  refine ⟨hl, fun he x hx => ?_⟩
  have hval : M / g 1 = 2 * (D / g 1) / 3 - (D / g 1) ^ 2 / 6 := by
    apply mul_left_cancel₀ hp.ne'
    rw [unscale_uniform hp, mul_div_cancel₀ _ hp.ne', he]
  exact (div_eq_zero_iff.mp (heq hval x hx)).resolve_right hp.ne'

end GaussianOrthoplex
