module

public import CountGaussianScalar
public import CountUniformTilt
public import UniformSectionScalar

@[expose] public section
open Set MeasureTheory
namespace GaussianOrthoplex
open Secant

namespace Uniform

private theorem mean_compare {H : ℝ → ℝ} (h : Hyp 1 H) (hi : Integrable H)
    (hk : Integrable (fun x => x * (x + 1) * H x)) {s : ℝ} (hs : s ∈ Icc (-1 / 2) (1 / 2)) :
    moment 1 (test H s) - s * (s + 1) * raw 1 (test H s) ≤
      moment 1 H - s * (s + 1) * raw 1 H := by
  unfold moment raw
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (test_moment_integrable H s).restrict ((test_integrable H s).const_mul _).restrict,
    ← integral_sub hk.restrict (hi.const_mul _).restrict]
  refine integral_mono_ae ((test_moment_integrable H s).sub ((test_integrable H s).const_mul _)).restrict
    (hk.sub (hi.const_mul _)).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have hle := sign h hs (show x ≤ 1 from hx)
  change x * (x + 1) * test H s x - s * (s + 1) * test H s x ≤
    x * (x + 1) * H x - s * (s + 1) * H x
  rw [← sub_mul, ← sub_mul]
  rw [mul_sub] at hle
  exact sub_nonneg.mp hle

private theorem normalized_eq_mass {H : ℝ → ℝ} (h : Hyp 1 H) (hi : Integrable H)
    (hk : Integrable (fun x => x * (x + 1) * H x))
    (he : moment 1 H = 2 * raw 1 H / 3 - raw 1 H ^ 2 / 6) : raw 1 H = 2 := by
  obtain ⟨s, hs, hm⟩ := mass_match h hi
  have hc := mean_compare h hi hk hs
  have hb : -3 / 2 ≤ -1 - s := by linarith [hs.2]
  have hu : -1 - s ≤ -1 / 2 := by linarith [hs.1]
  have ht := (interval_bound hb hu (tiltSec 1 H s)).1
  have hle : -1 - s ≤ 1 := by linarith
  rw [← test_mass H hle, ← test_cost H hle] at ht
  rcases hm with hm | ⟨hhalf, hex⟩
  · rw [hm] at hc ht
    have hval := le_antisymm ((sub_le_sub_iff_right _).mp hc |>.trans_eq he) ht
    rw [← hm, test_mass H hle]
    apply interval_eq_mass hb hu
    rw [← test_mass H hle, ← test_cost H hle, hm]
    exact hval
  · have ha : 0 ≤ raw 1 (test H s) := by
      refine integral_nonneg fun x => ?_
      by_cases hx : x ∈ Icc (-1 - s) 1
      · rw [test, indicator_of_mem hx]
        exact (Real.exp_pos _).le
      exact le_of_eq (indicator_of_notMem hx _).symm
    have hp := pow_le_pow_left₀ ha hex.le 2
    rw [hhalf] at hc hex ht hp
    exfalso
    linarith only [hc, hex, ht, hp, he]

private theorem weighted_integrable {g : ℝ → ℝ} (hg : ∀ s, 0 ≤ g s) (hm : Measurable g)
    (hb : ∃ C : ℝ, ∀ s, g s ≤ C) (hs : ∃ R : ℝ, ∀ s, R < |s| → g s = 0)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨R, hR⟩ := hs
  have hx : Continuous (fun x => ‖f x‖ * C) := by fun_prop
  have hi := (hx.integrableOn_Icc (a := -R) (b := R) (μ := volume)).integrable_indicator measurableSet_Icc
  refine hi.mono' (hf.measurable.mul hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases h : x ∈ Icc (-R) R
  · rw [indicator_of_mem h, norm_mul, Real.norm_eq_abs (g x), abs_of_nonneg (hg x)]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  · rw [indicator_of_notMem h, hR x (lt_of_not_ge fun h' => h (abs_le.mp h')), mul_zero, norm_zero]

end Uniform

/-- For uniform measure, equality forces the full mass to be twice the facet area. -/
theorem uniform_section_scalar_eq (g : ℝ → ℝ) (hg : ∀ s, 0 ≤ g s) (hm : Measurable g)
    (hpos : ∀ s ∈ Ioc (-1 : ℝ) 1, 0 < g s) (hb : ∃ C : ℝ, ∀ s, g s ≤ C)
    (hs : ∃ R : ℝ, ∀ s, R < |s| → g s = 0)
    (hlc : ∀ a b x y : ℝ, 0 < a → 0 < b → a + b = 1 → g x ^ a * g y ^ b ≤ g (a * x + b * y)) :
    let D := ∫ x in Iic (1 : ℝ), g x
    let M := ∫ x in Iic (1 : ℝ), (x ^ 2 + x) * g x
    M = 2 * D / 3 - D ^ 2 / (6 * g 1) → 2 * g 1 = D := by
  intro D M he
  have hp := hpos 1 ⟨by norm_num, le_rfl⟩
  have hh := normalized_hyp zero_lt_one hm hg (fun x hx => hpos x ⟨hx.1, hx.2.le⟩) hp hlc
  have hi : Integrable (normalized g 1) := by
    have h := Uniform.weighted_integrable hg hm hb hs (f := fun _ => 1) continuous_const
    simp only [one_mul] at h
    exact h.div_const _
  have hk : Integrable (fun x => x * (x + 1) * normalized g 1 x) := by
    have h := Uniform.weighted_integrable hg hm hb hs
      (show Continuous (fun x : ℝ => x * (x + 1)) by fun_prop)
    simp only [normalized, ← mul_div_assoc]
    exact h.div_const _
  have hd : raw 1 (normalized g 1) = D / g 1 := integral_div _ _
  have hcost : moment 1 (normalized g 1) = M / g 1 := by
    unfold moment normalized
    simp_rw [← mul_div_assoc, show ∀ x : ℝ, x * (x + 1) = x ^ 2 + x by intro x; ring]
    exact integral_div _ _
  apply Eq.symm
  apply (div_eq_iff hp.ne').mp
  rw [← hd]
  apply Uniform.normalized_eq_mass hh hi hk
  rw [hd, hcost, he]
  field_simp

end GaussianOrthoplex
