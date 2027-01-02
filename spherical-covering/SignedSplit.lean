module

public import SignedLocalization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

/-! # Splitting a normalized density into balanced half-lines

The quadratic residual is negative on `(-1,1)` and positive outside.
Its right-tail integral therefore has opposite signs at the two endpoints.
A zero gives a split to which the same comparison applies in either direction. -/
noncomputable section
namespace SphericalCovering.SignedLocalization
open MeasureTheory Real Set

variable {f : ℝ → ℝ}

private lemma split {g : ℝ → ℝ} (hg : Integrable g) (c : ℝ) :
    (∫ x in Ici (-c), g (-x)) + (∫ x in Ioi c, g x) = ∫ x, g x := by
  rw [integral_Ici_eq_integral_Ioi,integral_comp_neg_Ioi,neg_neg,← compl_Iic,
    integral_add_compl measurableSet_Iic hg]

private lemma tail_pos (hp : ∀ x, 0 < f x) (hi : Integrable (fun x => (x^2-1)*f x)) :
    0 < ∫ x in Ioi (1:ℝ), (x^2-1)*f x := by
  have h (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) : 0 < (x^2-1)*f x := by
    exact mul_pos (sub_pos.mpr (by nlinarith only [show 1 < x from hx])) (hp x)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (h x hx).le) hi.integrableOn).mpr
  rw [inter_eq_self_of_subset_right (fun x hx => (h x hx).ne')]
  exact isOpen_Ioi.measure_pos volume ⟨2,by norm_num⟩

private lemma balanced_cut (hp : ∀ x, 0 < f x) (h2 : Integrable (fun x => (x^2-1)*f x))
    (he : (∫ x, (x^2-1)*f x) = 0) :
    ∃ c ∈ Ioo (-1:ℝ) 1, (∫ x in Ioi c, (x^2-1)*f x) = 0 := by
  let F := fun c => ∫ x in Ioi c, (x^2-1)*f x
  have h₁ : 0 < F 1 := tail_pos hp h2
  have hi : Integrable (fun x => (x^2-1)*f (-x)) := by
    simpa only [Function.comp_def,neg_sq] using h2.comp_neg
  have h₀ : F (-1) < 0 := by
    have h := split h2 (-1)
    simp only [neg_neg,neg_sq,integral_Ici_eq_integral_Ioi,he] at h
    unfold F
    linarith only [tail_pos (fun x => hp (-x)) hi,h]
  have hc : ContinuousOn F (Icc (-1:ℝ) 1) :=
    (IntegrableOn.continuousOn_Ici_primitive_Ioi h2.integrableOn).mono Icc_subset_Ici_self
  obtain ⟨c,hc,hz⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hc
    (show 0 ∈ Icc (F (-1)) (F 1) from ⟨h₀.le,h₁.le⟩)
  refine ⟨c,⟨hc.1.lt_of_ne ?_,hc.2.lt_of_ne ?_⟩,hz⟩
  · intro h; rw [← h] at hz; exact h₀.ne hz
  intro h; rw [h] at hz; exact h₁.ne' hz

/-- The absolute cubic comparison when the quadratic moment is balanced.
No separate mass normalization is required. -/
theorem balanced (H : Exponential) {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hl : ConcaveOn ℝ univ (fun x => Real.log (f x)))
    (h2 : Integrable (fun x => (x^2-1)*f x)) (h3 : Integrable (fun x => (|x|^3-2.67)*f x))
    (he : (∫ x, (x^2-1)*f x) = 0) : (∫ x, (|x|^3-2.67)*f x) ≤ 0 := by
  obtain ⟨c,hc,hz⟩ := balanced_cut hp h2 he
  have hr := half H hc hf hp hl h2.integrableOn h3.integrableOn
    (by rw [integral_Ici_eq_integral_Ioi,hz])
  rw [integral_Ici_eq_integral_Ioi] at hr
  have hq := split h2 c
  simp only [neg_sq,hz,add_zero,he] at hq
  have hl' : ConcaveOn ℝ univ (fun x => log (f (-x))) := by
    refine ⟨convex_univ,fun x _ y _ a b ha hb hab => ?_⟩
    simpa only [smul_neg,← neg_add] using hl.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  have hi : Integrable (fun x => (x^2-1)*f (-x)) := by
    simpa only [Function.comp_def,neg_sq] using h2.comp_neg
  have hj : Integrable (fun x => (|x|^3-2.67)*f (-x)) := by
    simpa only [Function.comp_def,abs_neg] using h3.comp_neg
  have hleft := half H (f := fun x => f (-x)) (c := -c)
    ⟨by linarith only [hc.2],by linarith only [hc.1]⟩ (hf.comp continuous_neg) (fun x => hp (-x))
    hl' hi.integrableOn hj.integrableOn hq
  rw [← split h3 c]
  simp only [abs_neg]
  exact add_nonpos hleft hr

end SphericalCovering.SignedLocalization
end
