module

public import FaceCubicSupport

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open Real Set MeasureTheory

lemma affine_third {r : ℝ} (hr : 0 ≤ r) (k : ℝ) :
    (∫ x, x^3*affine r k x) = r^4/4+k*r^5/5 := by
  have he : (fun x => x^3*affine r k x) = (Ioc 0 r).indicator (fun x => x^3+k*x^4) := by
    funext x
    by_cases hx : x ∈ Ioc (0:ℝ) r
    · rw [affine,indicator_of_mem hx,indicator_of_mem hx]; ring
    rw [affine,indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
  rw [he,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_add (by exact (show Continuous (fun x : ℝ => x^3) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => k*x^4) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_pow,integral_pow]
  norm_num; ring

lemma weighted_indicator {r : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 r)) :
    Integrable (fun x => x^3*(Ioc 0 r).indicator f x) volume := by
  have hi : (fun x => x^3*(Ioc 0 r).indicator f x) = (Ioc 0 r).indicator (fun x => x^3*f x) := by
    funext x
    by_cases hx : x ∈ Ioc (0:ℝ) r
    · rw [indicator_of_mem hx,indicator_of_mem hx]
    rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
  rw [hi,integrable_indicator_iff measurableSet_Ioc]
  exact ((show ContinuousOn (fun x : ℝ => x^3) (Icc 0 r) by fun_prop).mul hf).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

def slopeMean (t : ℝ) := 3*(1-t^2)/(2*(1+t^3))

lemma slopeMean_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ slopeMean t := by
  have h := sub_nonneg.mpr (show t^2 ≤ 1 by nlinarith only [ht.1,ht.2])
  have h₀ := ht.1
  unfold slopeMean; positivity

lemma affine_center {t B : ℝ} (ht : 0 ≤ t) (hB : 0 < B) :
    (∫ x, x*affine B (-(slopeMean t/B)) x) = ∫ x, x*affine (t*B) (slopeMean t/B) x := by
  rw [affine_moment hB.le,affine_moment (mul_nonneg ht hB.le)]
  unfold slopeMean; field_simp; ring

lemma reflected_formula {t B : ℝ} (ht : 0 ≤ t) (hB : 0 < B) :
    (∫ x, x^3*affine B (-(slopeMean t/B)) x) - (∫ x, x^3*affine (t*B) (slopeMean t/B) x) =
      (-1+3*t-3*t^3+t^4)/(10*(1-t+t^2))*B^4*(1+t)^2/2 := by
  rw [affine_third hB.le,affine_third (mul_nonneg ht hB.le)]
  have hp : 0 < 1-t+t^2 := by linarith only [sq_nonneg (t-1/2)]
  unfold slopeMean; field_simp; ring

lemma affine_upper {A B : ℝ} (ha : 0 < A) (hab : A ≤ B) (ht : 1/2 ≤ A/B) :
    let k := slopeMean (A/B)/B
    (∫ x, x*affine B (-k) x) = (∫ x, x*affine A k x) ∧
    (∫ x, x^3*affine B (-k) x) - (∫ x, x^3*affine A k x) ≤ 0.04*B^4*(1+A/B)^2/2 := by
  have hB := ha.trans_le hab
  have h₀ := div_nonneg ha.le hB.le
  have h₁ := affine_center h₀ hB
  have h₂ := reflected_formula h₀ hB
  rw [div_mul_cancel₀ _ hB.ne'] at h₁ h₂
  have h₃ := third_moment ht ((div_le_one hB).mpr hab)
  exact ⟨h₁,h₂.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₃ (by positivity)) (sq_nonneg _)) (by norm_num))⟩

end PachSelection.Orthant.Needle
