module

public import FaceNeedleModel

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open MeasureTheory Set Filter

def affine (r k : ℝ) := (Ioc 0 r).indicator (fun x => 1+k*x)

lemma affine_first (r k : ℝ) : (fun x => x*affine r k x) =
    (Ioc 0 r).indicator (fun x => x+k*x^2) := by
  funext x
  by_cases hx : x ∈ Ioc 0 r
  · rw [affine,indicator_of_mem hx,indicator_of_mem hx]; ring
  rw [affine,indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]

lemma affine_integrable (r k : ℝ) : Integrable (affine r k) volume ∧
    Integrable (fun x => x*affine r k x) volume := by
  rw [affine_first,affine,integrable_indicator_iff measurableSet_Ioc,integrable_indicator_iff measurableSet_Ioc]
  exact ⟨(show Continuous (fun x : ℝ => 1+k*x) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self,
    (show Continuous (fun x : ℝ => x+k*x^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self⟩

lemma affine_area {r : ℝ} (hr : 0 ≤ r) (k : ℝ) :
    (∫ x, affine r k x) = r+k*r^2/2 := by
  unfold affine
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => k*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,smul_eq_mul]
  ring

lemma affine_moment {r : ℝ} (hr : 0 ≤ r) (k : ℝ) :
    (∫ x, x*affine r k x) = r^2/2+k*r^3/3 := by
  rw [affine_first,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_add (continuous_id'.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => k*x^2) by fun_prop).intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

lemma model_sides {k : ℝ} (hk : 0 < k) : Sides volume (affine (1/k) (-k)) (affine (1/(2*k)) k) := by
  have h₁ := affine_integrable (1/k) (-k)
  have h₂ := affine_integrable (1/(2*k)) k
  refine ⟨h₁.1,h₂.1,h₁.2,h₂.2,?_⟩
  rw [affine_moment (show 0 ≤ 1/k by positivity),affine_moment (show 0 ≤ 1/(2*k) by positivity)]
  field_simp
  ring

lemma model_four_ninths {f g : ℝ → ℝ} (h : Sides volume f g) {k a : ℝ} (hk : 0 < k)
    (hp : ∀ᵐ x ∂volume, 0 ≤ (x-a)*(affine (1/k) (-k) x-f x))
    (hq : ∀ᵐ x ∂volume, 0 ≤ (x-1/(2*k))*(g x-affine (1/(2*k)) k x))
    (hm : ∫ x, f x = 1/(2*k)) {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c)
    (hs : ∀ᵐ x ∂volume, 0 ≤ (x-c)*(f x-g x))
    (hi : Integrable (fun x => skew (u*x)*(f x-g x)) volume) :
    4/9*((∫ x, f x)+(∫ x, g x)) ≤ 1/2*((∫ x, f x)+(∫ x, g x)) + ∫ x, skew (u*x)*(f x-g x) := by
  apply h.four_ninths (model_sides hk) (show 0 < 1/(2*k) by positivity) hp hq _ _ hu hc hs hi
  · rw [hm,affine_area (show 0 ≤ 1/k by positivity)]
    field_simp; ring
  rw [affine_area (show 0 ≤ 1/(2*k) by positivity),affine_area (show 0 ≤ 1/k by positivity)]
  field_simp; ring

end PachSelection.Orthant.Needle
