module

public import SignedHalfIntegrals
public import SignedSplit

@[expose] public section
namespace SphericalCovering.SignedLocalization
open MeasureTheory Real Set

/-- Scaling by the root mean square puts the balanced quadratic constraint
at ±1. No centering or symmetry of the original law is assumed. -/
theorem density (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hl : ConcaveOn ℝ univ (fun x => log (f x))) (hm : (∫ x, f x) = 1)
    (hi : Integrable (fun x => |x|^3 * f x)) :
    (∫ x, |x|^3 * f x) ≤ 2.67 * (√(∫ x, x^2 * f x))^3 := by
  have hi₀ : Integrable f := .of_integral_ne_zero (by rw [hm]; norm_num)
  have hi₂ : Integrable (fun x => x^2 * f x) := by
    refine (hi₀.add hi).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    have h : x^2 ≤ 1 + |x|^3 := by
      nlinarith [sq_abs x,abs_nonneg x,mul_nonneg (abs_nonneg x) (sq_nonneg (|x|-1)),
        sq_nonneg (|x|-1)]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (hp x).le),Pi.add_apply]
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h (hp x).le
  let σ := √(∫ x, x^2 * f x)
  have h₂ : 0 < ∫ x, x^2 * f x := integral_pos_of_integrable_nonneg_ne_zero
    (x := 1) (by fun_prop) hi₂ (fun x => mul_nonneg (sq_nonneg _) (hp x).le)
    (by simpa using (hp 1).ne')
  have hs : 0 < σ := sqrt_pos.mpr h₂
  have hs₂ : σ^2 = ∫ x, x^2 * f x := sq_sqrt h₂.le
  let g := fun x => f (σ*x)
  have hg : Continuous g := hf.comp (continuous_const.mul continuous_id')
  have hgl : ConcaveOn ℝ univ (fun x => log (g x)) := by
    refine ⟨convex_univ,fun x _ y _ a b ha hb he => ?_⟩
    have h := hl.2 (mem_univ (σ*x)) (mem_univ (σ*y)) ha hb he
    simp only [smul_eq_mul] at h ⊢
    unfold g
    rwa [mul_add,mul_left_comm σ a,mul_left_comm σ b]
  have h₀ : Integrable g := (integrable_comp_mul_left_iff f hs.ne').mpr hi₀
  have e₀ : (∫ x, g x) = σ⁻¹ := by
    rw [show g = (fun x => f (σ*x)) from rfl,Measure.integral_comp_mul_left,hm,
      abs_of_pos (inv_pos.mpr hs),smul_eq_mul,mul_one]
  have eq₂ : (fun x => (x^2-1)*g x) = fun x =>
      (σ^2)⁻¹ * ((σ*x)^2 * f (σ*x)) - g x := by
    funext x; unfold g; field_simp
  have eq₃ : (fun x => (|x|^3-2.67)*g x) = fun x =>
      (σ^3)⁻¹ * (|σ*x|^3 * f (σ*x)) - 2.67*g x := by
    funext x; unfold g; rw [abs_mul,abs_of_pos hs]; field_simp
  have hj₂ := ((integrable_comp_mul_left_iff _ hs.ne').mpr hi₂).const_mul (σ^2)⁻¹
  have hj₃ := ((integrable_comp_mul_left_iff _ hs.ne').mpr hi).const_mul (σ^3)⁻¹
  have he : (∫ x, (x^2-1)*g x) = 0 := by
    rw [eq₂,integral_sub hj₂ h₀,integral_const_mul,Measure.integral_comp_mul_left
      (fun x => x^2*f x),e₀,← hs₂,abs_of_pos (inv_pos.mpr hs),smul_eq_mul]
    field_simp; ring
  have h := balanced SignedExponential.calibrated hg (fun x => hp (σ*x)) hgl
    (by rw [eq₂]; exact hj₂.sub h₀) (by rw [eq₃]; exact hj₃.sub (h₀.const_mul _)) he
  rw [eq₃,integral_sub hj₃ (h₀.const_mul _),integral_const_mul,integral_const_mul,
    Measure.integral_comp_mul_left (fun x => |x|^3*f x),e₀,abs_of_pos (inv_pos.mpr hs),smul_eq_mul] at h
  change _ ≤ 2.67 * σ^3
  field_simp at h
  linarith only [h]

end SphericalCovering.SignedLocalization
