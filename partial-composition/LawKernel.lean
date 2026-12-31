module

public import LawCurvature

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Cosine
open MeasureTheory Real

/-- A probability density of Fourier bandwidth `A` and angular second
    moment at most `π²/A²`, obtained by scaling the cosine window. -/
theorem sharp_kernel {A : ℝ} (hA : 0 < A) :
    ∃ p : ℝ → ℝ, (∀ x, 0 ≤ p x) ∧ Integrable p ∧ (∫ x, p x) = 1 ∧
      Integrable (fun x => x^2 * p x) ∧ (∫ x, x^2 * p x) ≤ π^2/A^2 ∧
      ∀ ω : ℝ, A < |ω| → (∫ x : ℝ, (p x : ℂ)*Complex.exp (Complex.I*(ω*x : ℝ))) = 0 := by
  let c := A/(2*π)
  have hc : 0 < c := by unfold c; positivity
  have hz := corr_pos
  let p (x : ℝ) := c/corr 0 * power (c*x)
  have second : (fun x => x^2*p x) = fun x =>
      c/(A^2*corr 0) * ((2*π*(c*x))^2 * power (c*x)) := by
    funext x
    have e : 2*π*(c*x) = A*x := by unfold c; field_simp
    rw [e]
    unfold p
    field_simp
  refine ⟨p,fun _ => mul_nonneg (by positivity) (sq_nonneg _),
    (power_int.comp_mul_left' hc.ne').const_mul _,?_,?_,?_,?_⟩
  · unfold p
    rw [integral_const_mul,Measure.integral_comp_mul_left power c,mass,abs_inv,
      abs_of_pos hc,smul_eq_mul]
    field_simp
  · rw [second]
    exact (curvature.1.comp_mul_left' hc.ne').const_mul _
  · rw [second,integral_const_mul,Measure.integral_comp_mul_left
      (fun x => (2*π*x)^2 * power x) c,abs_inv,abs_of_pos hc,smul_eq_mul]
    calc
      _ ≤ c/(A^2*corr 0) * (c⁻¹*(π^2*corr 0)) := by gcongr; exact curvature.2
      _ = π^2/A^2 := by field_simp
  · intro ω hω
    have van : corr (ω/A) = 0 := vanishes (by rw [abs_div,abs_of_pos hA,one_lt_div hA]; exact hω)
    let g (x : ℝ) := (power x : ℂ)*Complex.exp (↑(2*π*(ω/A)*x)*Complex.I)
    have e : (fun x : ℝ => (p x : ℂ)*Complex.exp (Complex.I*(ω*x : ℝ))) =
        fun x => ((c/corr 0 : ℝ) : ℂ)*g (c*x) := by
      funext x
      have phase : 2*π*(ω/A)*(c*x) = ω*x := by unfold c; field_simp
      unfold g p
      rw [phase,Complex.ofReal_mul,mul_assoc,mul_comm Complex.I]
    have hg : (∫ x, g x) = 0 := by rw [show (∫ x, g x) = (corr (ω/A) : ℂ) from invert _,van]; rfl
    rw [e,integral_const_mul,Measure.integral_comp_mul_left g c,hg,smul_zero,mul_zero]

end PartialComposition.ProductLaw.Cosine
