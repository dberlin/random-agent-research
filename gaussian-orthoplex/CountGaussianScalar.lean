module

public import SecantGaussian

@[expose] public section
open MeasureTheory ProbabilityTheory Set

namespace GaussianOrthoplex
open Secant

private theorem section_scale {g : ℝ → ℝ} {t : ℝ} (hp : 0 < g t) (f : ℝ → ℝ) :
    (∫ x in Iic t, f x * g x ∂gaussianReal 0 1) =
      gaussianPDFReal 0 1 0 * g t * ∫ x in Iic t, f x * density (normalized g t) x := by
  rw [← integral_indicator measurableSet_Iic, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_const_mul, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : x ∈ Iic t
  · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, standard_pdf_exp x, density,
      normalized, tiltWeight]
    field_simp
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

private theorem normalized_mass_eq {H : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (he : H =ᵐ[volume.restrict (Iic t)] (Icc (-t) t).indicator (fun _ => (1 : ℝ))) :
    raw t (density H) = tiltIntegral t 0 (fun _ => 1) := by
  rw [tiltIntegral, ← test_integral (neg_le_self ht.le)]
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  rw [density, hx]
  by_cases h : x ∈ Icc (-t) t <;> simp [h]

/-- Equality fixes the trace of the section, not only its negative tail. -/
theorem section_scalar_eq {t F : ℝ} {g : ℝ → ℝ} (ht : 0 < t) (hF : 0 < F)
    (hm : Measurable g) (hn : ∀ x, 0 ≤ g x) (hp : ∀ x ∈ Ioo (-t) t, 0 < g x)
    (hgt : 0 < g t) (hc : ∀ a b x y : ℝ, 0 < a → 0 < b → a + b = 1 →
      g x ^ a * g y ^ b ≤ g (a * x + b * y))
    (hZ : (∫ x in Iic t, g x ∂gaussianReal 0 1) = F) :
    let q := (gaussianReal 0 1).real (Icc (-t) t)
    let φ := gaussianPDFReal 0 1 t
    let θ := φ * g t / F
    let L := (1 - 2 * t * φ / q) * (2 - φ / (q * θ))
    let R := (∫ x in Iic t, (x ^ 2 + t * x) * g x ∂gaussianReal 0 1) / F
    L = R → θ = φ / q := by
  intro q φ θ L R he
  let D := density (normalized g t)
  let Q := tiltIntegral t 0 (fun _ => 1)
  let c := gaussianPDFReal 0 1 0
  have h0 : 0 < c := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hφ : 0 < φ := gaussianPDFReal_pos 0 1 t one_ne_zero
  have hQ : 0 < Q := tiltIntegral_one_pos 0 ht
  have hq : q = c * Q := standard_mass_exp ht
  have hmass : F = c * g t * raw t D := by
    rw [← hZ]
    simpa only [one_mul, c, D, raw] using section_scale hgt (fun _ => 1)
  have hcost : R = c * g t * Secant.moment t D / F := by
    unfold R
    rw [section_scale hgt (fun x => x ^ 2 + t * x)]
    simp only [Secant.moment, D, c, show ∀ x : ℝ, x * (x + t) = x ^ 2 + t * x by intro x; ring]
  have hr : 1 - 2 * t * φ / q = tiltMean t 0 (fun x => x ^ 2) := by
    have hpdf : φ = c * tiltWeight 0 t := standard_pdf_exp t
    rw [tiltMean_zero_sq_boundary ht, hpdf, hq]
    change 1 - 2 * t * (c * tiltWeight 0 t) / (c * Q) = 1 - 2 * t * tiltWeight 0 t / Q
    field_simp
  have hratio : φ / (q * θ) = raw t D / Q := by
    unfold θ
    rw [hq, hmass, ← mul_div_assoc, div_div_eq_mul_div]
    field_simp
  unfold L at he
  rw [hr, hratio, hcost, eq_div_iff hF.ne', hmass, mul_left_comm _ (c * g t)] at he
  have h := (normalized_hyp ht hm hn hp hgt hc).transfer
    (fun _ hb hb' l => tiltedInterval_nonneg ht hb hb' l)
  have hm' : raw t D = Q := normalized_mass_eq ht (h.2 (mul_left_cancel₀ (mul_pos h0 hgt).ne' he))
  unfold θ
  rw [hmass, hm', hq]
  field_simp

end GaussianOrthoplex
