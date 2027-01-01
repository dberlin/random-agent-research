module

public import SecantTransfer
public import TiltRadiusComparison
public import PressureBenchmark

@[expose] public section
open MeasureTheory ProbabilityTheory Set

namespace GaussianOrthoplex.Secant
noncomputable section

variable {t F : ℝ} {g : ℝ → ℝ}

def normalized (g : ℝ → ℝ) (t x : ℝ) := g x / g t

theorem normalized_hyp (ht : 0 < t) (hm : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hp : ∀ x ∈ Ioo (-t) t, 0 < g x) (hgt : 0 < g t)
    (hc : ∀ a b x y : ℝ, 0 < a → 0 < b → a + b = 1 →
      g x ^ a * g y ^ b ≤ g (a * x + b * y)) : Hyp t (normalized g t) := by
  refine ⟨ht, hm.div_const _, fun x => div_nonneg (hn x) hgt.le, div_self hgt.ne', ?_, ?_⟩
  · have hs : Ioo (-t) t ⊆ {x | 0 < normalized g t x} :=
      fun x hx => div_pos (hp x hx) hgt
    intro x hx
    exact (interior_maximal hs isOpen_Ioo) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  apply concave_log
  intro a b x y ha hb hab
  unfold normalized
  rw [Real.div_rpow (hn x) hgt.le, Real.div_rpow (hn y) hgt.le, div_mul_div_comm,
    ← Real.rpow_add hgt, hab, Real.rpow_one]
  exact div_le_div_of_nonneg_right (hc a b x y ha hb hab) hgt.le

private theorem gaussian_setIntegral {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ x in s, f x ∂gaussianReal 0 1) = ∫ x in s, gaussianPDFReal 0 1 x * f x := by
  rw [← integral_indicator hs, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator hs]
  apply integral_congr_ae
  exact ae_of_all _ fun x => (indicator_mul_right s (gaussianPDFReal 0 1) f).symm

private theorem normalized_product (hgt : 0 < g t) (x : ℝ) :
    gaussianPDFReal 0 1 x * g x = gaussianPDFReal 0 1 0 * g t * density (normalized g t) x := by
  rw [standard_pdf_exp x, density, normalized, tiltWeight]
  field_simp

private theorem scaled_mass (hgt : 0 < g t) :
    (∫ x in Iic t, g x ∂gaussianReal 0 1) =
      gaussianPDFReal 0 1 0 * g t * raw t (density (normalized g t)) := by
  rw [gaussian_setIntegral measurableSet_Iic, raw, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (normalized_product hgt))

private theorem scaled_moment (hgt : 0 < g t) :
    (∫ x in Iic t, (x ^ 2 + t * x) * g x ∂gaussianReal 0 1) =
      gaussianPDFReal 0 1 0 * g t * moment t (density (normalized g t)) := by
  rw [gaussian_setIntegral measurableSet_Iic, moment, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [mul_left_comm (gaussianPDFReal 0 1 x), normalized_product hgt x]
  ring

private theorem tail_zero (ht : 0 < t) (hgt : 0 < g t)
    (he : normalized g t =ᵐ[volume.restrict (Iic t)] (Icc (-t) t).indicator (fun _ => (1 : ℝ))) :
    (∫ x in Iio (-t), g x ∂gaussianReal 0 1) = 0 := by
  rw [gaussian_setIntegral measurableSet_Iio]
  have hs : Iio (-t) ⊆ Iic t := fun _ hx => le_trans (le_of_lt hx) (neg_le_self ht.le)
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs he,
    ae_restrict_mem measurableSet_Iio] with x hx hx'
  rw [normalized_product hgt, density, hx, indicator_of_notMem
    (show x ∉ Icc (-t) t from fun hm => (not_le.mpr (show x < -t from hx')) hm.1)]
  simp

private theorem scaled_radius (ht : 0 < t) :
    1 - 2 * t * gaussianPDFReal 0 1 t / (gaussianReal 0 1).real (Icc (-t) t) =
      tiltMean t 0 (fun x => x ^ 2) := by
  have h0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hq := tiltIntegral_one_pos 0 ht
  rw [tiltMean_zero_sq_boundary ht, standard_mass_exp ht, standard_pdf_exp t]
  change 1 - 2 * t * (gaussianPDFReal 0 1 0 * tiltWeight 0 t) /
    (gaussianPDFReal 0 1 0 * tiltIntegral t 0 (fun _ => 1)) = _
  field_simp

private theorem scaled_ratio (ht : 0 < t) (hgt : 0 < g t)
    (hZ : (∫ x in Iic t, g x ∂gaussianReal 0 1) = F) :
    gaussianPDFReal 0 1 t / ((gaussianReal 0 1).real (Icc (-t) t) *
      (gaussianPDFReal 0 1 t * g t / F)) =
      raw t (density (normalized g t)) / tiltIntegral t 0 (fun _ => 1) := by
  have h0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hp := gaussianPDFReal_pos 0 1 t one_ne_zero
  have hq := tiltIntegral_one_pos 0 ht
  rw [standard_mass_exp ht, ← hZ, scaled_mass hgt, ← mul_div_assoc, div_div_eq_mul_div]
  change gaussianPDFReal 0 1 t * (gaussianPDFReal 0 1 0 * g t * raw t (density (normalized g t))) /
    (gaussianPDFReal 0 1 0 * tiltIntegral t 0 (fun _ => 1) * (gaussianPDFReal 0 1 t * g t)) = _
  field_simp

theorem section_transfer (ht : 0 < t) (hF : 0 < F) (hgt : 0 < g t)
    (hZ : (∫ x in Iic t, g x ∂gaussianReal 0 1) = F) (h : Hyp t (normalized g t))
    (bound : ∀ b : ℝ, -2 * t ≤ b → b ≤ t / 2 → ∀ l : ℝ,
      0 ≤ intervalObjective t b l ∧ (intervalObjective t b l = 0 → b = -t ∧ l = 0)) :
    let q := (gaussianReal 0 1).real (Icc (-t) t)
    let φ := gaussianPDFReal 0 1 t
    let θ := φ * g t / F
    let L := (1 - 2 * t * φ / q) * (2 - φ / (q * θ))
    let R := (∫ x in Iic t, (x ^ 2 + t * x) * g x ∂gaussianReal 0 1) / F
    L ≤ R ∧ (L = R → (∫ x in Iio (-t), g x ∂gaussianReal 0 1) = 0) := by
  have hC := mul_pos (gaussianPDFReal_pos 0 1 0 one_ne_zero) hgt
  have hm := hZ.symm.trans (scaled_mass hgt)
  obtain ⟨hle, heq⟩ := h.transfer bound
  dsimp only
  rw [scaled_radius ht, scaled_ratio ht hgt hZ, scaled_moment hgt, le_div_iff₀ hF,
    eq_div_iff hF.ne', hm, mul_left_comm _ (gaussianPDFReal 0 1 0 * g t)]
  exact ⟨mul_le_mul_of_nonneg_left hle hC.le,
    fun he => tail_zero ht hgt (heq (mul_left_cancel₀ hC.ne' he))⟩

end
end GaussianOrthoplex.Secant
