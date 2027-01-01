module

public import SecantNormalization
public import TiltIntervalMinimum

@[expose] public section
open MeasureTheory ProbabilityTheory Set

namespace GaussianOrthoplex

/-- The Gaussian scalar inequality for a finite log-concave function. No global upper
bound or moment assumptions are needed. Equality determines the section on `Iic t`. -/
theorem logConcave_scalar {t : ℝ} {H : ℝ → ℝ} (ht : 0 < t) (hm : Measurable H)
    (hn : ∀ x, 0 ≤ H x) (htrace : H t = 1)
    (hp : Icc (-t / 2) (t / 2) ⊆ interior {x | 0 < H x})
    (hc : ∀ a b x y : ℝ, 0 < a → 0 < b → a + b = 1 →
      H x ^ a * H y ^ b ≤ H (a * x + b * y)) :
    let q := tiltIntegral t 0 (fun _ => 1)
    let r := tiltMean t 0 (fun x => x ^ 2)
    let Z := ∫ x in Iic t, tiltWeight 0 x * H x
    let M := ∫ x in Iic t, x * (x + t) * (tiltWeight 0 x * H x)
    r * (2 - Z / q) * Z ≤ M ∧ (r * (2 - Z / q) * Z = M →
      H =ᵐ[volume.restrict (Iic t)] (Icc (-t) t).indicator (fun _ => (1 : ℝ))) := by
  have h : Secant.Hyp t H := ⟨ht, hm, hn, htrace, hp, Secant.concave_log hc⟩
  exact h.transfer (fun _ hb hb' l => tiltedInterval_nonneg ht hb hb' l)

/-- Unnormalized section form, with equality forcing zero mass below `-t`. -/
theorem section_scalar {t F : ℝ} {g : ℝ → ℝ} (ht : 0 < t) (hF : 0 < F)
    (hm : Measurable g) (hn : ∀ x, 0 ≤ g x) (hp : ∀ x ∈ Ioo (-t) t, 0 < g x)
    (hgt : 0 < g t) (hc : ∀ a b x y : ℝ, 0 < a → 0 < b → a + b = 1 →
      g x ^ a * g y ^ b ≤ g (a * x + b * y))
    (hZ : (∫ x in Iic t, g x ∂gaussianReal 0 1) = F) :
    let q := (gaussianReal 0 1).real (Icc (-t) t)
    let φ := gaussianPDFReal 0 1 t
    let θ := φ * g t / F
    let L := (1 - 2 * t * φ / q) * (2 - φ / (q * θ))
    let R := (∫ x in Iic t, (x ^ 2 + t * x) * g x ∂gaussianReal 0 1) / F
    L ≤ R ∧ (L = R → (∫ x in Iio (-t), g x ∂gaussianReal 0 1) = 0) :=
  Secant.section_transfer ht hF hgt hZ (Secant.normalized_hyp ht hm hn hp hgt hc)
    (fun _ hb hb' l => tiltedInterval_nonneg ht hb hb' l)

end GaussianOrthoplex
