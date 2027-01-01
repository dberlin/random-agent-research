module

public import FaceNeedleMass

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open MeasureTheory Filter

/-- Reflected densities and their centered comparison model. These
hypotheses separate the two scalar crossing checks from integration. -/
structure Sides (μ : Measure ℝ) (f g : ℝ → ℝ) : Prop where
  pos : Integrable f μ
  neg : Integrable g μ
  firstPos : Integrable (fun x => x*f x) μ
  firstNeg : Integrable (fun x => x*g x) μ
  centered : ∫ x, x*f x ∂μ = ∫ x, x*g x ∂μ

variable {μ : Measure ℝ} {f g p q : ℝ → ℝ}

lemma Sides.comparison (h : Sides μ f g) (k : Sides μ p q) {a b : ℝ} (hb : 0 < b)
    (hp : ∀ᵐ x ∂μ, 0 ≤ (x-a)*(p x-f x)) (hq : ∀ᵐ x ∂μ, 0 ≤ (x-b)*(g x-q x))
    (hm : ∫ x, f x ∂μ = ∫ x, p x ∂μ) : ∫ x, g x ∂μ ≤ ∫ x, q x ∂μ := by
  have h₁ : Integrable (fun x => x*(p x-f x)) μ := by
    simp only [mul_sub]; exact k.firstPos.sub h.firstPos
  have h₂ : Integrable (fun x => x*(g x-q x)) μ := by
    simp only [mul_sub]; exact h.firstNeg.sub k.firstNeg
  have ha := compare_masses hp (k.pos.sub h.pos) h₁
  simp only [mul_sub] at ha
  rw [integral_sub k.pos h.pos,integral_sub k.firstPos h.firstPos,hm,sub_self,mul_zero,
    k.centered,h.centered] at ha
  have h₃ : ∫ x, x*(g x-q x) ∂μ ≤ 0 := by
    simp only [mul_sub]
    rw [integral_sub h.firstNeg k.firstNeg]
    linarith only [ha]
  have he := reflected_mass hb hq (h.neg.sub k.neg) h₂ h₃
  rw [integral_sub h.neg k.neg] at he
  exact sub_nonpos.mp he

lemma Sides.four_ninths (h : Sides μ f g) (k : Sides μ p q) {a b : ℝ} (hb : 0 < b)
    (hp : ∀ᵐ x ∂μ, 0 ≤ (x-a)*(p x-f x)) (hq : ∀ᵐ x ∂μ, 0 ≤ (x-b)*(g x-q x))
    (hm : ∫ x, f x ∂μ = ∫ x, p x ∂μ) (hc : 4*(∫ x, q x ∂μ) = 5*(∫ x, p x ∂μ))
    {u c : ℝ} (hu : 0 ≤ u) (hc' : 0 < c) (hs : ∀ᵐ x ∂μ, 0 ≤ (x-c)*(f x-g x))
    (hi : Integrable (fun x => skew (u*x)*(f x-g x)) μ) :
    4/9*((∫ x, f x ∂μ)+(∫ x, g x ∂μ)) ≤
      1/2*((∫ x, f x ∂μ)+(∫ x, g x ∂μ)) + ∫ x, skew (u*x)*(f x-g x) ∂μ := by
  have hr := h.comparison k hb hp hq hm
  have he : Integrable (fun x => x*(f x-g x)) μ := by
    simp only [mul_sub]; exact h.firstPos.sub h.firstNeg
  have h₀ : ∫ x, x*(f x-g x) ∂μ = 0 := by
    simp only [mul_sub]; rw [integral_sub h.firstPos h.firstNeg,h.centered,sub_self]
  have ht := noisy_no_worse hc' hu hs (h.pos.sub h.neg) he h₀ hi
  rw [integral_sub h.pos h.neg] at ht
  linarith only [hm,hc,hr,ht]

end PachSelection.Orthant.Needle
