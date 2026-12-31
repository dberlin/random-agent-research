module

public import LawKernel
import all ProductLawConverse

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open Finset
open scoped Real
variable {I : Type} [Fintype I] {w b : I → ℝ} {A : ℝ}

lemma scale_sq (w b : I → ℝ) : totalT w b ^ 2 = ∑ i, w i ^ 2 * b i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Use the sharp kernel in the zero-tilt Blaschke test. -/
theorem sharp_parity (hw : ∀ i, 0 < w i) (hn : ∀ i, 0 ≤ b i) (hb : ∀ i, b i < 1)
    (ha : 0 < A) : ∃ g : Cube I → ℝ, (∀ x, |g x| ≤ 1) ∧ HasWeightedDeg w (totalR w b + A) g ∧
      1 - π^2 * totalT w b ^ 2 / (2*A^2) ≤
        unifAvg (fun x => prodDensity b x * walsh univ x * g x) := by
  obtain ⟨p,hp,hi,h₁,h₂,hm,hf⟩ := Cosine.sharp_kernel ha
  have pos (i : I) : 0 < 1 - b i ^ 2 := by nlinarith [hn i,hb i]
  have good (i) : 0 < coordS b i := Real.sqrt_pos.mpr (pos i)
  have act (i) : b i / (1 + coordS b i) < Real.exp (-(0*w i)) := by
    rw [zero_mul,neg_zero,Real.exp_zero,div_lt_one (by linarith [good i])]
    exact (hb i).trans (lt_add_of_pos_right _ (good i))
  obtain ⟨g,hg,hd,he⟩ := blaschke_filtered_test hw hn hb (t := 0) le_rfl ha hp hi h₁ h₂ hm hf act
  have ratio (i : I) : coordS b i / coordS b i - coordS b i^2 = b i^2 := by
    rw [div_self (good i).ne',coordS,Real.sq_sqrt (pos i).le]
    ring
  refine ⟨g,hg,?_,?_⟩
  · simpa only [zero_mul,Real.cosh_zero,Real.sinh_zero,mul_one,mul_zero,sub_zero,div_one,totalR]
      using hd
  · rw [scale_sq]
    simpa only [zero_mul,Real.cosh_zero,Real.sinh_zero,mul_one,mul_zero,sub_zero,div_one,
      Real.exp_zero,one_mul,prod_const_one,ratio] using he

end PartialComposition.ProductLaw.Finite
