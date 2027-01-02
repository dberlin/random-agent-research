module

public import SignedProductLaw
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedProductMoments
open MeasureTheory Real Finset SignedRegularCone

/-- The probability law of (sig:true), before taking the direction. -/
def trueLaw (p : ℕ) (K : ℝ) : Measure (Fin p → ℝ) :=
  (volume.restrict (positiveCone p)).withDensity (fun b =>
    ENNReal.ofReal (SphericalCovering.density (form p K) b / mass p K))

/-- Density of the true law relative to the independent coordinates in (sig:norm). -/
def ratio (p : ℕ) (K m : ℝ) (b : Fin p → ℝ) : ℝ :=
  exp (-((p:ℝ)*τ K m*shift m b^2)/2) / normalizer p K m

variable {p : ℕ} {K m : ℝ}

lemma ratio_measurable : Measurable (ratio p K m) := by
  unfold ratio shift U X
  fun_prop

lemma trueLaw_cone (p : ℕ) (K : ℝ) : ∀ᵐ b ∂trueLaw p K, b ∈ positiveCone p :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem open_positiveCone.measurableSet)

namespace Law
variable (a : Law p K m)
include a

lemma true_probability : IsProbabilityMeasure (trueLaw p K) := by
  have hi := a.toRange.integrable.integrableOn (s := positiveCone p)
  rw [isProbabilityMeasure_iff,trueLaw,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (by
      exact ae_of_all _ fun _ => div_nonneg (exp_pos _).le a.mass_pos.le),integral_div]
  exact (congrArg ENNReal.ofReal (div_self a.mass_pos.ne')).trans ENNReal.ofReal_one

lemma ratio_pos (b : Fin p → ℝ) : 0 < ratio p K m b :=
  div_pos (exp_pos _) (normalizer_pos a.toRange a.pos)

lemma ratio_eq (b : Fin p → ℝ) : ratio p K m b = tilt p K m b / normalizer p K m := by
  rw [ratio,tilt_eq a.toRange a.pos,shift,τ]
  simp only [U,X,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    sub_div,div_self a.hp.ne']

/-- Pointwise cancellation of the one-coordinate density factors. -/
lemma ratio_product (b : Fin p → ℝ) :
    (∏ i, density p K m (b i)) * ratio p K m b =
      SphericalCovering.density (form p K) b / SignedRegularCone.mass p K := by
  simp only [density,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,zeroMoment]
  rw [a.ratio_eq,SignedRegularCone.normalizer_eq a.toRange]
  have h₀ := bell_mass_pos a.toRange a.pos
  have h₁ := a.mass_pos
  field_simp
  rw [mul_comm,tilt_product a.toRange,neg_div]

/-- Equality of measures, not only agreement on functions of V. -/
theorem trueLaw_eq : trueLaw p K = (joint p K m).withDensity
    (fun b => ENNReal.ofReal (ratio p K m b)) := by
  have hm : Measurable (fun b : Fin p → ℝ => ∏ i, density p K m (b i)) :=
    Finset.measurable_fun_prod _ fun i _ => pdf_meas.comp (measurable_pi_apply i)
  rw [trueLaw,a.joint_eq,← withDensity_mul _ hm.ennreal_ofReal ratio_measurable.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards with b
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (prod_nonneg fun i _ => (a.pdf_pos (b i)).le),
    a.ratio_product]

lemma true_absolutelyContinuous : trueLaw p K ≪ joint p K m := by
  rw [a.trueLaw_eq]
  exact withDensity_absolutelyContinuous _ _

/-- The Radon–Nikodym derivative in (sig:norm), with respect to the product law. -/
theorem rnDeriv_trueLaw : (trueLaw p K).rnDeriv (joint p K m) =ᵐ[joint p K m]
    fun b => ENNReal.ofReal (ratio p K m b) := by
  have := a.joint_probability
  rw [a.trueLaw_eq]
  exact Measure.rnDeriv_withDensity _ ratio_measurable.ennreal_ofReal

lemma true_integrable_iff {f : (Fin p → ℝ) → ℝ} :
    Integrable f (trueLaw p K) ↔ Integrable (fun b => f b * ratio p K m b) (joint p K m) := by
  rw [a.trueLaw_eq,integrable_withDensity_iff ratio_measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (a.ratio_pos _).le]

lemma true_integral (f : (Fin p → ℝ) → ℝ) :
    (∫ b, f b ∂trueLaw p K) = ∫ b, f b * ratio p K m b ∂joint p K m := by
  rw [a.trueLaw_eq,integral_withDensity_eq_integral_toReal_smul ratio_measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (a.ratio_pos _).le,smul_eq_mul,mul_comm]

lemma expect_eq (f : ℝ → ℝ) : expect p K f = ∫ b, f (V b) ∂trueLaw p K := by
  rw [product_transfer a.toRange a.pos,a.product_eq,a.true_integral,← integral_div]
  simp only [a.ratio_eq,mul_div_assoc]

end Law
end SphericalCovering.SignedProductMoments
