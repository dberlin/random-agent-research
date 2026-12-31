module

public import LawWindow
public import LawPositive

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Cosine
open MeasureTheory
open scoped Real ComplexConjugate FourierTransform Convolution

def pulse (x : ℝ) : ℂ := window x
def amplitude (x : ℝ) : ℂ := corr x
def power (x : ℝ) : ℝ := (𝓕 pulse x).re ^ 2

lemma continuous_amplitude : Continuous amplitude := by
  have hc : Continuous corr := by
    unfold corr
    refine continuous_of_dominated (bound := window) ?_ ?_ window_int ?_
    · exact fun t => (pair_cont t).aestronglyMeasurable
    · intro t
      refine ae_of_all _ fun x => ?_
      rw [pair,Real.norm_of_nonneg (mul_nonneg (bounds _).1 (bounds _).1)]
      exact mul_le_of_le_one_right (bounds _).1 (bounds _).2
    · exact ae_of_all _ fun x => continuous_const.mul
        (window_cont.comp (continuous_id.sub continuous_const))
  exact Complex.continuous_ofReal.comp hc

lemma amplitude_int : Integrable amplitude := by
  apply continuous_amplitude.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1)) ?_
  intro x hx
  apply abs_le.mp
  exact le_of_not_gt fun h => hx (by simp [amplitude,vanishes h])

lemma real_transform (ξ : ℝ) : ((𝓕 pulse ξ).re : ℂ) = 𝓕 pulse ξ := by
  apply Complex.conj_eq_iff_re.mp
  rw [Real.fourier_real_eq_integral_exp_smul,← integral_conj]
  refine Eq.trans ?_ (integral_neg_eq_self (μ := volume)
    (fun x : ℝ => Complex.exp (↑(-2*π*x*ξ)*Complex.I) • pulse x))
  apply integral_congr_ae
  filter_upwards with x
  simp only [pulse,even,smul_eq_mul,map_mul,← Complex.exp_conj,Complex.conj_ofReal,
    map_neg,Complex.conj_I,mul_neg,neg_mul,Complex.ofReal_neg,neg_neg]

theorem spectrum (ξ : ℝ) : 𝓕 amplitude ξ = (power ξ : ℂ) := by
  have eq : amplitude = pulse ⋆[ContinuousLinearMap.mul ℂ ℂ] pulse := by
    funext t
    change ((∫ x, pair t x : ℝ) : ℂ) = ∫ x, pulse x * pulse (t-x)
    rw [← integral_complex_ofReal]
    simp only [pair,Complex.ofReal_mul,pulse]
  rw [eq,Real.fourier_mul_convolution_eq (show Integrable pulse from window_int.ofReal)
    (show Integrable pulse from window_int.ofReal),power,Complex.ofReal_pow,sq,real_transform]

theorem power_int : Integrable power := by
  have hc : Continuous (𝓕 pulse) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ (show Integrable pulse from window_int.ofReal)
  exact integrable_spectrum amplitude_int continuous_amplitude ((Complex.continuous_re.comp hc).pow 2)
    (fun _ => sq_nonneg _) spectrum

theorem invert (v : ℝ) :
    (∫ x : ℝ, (power x : ℂ) * Complex.exp (↑(2*π*v*x)*Complex.I)) = (corr v : ℂ) := by
  have hi : Integrable (𝓕 amplitude) := by rw [funext spectrum]; exact power_int.ofReal
  have h := amplitude_int.fourierInv_fourier_eq hi (continuous_amplitude.continuousAt (x := v))
  rw [Real.fourierInv_eq'] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with x
  rw [spectrum,smul_eq_mul,mul_comm (power x : ℂ),show inner ℝ x v = v*x from rfl,mul_assoc (2*π)]

end PartialComposition.ProductLaw.Cosine
