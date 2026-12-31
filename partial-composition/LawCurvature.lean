module

public import LawSpectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Cosine
open MeasureTheory Filter Topology Real

lemma mass : (∫ x, power x) = corr 0 := by
  apply Complex.ofReal_injective
  simpa only [mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,integral_complex_ofReal]
    using invert 0

private lemma difference (t : ℝ) :
    Integrable (fun x => power x - power x * cos (2*π*t*x)) ∧
    (∫ x, power x - power x * cos (2*π*t*x)) = corr 0 - corr t := by
  let f (x : ℝ) : ℂ := (power x : ℂ)*Complex.exp (↑(2*π*t*x)*Complex.I)
  have hf : Integrable f := by
    refine power_int.norm.mono' (power_int.ofReal.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (ae_of_all _ fun x => ?_)
    change ‖(power x : ℂ)*Complex.exp (↑(2*π*t*x)*Complex.I)‖ ≤ ‖power x‖
    rw [norm_mul,Complex.norm_real,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hr (x : ℝ) : power x*cos (2*π*t*x) = (f x).re := by
    simp only [f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hr]
  have hre : Integrable (fun x => (f x).re) := hf.re
  refine ⟨power_int.sub hre,?_⟩
  rw [integral_sub power_int hre,mass]
  have r := Complex.reCLM.integral_comp_comm hf
  change (∫ x, (f x).re) = (∫ x, f x).re at r
  rw [r,show (∫ x, f x) = (corr t : ℂ) from invert t,Complex.ofReal_re]

def trial (t x : ℝ) := (2*π*x*sinc (π*t*x))^2 * power x

private lemma trial_eq {t : ℝ} (ht : 0 < t) : trial t = fun x =>
    2/t^2 * (power x - power x*cos (2*π*t*x)) := by
  funext x
  have e : 2*π*x*sinc (π*t*x) = 2/t * sin (π*t*x) := by
    by_cases h : x = 0
    · simp [h]
    rw [sinc_of_ne_zero (by positivity)]
    field_simp
  rw [trial,e,mul_pow,sin_sq_eq_half_sub,show 2*(π*t*x) = 2*π*t*x by ring]
  ring

lemma trial_estimate {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    Integrable (trial t) ∧ (∫ x, trial t x) ≤ π^2*corr 0 := by
  obtain ⟨hi,he⟩ := difference t
  rw [trial_eq ht]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,he]
  have low := corr_lower (show |t| ≤ 1 by rwa [abs_of_pos ht])
  have e := mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos (x := π*t)) corr_pos.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [low,e]

/-- The sharp second-moment inequality: the Fourier convention uses
    cycles, so the moment is taken in angular frequency. -/
theorem curvature : Integrable (fun x => (2*π*x)^2 * power x) ∧
    (∫ x, (2*π*x)^2 * power x) ≤ π^2*corr 0 := by
  let a (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have h (n) := trial_estimate (show 0 < a n by unfold a; positivity)
    (one_div_le_one_div_of_le zero_lt_one (le_add_of_nonneg_left (Nat.cast_nonneg n)) |>.trans
      (show (1:ℝ)/1 ≤ 1 by norm_num))
  have pos : 0 ≤ π^2*corr 0 := mul_nonneg (sq_nonneg _) corr_pos.le
  refine pass pos (F := fun n => trial (a n)) (fun n => (h n).1)
    (fun n x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ (Eventually.of_forall fun n => (h n).2)
  intro x
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Continuous (fun t => trial t x) := by unfold trial; fun_prop
  simpa only [Function.comp_def,trial,mul_zero,zero_mul,sinc_zero,mul_one] using
    (ht.continuousAt.tendsto.comp ha)

end PartialComposition.ProductLaw.Cosine
