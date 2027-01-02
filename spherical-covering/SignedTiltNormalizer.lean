module

public import SignedProductLaw
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedTiltNormalizer
open Real MeasureTheory ProbabilityTheory

variable {p : ℕ} {v τ : ℝ}

private lemma exp_upper {a : ℝ} (ha : 0 ≤ a) : exp (-a) ≤ 1-a+a^2/2 := by
  let f := fun x : ℝ => 1-x+x^2/2-exp (-x)
  have hd (x : ℝ) : HasDerivAt f (exp (-x)+x-1) x := by
    have hi := hasDerivAt_id' x
    refine (((hi.const_sub 1).fun_add ((hi.pow 2).div_const 2)).fun_sub hi.neg.exp).congr_deriv ?_
    norm_num
    ring
  have hm : MonotoneOn f (Set.Icc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x _
    rw [(hd x).deriv]
    linarith only [add_one_le_exp (-x)]
  have := hm (Set.left_mem_Icc.mpr ha) (Set.right_mem_Icc.mpr ha) ha
  simpa [f] using this

/- The two recurrences for a complex power give the vertical-segment estimate
without differentiation. The real comparison point c need not equal z.re. -/
private lemma disk_power {z : ℂ} (hz : ‖z‖ ≤ 1) {c : ℝ} (hc : |c| ≤ 1) (p : ℕ) :
    |(z^p).im| ≤ p*|z.im| ∧
    |(z^p).re-c^p| ≤ p*|z.re-c|+(p:ℝ)*(p-1)*z.im^2/2 := by
  have hr := (Complex.abs_re_le_norm z).trans hz
  induction p with
  | zero => simp
  | succ p ih =>
    have hrp := (Complex.abs_re_le_norm (z^p)).trans (by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz : ‖z^p‖ ≤ 1)
    have hcp : |c^p| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hc
    rw [pow_succ,pow_succ,Complex.mul_im,Complex.mul_re,Nat.cast_succ]
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hrp (abs_nonneg z.im),
        mul_le_mul_of_nonneg_left hr (abs_nonneg (z^p).im),ih.1]
    rw [show (z^p).re*z.re-(z^p).im*z.im-c^p*c =
        ((z^p).re-c^p)*z.re+c^p*(z.re-c)-(z^p).im*z.im by ring]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul,abs_mul,abs_mul]
    have hy := mul_le_mul_of_nonneg_right ih.1 (abs_nonneg z.im)
    rw [mul_assoc,← sq,sq_abs] at hy
    linarith only [hy,ih.2,mul_le_mul_of_nonneg_right hcp (abs_nonneg (z.re-c)),
      mul_le_mul_of_nonneg_left hr (abs_nonneg ((z^p).re-c^p))]

/-- Scalar comparison in the unit disk, including negative real parts. -/
theorem characteristic_power {z : ℂ} (hz : ‖z‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a)
    (hr : 1-a ≤ z.re) (p : ℕ) :
    exp (p * (-a)) - p*a^2/2 - (p:ℝ)*(p-1)*z.im^2/2 ≤ (z^p).re := by
  let c := max (exp (-a)) z.re
  have h₁ : exp (-a) ≤ c := le_max_left _ _
  have hc : |c| ≤ 1 := by
    rw [abs_of_nonneg ((exp_pos _).le.trans h₁)]
    exact max_le (exp_le_one_iff.mpr (neg_nonpos.mpr ha))
      ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hz))
  have hd : |z.re-c| ≤ a^2/2 := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _)),sub_le_iff_le_add]
    exact max_le (by linarith only [exp_upper ha,hr]) (le_add_of_nonneg_left (by positivity))
  rw [exp_nat_mul]
  linarith only [(abs_le.mp (disk_power hz hc p).2).1,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p : (0:ℝ) ≤ p),
    pow_le_pow_left₀ (exp_pos _).le h₁ p]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {U : ℝ → ℝ}

/-- Characteristic function of a single centered coordinate. -/
def φ (ν : Measure ℝ) (U : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∫ t, Complex.exp (↑(x*U t) * Complex.I) ∂ν

private lemma phase_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun t => Complex.exp (↑(f t)*Complex.I)) μ := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  exact ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le

/-- The moment assumptions on U in the comparison product law. -/
structure Centered (ν : Measure ℝ) (U : ℝ → ℝ) (v : ℝ) : Prop where
  measurable : Measurable U
  int₁ : Integrable U ν
  int₂ : Integrable (fun t => U t ^ 2) ν
  int₃ : Integrable (fun t => |U t| ^ 3) ν
  mean : (∫ t, U t ∂ν) = 0
  second : (∫ t, U t ^ 2 ∂ν) = v
  third : (∫ t, |U t| ^ 3 ∂ν) ≤ 3
  le_one : v ≤ 1

omit [IsProbabilityMeasure ν] in
lemma Centered.nonneg (h : Centered ν U v) : 0 ≤ v := by
  rw [← h.second]
  exact integral_nonneg fun _ => sq_nonneg _

lemma Centered.components (h : Centered ν U v) (x : ℝ) :
    ‖φ ν U x‖ ≤ 1 ∧ 1-v*x^2/2 ≤ (φ ν U x).re ∧ |(φ ν U x).im| ≤ |x|^3/2 := by
  have hi := phase_integrable (μ := ν) (f := fun t => x*U t) (measurable_const.mul h.measurable)
  have hre : (φ ν U x).re = ∫ t, cos (x*U t) ∂ν := by
    simpa only [φ,RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] using (integral_re hi).symm
  have him : (φ ν U x).im = ∫ t, sin (x*U t) ∂ν := by
    simpa only [φ,RCLike.im_to_complex,Complex.exp_ofReal_mul_I_im] using (integral_im hi).symm
  rw [hre,him]
  refine ⟨?_,?_,?_⟩
  · unfold φ
    refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ))
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)).trans_eq ?_
    simp
  · have hc : Integrable (fun t => cos (x*U t)) ν := by
      simpa only [RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] using hi.re
    have hl := integral_mono ((integrable_const (1:ℝ)).sub (h.int₂.const_mul (x^2/2))) hc
      (fun t => by dsimp; nlinarith only [one_sub_sq_div_two_le_cos (x := x*U t)])
    simp only [Pi.sub_apply] at hl
    rw [integral_sub (integrable_const _) (h.int₂.const_mul _),integral_const_mul,h.second] at hl
    simp only [integral_const,probReal_univ,one_smul] at hl
    linarith only [hl]
  have hs : Integrable (fun t => sin (x*U t)) ν := by
    simpa only [RCLike.im_to_complex,Complex.exp_ofReal_mul_I_im] using hi.im
  have hl := norm_integral_le_of_norm_le (f := fun t => x*U t-sin (x*U t))
    (h.int₃.const_mul (|x|^3/6)) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]
      refine (abs_sub_sin_le _).trans_eq ?_
      rw [abs_mul,mul_pow]; ring)
  rw [integral_sub (h.int₁.const_mul _) hs,integral_const_mul,h.mean,mul_zero,zero_sub,
    norm_neg,Real.norm_eq_abs,integral_const_mul] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left h.third (show 0 ≤ |x|^3 by positivity)]

/-- The two errors are fourth and sixth powers in the Fourier argument. -/
theorem Centered.power (h : Centered ν U v) (p : ℕ) (x : ℝ) :
    exp (p * (-(v*x^2/2))) - p*x^4/8 - (p:ℝ)^2*x^6/8 ≤ ((φ ν U x)^p).re := by
  obtain ⟨hn,hr,hi⟩ := h.components x
  have hv := h.nonneg
  have hv₂ := pow_le_one₀ hv h.le_one (n := 2)
  have hi₂ := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs,div_pow,← pow_mul,show (3:ℕ)*2 = 6 by decide,
    (by decide : Even 6).pow_abs x] at hi₂
  refine le_trans ?_ (characteristic_power hn (by positivity : 0 ≤ v*x^2/2) hr p)
  linarith only [mul_le_mul_of_nonneg_right hv₂ (show 0 ≤ p*x^4 by positivity),
    mul_le_mul_of_nonneg_left hi₂ (sq_nonneg (p:ℝ)),
    show 0 ≤ p*(φ ν U x).im^2 by positivity]

local notation "γ" => gaussianReal 0 1

private lemma gaussian_moment (n : ℕ) :
    (∫ x : ℝ, |x|^n ∂γ) =
      (√(2*π))⁻¹ * ((1/2:ℝ)^(-((n:ℝ)+1)/2) * Gamma (((n:ℝ)+1)/2)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := n) (b := 1/2)
    (by norm_num) (by linarith) (by norm_num)
  simp only [Real.rpow_natCast,Real.rpow_two] at h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • |x|^n =
      (√(2*π))⁻¹ * (|x|^n * exp (-(1/2)*|x|^2)) := by
    rw [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,mul_one,sub_zero,sq_abs,
      show -(1/2)*x^2 = -x^2/2 by ring]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_comp_abs (f := fun x => x^n * exp (-(1/2)*x^2)),h]
  ring

private lemma gaussian_step (n : ℕ) :
    (∫ x : ℝ, |x|^(n+2) ∂γ) = ((n:ℝ)+1) * ∫ x : ℝ, |x|^n ∂γ := by
  rw [gaussian_moment,gaussian_moment,Nat.cast_add,Nat.cast_ofNat,
    show -((n:ℝ)+2+1)/2 = -((n:ℝ)+1)/2 + (-1) by ring,
    show ((n:ℝ)+2+1)/2 = ((n:ℝ)+1)/2 + 1 by ring,
    rpow_add (by norm_num : (0:ℝ) < 1/2),rpow_neg_one,Gamma_add_one (by positivity)]
  ring

lemma gaussian_four_six :
    (∫ x : ℝ, |x|^4 ∂γ) = 3 ∧ (∫ x : ℝ, |x|^6 ∂γ) = 15 := by
  have h₂ := gaussian_step 0
  have h₄ := gaussian_step 2
  have h₆ := gaussian_step 4
  norm_num at h₂ h₄ h₆
  constructor <;> linarith only [h₂,h₄,h₆]

lemma gaussian_exp (a : ℝ) :
    (∫ x : ℝ, exp (-(a*x^2)/2) ∂γ) = 1/√(1+a) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • exp (-(a*x^2)/2) =
      (√(2*π))⁻¹ * exp (-((1+a)/2)*x^2) := by
    rw [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,mul_one,sub_zero,mul_assoc,← exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_gaussian,div_div_eq_mul_div,mul_comm π,
    sqrt_div (by positivity),← mul_div_assoc,inv_mul_cancel₀ (by positivity)]

private lemma gaussian_integrable (n : ℕ) (hn : n ≠ 0) :
    Integrable (fun x : ℝ => |x|^n) γ := by
  simpa only [id_eq,Real.norm_eq_abs] using
    (memLp_id_gaussianReal' (μ := 0) (v := 1) n (by simp)).integrable_norm_pow hn

private lemma scaled_bound (h : Centered ν U v) (hp : 0 < p) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (g : ℝ) :
    exp (-(τ*v*g^2)/2) - (8*p:ℝ)⁻¹*|g|^4 - (8*p:ℝ)⁻¹*|g|^6 ≤
      ((φ ν U (g*√(τ/p)))^p).re := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hτ₀ := hτ.1
  have hs := sq_sqrt (show 0 ≤ τ/p by positivity)
  refine le_trans ?_ (h.power p (g*√(τ/p)))
  rw [mul_pow,mul_pow,mul_pow,hs,show (√(τ/p))^4 = (τ/p)^2 by
        rw [show 4 = 2*2 by decide,pow_mul,hs],
    show (√(τ/p))^6 = (τ/p)^3 by rw [show 6 = 2*3 by decide,pow_mul,hs],
    (by decide : Even 4).pow_abs,(by decide : Even 6).pow_abs]
  apply sub_le_sub
  · apply sub_le_sub
    · apply le_of_eq
      congr 1
      field_simp
    · field_simp
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ hτ₀ hτ.2 (n := 2))
        (show 0 ≤ g^4 by positivity)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ hτ₀ hτ.2 (n := 3))
    (show 0 ≤ g^6 by positivity)]

/-- Gaussian averaging gives the two costs 3/(8p) and 15/(8p). -/
theorem gaussian_average (h : Centered ν U v) (hp : 0 < p) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hi : Integrable (fun g => ((φ ν U (g*√(τ/p)))^p).re) γ) :
    1/√(1+τ*v) - 2.25/p ≤ ∫ g, ((φ ν U (g*√(τ/p)))^p).re ∂γ := by
  have ha := mul_nonneg hτ.1 h.nonneg
  have he : Integrable (fun g : ℝ => exp (-(τ*v*g^2)/2)) γ := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs,Real.abs_exp,exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg ha (sq_nonneg g)))
      (by norm_num)
  have h₄ := (gaussian_integrable 4 (by decide)).const_mul (8*p:ℝ)⁻¹
  have h₆ := (gaussian_integrable 6 (by decide)).const_mul (8*p:ℝ)⁻¹
  refine le_trans ?_ (integral_mono ((he.sub h₄).sub h₆) hi (scaled_bound h hp hτ))
  have hsub := integral_sub (he.sub h₄) h₆
  simp only [Pi.sub_apply] at hsub ⊢
  rw [hsub,integral_sub he h₄,integral_const_mul,integral_const_mul,gaussian_exp,
    gaussian_four_six.1,gaussian_four_six.2]
  exact le_of_eq (by ring)

private lemma factor_phase (ν : Measure ℝ) [IsProbabilityMeasure ν] (U : ℝ → ℝ)
    (p : ℕ) (x : ℝ) :
    (∫ b, Complex.exp (↑(x * ∑ i, U (b i))*Complex.I)
        ∂Measure.pi (fun _ : Fin p => ν)) = (φ ν U x)^p := by
  have h := integral_fintype_prod_eq_pow (ι := Fin p) (μ := ν)
    (fun t => Complex.exp (↑(x*U t)*Complex.I))
  simp only [Fintype.card_fin] at h
  simp_rw [Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  exact h

private lemma gaussian_phase (t : ℝ) :
    (∫ g, Complex.exp (↑(g*t)*Complex.I) ∂γ) = ↑(exp (-t^2/2)) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) t
  rw [charFun_apply_real] at h
  simp only [Complex.ofReal_zero,mul_zero,NNReal.coe_one,Complex.ofReal_one,one_mul] at h
  simp_rw [mul_comm _ t,Complex.ofReal_mul]
  rw [h,Complex.ofReal_exp]
  push_cast
  ring_nf

/-- Fubini and independence convert the product tilt to a one-dimensional
Gaussian average. Both sides use probability measures. -/
theorem product_fourier (hU : Measurable U) (p : ℕ) (t : ℝ) :
    Integrable (fun g => ((φ ν U (g*t))^p).re) γ ∧
    (∫ b, exp (-((t * ∑ i, U (b i))^2)/2) ∂Measure.pi (fun _ : Fin p => ν)) =
      ∫ g, ((φ ν U (g*t))^p).re ∂γ := by
  let ρ := Measure.pi (fun _ : Fin p => ν)
  let S := fun b : Fin p → ℝ => ∑ i, U (b i)
  have hS : Measurable S := by unfold S; fun_prop
  let F := fun (g : ℝ) (b : Fin p → ℝ) => Complex.exp (↑(g*(t*S b))*Complex.I)
  have hi : Integrable (Function.uncurry F) ((γ).prod ρ) :=
    phase_integrable (f := fun z : ℝ × (Fin p → ℝ) => z.1*(t*S z.2)) (by fun_prop)
  have h₁ (g : ℝ) : (∫ b, F g b ∂ρ) = (φ ν U (g*t))^p := by
    simp only [F,← mul_assoc g t]
    exact factor_phase ν U p _
  have h₂ (b : Fin p → ℝ) : (∫ g, F g b ∂γ) = ↑(exp (-(t*S b)^2/2)) :=
    gaussian_phase _
  have hφ : Integrable (fun g => (φ ν U (g*t))^p) γ := by
    simp_rw [← h₁]
    exact hi.integral_prod_left
  refine ⟨hφ.re,?_⟩
  have hswap := integral_integral_swap hi
  simp_rw [h₁,h₂] at hswap
  rw [integral_complex_ofReal] at hswap
  have hre := integral_re hφ
  rw [hswap] at hre
  exact hre.symm

/-- Gaussian average with no separate Fourier integrability assumption. -/
theorem Centered.gaussian_bound (h : Centered ν U v) (hp : 0 < p) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    1/√(1+τ*v) - 2.25/p ≤ ∫ g, ((φ ν U (g*√(τ/p)))^p).re ∂γ :=
  gaussian_average h hp hτ (product_fourier (ν := ν) h.measurable p (√(τ/p))).1

/-- Equation (sig:norm): the lower bound for the normalizer of the
comparison product law, with h the empirical mean of X minus one. -/
theorem product_normalizer {X : ℝ → ℝ} (h : Centered ν (fun t => X t - 1) v)
    (hp : 0 < p) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    1/√(1+τ*v) - 2.25/p ≤
      ∫ b, exp (-((p:ℝ)*τ*((∑ i, X (b i))/p-1)^2)/2) ∂Measure.pi (fun _ : Fin p => ν) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  obtain ⟨hi,he⟩ := product_fourier (ν := ν) h.measurable p (√(τ/p))
  refine (gaussian_average h hp hτ hi).trans_eq (he.symm.trans ?_)
  apply integral_congr_ae
  filter_upwards with b
  rw [mul_pow,sq_sqrt (div_nonneg hτ.1 hp'.le),Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  congr 1
  field_simp

end SphericalCovering.SignedTiltNormalizer

namespace SphericalCovering.SignedProductMoments.Law
open MeasureTheory Real SignedTiltNormalizer
variable {p : ℕ} {K m : ℝ}

lemma centered_law (a : Law p K m) : Centered (law p K m) (U m) (S p K m-1) where
  measurable := by unfold U X; fun_prop
  int₁ := by simpa only [pow_one] using a.integrable (a.U_has 1)
  int₂ := a.integrable (a.U_has 2)
  int₃ := a.centered_abs_has
  mean := a.centered
  second := a.centered_second
  third := a.centered_abs
  le_one := by linarith only [a.S_bounds.2]

/-- The explicit normalizer bound for the regular-cone fixed-point law. -/
theorem normalizer_lower (a : Law p K m) :
    1/√(1+τ K m*(S p K m-1)) - 2.25/p ≤ SignedRegularCone.normalizer p K m := by
  have := a.probability
  have hp : 0 < p := by exact_mod_cast a.hp
  have hτ : τ K m ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨a.tau_pos.le,?_⟩
    rw [a.tau_eq]
    have hs : 0 < S p K m := a.M_pos 2
    exact div_le_one_of_le₀ (le_add_of_nonneg_right hs.le) (add_pos a.w_pos hs).le
  rw [SignedRegularCone.normalizer,a.product_eq]
  simp_rw [SignedRegularCone.tilt_eq a.toRange a.pos]
  exact product_normalizer (X := X m) a.centered_law hp hτ

end SphericalCovering.SignedProductMoments.Law
