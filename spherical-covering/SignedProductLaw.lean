module

public import SignedProductMoments
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedProductMoments
open MeasureTheory ProbabilityTheory Set Real Filter Finset SignedRegularCone

/-! Realization of the comparison product as a probability product.
All integrals retain the original positive-axis truncation. -/

def density (p : ℕ) (K m x : ℝ) := bell p K m x / zeroMoment p K m
def law (p : ℕ) (K m : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (density p K m x)
def joint (p : ℕ) (K m : ℝ) : Measure (Fin p → ℝ) := Measure.pi fun _ => law p K m

def shift {p : ℕ} (m : ℝ) (b : Fin p → ℝ) := (∑ i, U m (b i))/p
def aveY {p : ℕ} (s m : ℝ) (b : Fin p → ℝ) := (∑ i, Y s m (b i))/p
def gap {p : ℕ} (s m : ℝ) (b : Fin p → ℝ) := aveY s m b - s*(shift m b)^2

def obs {p : ℕ} (s m : ℝ) (l : ℕ) (b : Fin p → ℝ) := (gap s m b)^l*(1-2*shift m b)^2

variable {p : ℕ} {K m : ℝ}
local notation "ρ" => density p K m
local notation "ν" => law p K m
local notation "π₀" => joint p K m
local notation "S₀" => S p K m
local notation "τ₀" => τ K m
local notation "λ₀" => (volume.restrict (Ioi (0:ℝ)))

namespace Law
variable (a : Law p K m)
include a

lemma pdf_pos (x : ℝ) : 0 < ρ x := div_pos (exp_pos _) a.mass

omit a in
lemma pdf_meas : Measurable (density p K m) := by unfold density bell; fun_prop

lemma integral (f : ℝ → ℝ) : (∫ x, f x ∂ν) = E p K m f := by
  rw [law,integral_withDensity_eq_integral_toReal_smul pdf_meas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (a.pdf_pos _).le,smul_eq_mul]
  unfold E density
  rw [← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

lemma probability : IsProbabilityMeasure ν := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa [integral_const] using (a.integral (fun _ => 1)).trans (a.E_const 1)

lemma integrable {f : ℝ → ℝ} (hf : Has p K m f) : Integrable f ν := by
  rw [law,integrable_withDensity_iff pdf_meas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (a.pdf_pos _).le]
  change Integrable (fun x => f x * ρ x) λ₀
  simpa only [density,← mul_div_assoc] using Integrable.div_const hf (zeroMoment p K m)

private lemma pdf_int : Integrable ρ λ₀ := by
  have hi : Integrable (bell p K m) λ₀ := by
    simpa only [Has,IntegrableOn,pow_zero,one_mul] using a.raw_has 0
  exact hi.div_const _

lemma joint_eq : π₀ = (volume.restrict (positiveCone p)).withDensity
    (fun b => ENNReal.ofReal (∏ i, ρ (b i))) := by
  have := a.probability
  have hs : positiveCone p = Set.univ.pi (fun _ : Fin p => Ioi (0:ℝ)) := by
    ext b; simp [positiveCone,Set.mem_pi]
  rw [hs,volume_pi,Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s h
  rw [withDensity_apply _ (MeasurableSet.univ_pi h),Measure.restrict_pi_pi]
  have hi (i : Fin p) : Integrable ρ (λ₀.restrict (s i)) := a.pdf_int.integrableOn
  have hall := Integrable.fintype_prod (μ := fun i => λ₀.restrict (s i)) (f := fun _ => ρ) hi
  rw [← ofReal_integral_eq_lintegral_ofReal hall (Eventually.of_forall fun b =>
    prod_nonneg fun i _ => (a.pdf_pos (b i)).le),integral_fintype_prod_eq_prod (fun _ => ρ),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => (a.pdf_pos x).le))]
  exact prod_congr rfl fun i _ => by
    rw [law,withDensity_apply _ (h i),← ofReal_integral_eq_lintegral_ofReal (hi i)
      (Eventually.of_forall fun x => (a.pdf_pos x).le)]

lemma product_eq (F : (Fin p → ℝ) → ℝ) : product p K m F = ∫ b, F b ∂π₀ := by
  have hm : Measurable (fun b : Fin p → ℝ => ∏ i, ρ (b i)) := by
    exact Finset.measurable_fun_prod _ fun i _ => pdf_meas.comp (measurable_pi_apply i)
  have hp (b : Fin p → ℝ) : 0 ≤ ∏ i, ρ (b i) := prod_nonneg fun i _ => (a.pdf_pos _).le
  rw [a.joint_eq,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),product,← integral_div]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]
  simp only [density,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,zeroMoment]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

lemma normalizer_eq : normalizer p K m = ∫ b, exp (-((p:ℝ)*τ₀*(shift m b)^2)/2) ∂π₀ := by
  rw [normalizer,a.product_eq]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  have hp := a.hp
  dsimp only
  rw [tilt_eq a.toRange a.pos,shift,τ]
  simp only [U,X,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    sub_div,div_self hp.ne']

lemma joint_probability : IsProbabilityMeasure π₀ := by
  have := a.probability
  unfold joint
  infer_instance

lemma centered : (∫ x, U m x ∂ν) = 0 := by
  rw [a.integral]
  simpa only [field,pow_zero,one_mul,pow_one] using a.field_one

lemma centered_second : (∫ x, U m x^2 ∂ν) = S₀-1 := by
  rw [a.integral]
  simpa only [field,pow_zero,one_mul] using a.field_two

lemma centered_fourth : (∫ x, U m x^4 ∂ν) ≤ 9 := by
  rw [a.integral,show E p K m (fun x => U m x^4) = field p K m 0 4 by simp [field],a.U_eq]
  have he := a.M_ratio_le 3
  have hs := a.S_bounds.2
  unfold S at hs
  norm_num [sum_range_succ,a.M_one,a.M_zero,show Nat.choose 4 2 = 6 by decide] at he ⊢
  linarith only [he,hs]

lemma centered_abs_has : Integrable (fun x => |U m x|^3) ν := by
  simpa only [← abs_pow] using (a.integrable (a.U_has 3)).abs

lemma centered_abs : (∫ x, |U m x|^3 ∂ν) ≤ 3 := by
  have h₂ := a.integrable (a.U_has 2)
  have h₄ := a.integrable (a.U_has 4)
  have he : (∫ x, |U m x|^3 ∂ν) ≤ ∫ x, 1.5*U m x^2+U m x^4/6 ∂ν := by
    refine integral_mono a.centered_abs_has ((h₂.const_mul _).fun_add (h₄.div_const _)) ?_
    intro x
    dsimp only
    have hh := sq_nonneg (|U m x|^2-3*|U m x|)
    rw [← sq_abs (U m x),← show |U m x|^4 = U m x^4 by rw [show 4=2*2 from rfl,pow_mul,sq_abs,pow_mul]]
    linarith only [hh]
  rw [integral_add (h₂.const_mul _) (h₄.div_const _),integral_const_mul,integral_div,
    a.centered_second] at he
  linarith only [he,a.centered_fourth,a.S_bounds.2]

lemma gap_eq (b : Fin p → ℝ) (hb : b ∈ positiveCone p) :
    gap S₀ m b = (V b-S₀)*((∑ i, X m (b i))/p)^2 := by
  have hp := a.hp
  have hm := a.pos
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (by exact_mod_cast hp)
  have ht : 0 < ∑ i, b i := sum_pos (fun i _ => hb i) univ_nonempty
  have hh (x : ℝ) : Y S₀ m x = x^2/m^2-2*S₀*(x/m)+S₀ := by
    unfold Y U X
    ring
  simp only [gap,aveY,shift,hh,U,X,sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,V]
  field_simp
  ring

end Law
end SphericalCovering.SignedProductMoments
