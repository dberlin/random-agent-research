module

public import GaussianWeights
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace ThresholdCounting.Normal
noncomputable section
open MeasureTheory ProbabilityTheory Finset

abbrev standard := gaussianReal 0 1

def factor : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

def shape (x : ℝ) := Real.exp (-x^2/2)

lemma factor_pos : 0 < factor := by unfold factor; positivity

lemma factor_le : factor ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])

lemma pdf (x : ℝ) : gaussianPDFReal 0 1 x = factor * shape x := by
  simp [gaussianPDFReal,factor,shape]

lemma density_integral (s : Set ℝ) : standard.real s = ∫ x in s, gaussianPDFReal 0 1 x := by
  rw [measureReal_def,standard,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

lemma shape_lipschitz (x y : ℝ) : |shape x - shape y| ≤ |x-y| := by
  have deriv_shape (t : ℝ) : HasDerivAt shape (shape t * (-t)) t := by
    have e := (((hasDerivAt_id' t).pow 2).neg.div_const (2 : ℝ)).exp
    convert e using 1
    · funext z; simp [shape]
    · simp [shape]; ring
  have bd (t : ℝ) (_ : t ∈ Set.univ) : ‖deriv shape t‖ ≤ 1 := by
    rw [(deriv_shape t).deriv,norm_mul,norm_neg,Real.norm_eq_abs,Real.norm_eq_abs,
      shape,abs_of_pos (Real.exp_pos _),neg_div,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (t^2/2),sq_nonneg (|t|-1),sq_abs t]
  simpa only [Real.norm_eq_abs,one_mul] using (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (deriv_shape t).differentiableAt) bd (Set.mem_univ y) (Set.mem_univ x)

lemma interval (u v : ℝ) (hu : u ≤ v) : standard.real (Set.Icc u v) ≤ v-u := by
  rw [density_integral]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have e (x : ℝ) (_ : x ∈ Set.Icc u v) : ‖gaussianPDFReal 0 1 x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg ..),pdf]
    exact (mul_le_of_le_one_right factor_pos.le (Real.exp_le_one_iff.mpr (by nlinarith))).trans factor_le
  simpa [Real.volume_real_Icc_of_le hu] using norm_setIntegral_le_of_norm_le_const
    (μ := MeasureTheory.volume) (by simp [Real.volume_Icc]) e

lemma outside {a : ℝ} (ha : 0 < a) : standard.real {x | a ≤ |x|} ≤ 1/a^2 := by
  have h : MemLp (fun x : ℝ => x) 2 standard := memLp_id_gaussianReal' 2 (by simp)
  have e := meas_ge_le_variance_div_sq h ha
  simp only [standard,integral_id_gaussianReal,sub_zero,variance_fun_id_gaussianReal,
    NNReal.coe_one] at e
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top e).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

variable {A : ℕ}

def stepSize (A : ℕ) : ℝ := 1 / (8*(A : ℝ)^2)

def left (A : ℕ) (j : ℕ) : ℝ := -(A : ℝ) + j * stepSize A

def cell (A : ℕ) (j : Fin (cells A)) := Set.Ico (left A j) (left A j + stepSize A)

lemma span (hA : 0 < A) : (cells A : ℝ) * stepSize A = 2*A := by
  unfold cells stepSize; push_cast; field_simp; ring

lemma stepSize_pos (hA : 0 < A) : 0 < stepSize A := by unfold stepSize; positivity

lemma midpoint_eq (hA : 0 < A) (j : Fin (cells A)) :
    (midpoint A j : ℝ) = left A j + stepSize A / 2 := by
  unfold midpoint left stepSize cells; push_cast; field_simp; ring

lemma near (hA : 0 < A) (j : Fin (cells A)) {x : ℝ} (hx : x ∈ cell A j) :
    |x-(midpoint A j : ℝ)| ≤ stepSize A := by
  rw [midpoint_eq hA]; exact abs_le.mpr ⟨by linarith [hx.1,hx.2],by linarith [hx.1,hx.2]⟩

def proxy (A : ℕ) (j : Fin (cells A)) := stepSize A * (factor * (rawWeight A j : ℝ))

lemma quadrature (hA : 0 < A) (j : Fin (cells A)) :
    |standard.real (cell A j) - proxy A j| ≤ 2 * stepSize A * stepSize A := by
  let c := factor * (rawWeight A j : ℝ)
  have h (x) (hx : x ∈ cell A j) : ‖gaussianPDFReal 0 1 x - c‖ ≤ 2 * stepSize A := by
    unfold c
    rw [pdf,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos factor_pos]
    refine (mul_le_of_le_one_left (abs_nonneg _) factor_le).trans ?_
    refine (abs_sub_le _ (shape (midpoint A j)) _).trans ?_
    have e : |(rawWeight A j : ℝ) - shape (midpoint A j)| ≤ stepSize A := rawWeight_error hA j
    rw [abs_sub_comm (shape (midpoint A j))]
    rw [two_mul]
    exact add_le_add ((shape_lipschitz ..).trans (near hA j hx)) e
  have hf : MeasureTheory.volume (cell A j) < ⊤ := by simp [cell,Real.volume_Ico]
  have len : MeasureTheory.volume.real (cell A j) = stepSize A := by
    rw [cell,Real.volume_real_Ico_of_le (by linarith [stepSize_pos hA])]; ring
  have q := norm_setIntegral_le_of_norm_le_const hf h
  rw [integral_sub (integrable_gaussianPDFReal _ _).restrict (integrableOn_const hf.ne),
    Real.norm_eq_abs,← density_integral,setIntegral_const,smul_eq_mul,len] at q
  exact q

end
end ThresholdCounting.Normal
