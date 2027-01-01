module

public import PromiseSuffixDyadic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset Real
open scoped Classical
variable {ι α : Type} [Fintype ι]

/-- A finite sum of monomials, with repeated occurrences of each variable
counted in the exponent rather than replaced by a multilinear character. -/
def evaluate (S : Finset α) (c : α → ℝ) (n : α → ι → ℕ) (x : ι → ℝ) :=
  ∑ j ∈ S, c j * ∏ i, x i ^ n j i

def monomialRule (S : Finset α) (n : α → ι → ℕ) (A : Finset ι) (k : ℕ) :=
  ∀ j ∈ S, k ≤ ∑ i ∈ A, n j i

def rate (v : ℝ) := v * arcsin v⁻¹

lemma rate_bound {v : ℝ} (large : 1 ≤ v) : 0 ≤ rate v ∧ rate v ≤ π/2 := by
  have vp : 0 < v := by linarith
  have pos : 0 ≤ arcsin v⁻¹ := arcsin_nonneg.mpr (by positivity)
  have base := mul_le_sin pos (arcsin_le_pi_div_two _)
  rw [sin_arcsin (by linarith [inv_pos.mpr vp]) (inv_le_one_of_one_le₀ large)] at base
  unfold rate
  refine ⟨mul_nonneg vp.le pos,?_⟩
  have h := mul_le_mul_of_nonneg_left base vp.le
  rw [mul_inv_cancel₀ vp.ne',div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ pi_pos] at h
  linarith

lemma rate_endpoint {v : ℝ} (large : 1 ≤ v) : sin (rate v*v⁻¹) = v⁻¹ := by
  have vp : 0 < v := by linarith
  rw [rate,mul_right_comm,mul_inv_cancel₀ vp.ne',one_mul]
  exact sin_arcsin (by linarith [inv_pos.mpr vp]) (inv_le_one_of_one_le₀ large)

omit [Fintype ι] in
lemma powers_order (S A : Finset ι) (n : ι → ℕ) {a : ℂ} (f : ι → ℂ → ℂ)
    (an : ∀ i, AnalyticAt ℂ (f i) a) (zero : ∀ i ∈ A, f i a = 0) :
    ((∑ i ∈ S ∩ A, n i : ℕ):ℕ∞) ≤ analyticOrderAt (fun w => ∏ i ∈ S, (f i w)^n i) a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have tail : AnalyticAt ℂ (fun w => ∏ i ∈ S, (f i w)^n i) a := by fun_prop
    simp only [prod_insert hj]
    have head : AnalyticAt ℂ (fun w => (f j w)^n j) a := (an j).pow (n j)
    rw [analyticOrderAt_fun_mul head tail]
    by_cases hit : j ∈ A
    · rw [insert_inter_of_mem hit,sum_insert (by simp [hj]),Nat.cast_add]
      apply add_le_add _ ih
      change (n j:ℕ∞) ≤ analyticOrderAt ((f j)^n j) a
      rw [analyticOrderAt_pow (an j),nsmul_eq_mul]
      exact le_mul_of_one_le_right zero_le (Order.one_le_iff_pos.mpr
        (pos_iff_ne_zero.mpr ((an j).analyticOrderAt_ne_zero.mpr (zero j hit))))
    rw [insert_inter_of_notMem hit]
    exact ih.trans le_add_self

lemma sin_bound {M : ℝ} {v : ℝ} (large : 1 ≤ v) (z : ℂ) (hz : |z.im| ≤ M) :
    ‖Complex.sin (rate v * z)‖ ≤ exp (π/2*M) := by
  apply (circle_pair _).2.trans
  rw [Real.exp_le_exp,Complex.im_ofReal_mul,abs_mul,abs_of_nonneg (rate_bound large).1]
  exact mul_le_mul (rate_bound large).2 hz (abs_nonneg _) (by positivity)

lemma monomial_bound {M : ℝ} (hm : 0 ≤ M) {v : ι → ℝ} (large : ∀ i, 1 ≤ v i)
    (z : ι → ℂ) (hz : ∀ i, |(z i).im| ≤ M) {n : ι → ℕ} {d : ℕ} (cost : ∑ i, n i ≤ d) :
    ‖∏ i, Complex.sin (rate (v i)*z i)^n i‖ ≤ exp ((d:ℝ)*(π/2)*M) := by
  rw [norm_prod]
  apply le_trans (b:=∏ i, exp ((n i:ℝ)*(π/2*M)))
  · apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    rw [norm_pow,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (sin_bound (large i) (z i) (hz i)) _
  rw [← Real.exp_sum,Real.exp_le_exp,← sum_mul,← Nat.cast_sum,mul_assoc (d:ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cost) (by positivity)

end PartialComposition.Suffix
