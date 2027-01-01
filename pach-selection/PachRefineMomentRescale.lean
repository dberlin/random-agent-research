module

public import PachRefineMomentDebit

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real

lemma normalize_fibers {D q p j F J u cost pay : ℝ} (dp : 0 < D) (qn : 0 ≤ q)
    (small : 2*q ≤ D) (pn : 0 ≤ p) (jn : 0 ≤ j) (un : 0 ≤ u)
    (low : -17*D ≤ F) (metric : D*(-3*p)+j*(2*D*u-D)-q*(344*D) ≤ J)
    (raw : D*F+J/2-(D-q)*cost ≤ (D-q)*pay) : F+j*u-3*p-j-378*q-cost ≤ pay := by
  have np : 0 < D-q := by linarith only [dp,small]
  apply le_of_mul_le_mul_left _ np
  linarith only [raw,metric,mul_le_mul_of_nonneg_left low qn,
    mul_le_mul_of_nonneg_left small qn,mul_le_mul_of_nonneg_left small pn,
    mul_le_mul_of_nonneg_left small jn,mul_nonneg qn (mul_nonneg jn un)]

lemma entropy_bound {q d : ℕ} (hd : 0 < d) (s x : ℝ) :
    (q:ℝ)*log 3+q/2*(1+log ((d:ℝ)/q)) ≤ 3*q+s*x*q/2+d*exp (-s*x) := by
  rcases Nat.eq_zero_or_pos q with rfl|hp
  · simp only [Nat.cast_zero,zero_mul,zero_div,mul_zero,add_zero,zero_add]
    positivity
  have k := log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
  have qp : (0:ℝ) < q := by positivity
  linarith only [entropy_cost hp hd s x,mul_le_mul_of_nonneg_left k qp.le,qp,
    (show 0 ≤ (d:ℝ)*exp (-s*x) by positivity)]

lemma price_fibers {d q : ℕ} {p j x s a b F G J pay base : ℝ}
    (hd : 0 < d) (small : 2*q ≤ d) (subset : (q:ℝ) ≤ p+j)
    (pn : 0 ≤ p) (jn : 0 ≤ j) (xn : 0 ≤ x) (sn : 0 ≤ s) (gap : s/2 ≤ b)
    (low : -17*d ≤ F) (price : base+a*x*p-(p+j)-3*p ≤ F)
    (credit : (d:ℝ)*(-3*p)+j*(d*log (exp (-s*x)/2)-(-2*d*b*x)) ≤ G)
    (debit : G-q*(344*d) ≤ J)
    (raw : (d:ℝ)*F+J/2-((d:ℝ)-q)*(q*log 3+q/2*(1+log ((d:ℝ)/q))) ≤ ((d:ℝ)-q)*pay) :
    base+((a-s/2)*p+(b-s)*j)*x-400*(p+j)-d*exp (-s*x) ≤ pay := by
  have dp : (0:ℝ) < d := by positivity
  have sm : 2*(q:ℝ) ≤ d := by exact_mod_cast small
  have un := mul_nonneg (sub_nonneg.mpr gap) xn
  rw [log_div (exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),log_exp] at credit
  have metric : (d:ℝ)*(-3*p)+j*(2*d*((b-s/2)*x)-d)-q*(344*d) ≤ J := by
    have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [credit,debit,mul_le_mul_of_nonneg_left z (mul_nonneg dp.le jn)]
  have norm := normalize_fibers dp (Nat.cast_nonneg _) sm pn jn un low metric raw
  linarith only [norm,price,entropy_bound (q := q) hd s x,subset,pn,jn,
    mul_le_mul_of_nonneg_left subset (mul_nonneg sn xn)]

end PachSelection.Refine
