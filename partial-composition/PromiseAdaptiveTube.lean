module

public import PromiseAdaptiveIteration

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Polynomial

variable {u δ : ℝ} {s : Bool}

lemma near_u (h : Accurate s δ u) {t : ℂ} (ht : ‖t‖ ≤ 4) (n : ℕ) :
    ‖(partialValue u n).eval t - (u:ℂ)‖ ≤ 16*δ := by
  rw [partialValue,eval_mul,eval_C,eval_add,eval_one,mul_add,mul_one,add_sub_cancel_left,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.unit).trans (h.disk ht n)

lemma close_sign (h : Accurate s δ u) {t : ℂ} (ht : ‖t‖ ≤ 4) (n : ℕ) :
    ‖(sgn s:ℂ) - (partialValue u n).eval t‖ ≤ 18*δ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (u:ℂ) _).trans
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev (u:ℂ)]
  linarith only [h.close,near_u h ht n]

lemma residual_step (s : Bool) (u : ℝ) (n : ℕ) :
    (sgn s:ℂ) - (partialValue u (n+1)).eval 1 =
      ((sgn s:ℂ) - (partialValue u n).eval 1) *
      (1 - (u:ℂ) * ((sgn s:ℂ) + (partialValue u n).eval 1) / 2) := by
  simp only [partialValue,eval_mul,eval_add,eval_C,eval_one,step_eval]
  push_cast
  cases s <;> norm_num [sgn] <;> ring

lemma contraction (h : Accurate s δ u) (n : ℕ) :
    ‖1 - (u:ℂ)*((sgn s:ℂ)+(partialValue u n).eval 1)/2‖ ≤ 1/4 := by
  let y := (partialValue u n).eval 1
  have l : ‖(↑(1-sgn s*u:ℝ):ℂ)‖ ≤ 2*δ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    have top : sgn s*u ≤ 1 := (le_abs_self _).trans (by rw [abs_mul,abs_sgn,one_mul]; exact h.unit)
    rw [abs_of_nonneg (by linarith)]
    linarith only [h.margin]
  have e : 1 - (u:ℂ)*((sgn s:ℂ)+y)/2 = (↑(1-sgn s*u:ℝ):ℂ) + (u:ℂ)*((sgn s:ℂ)-y)/2 := by
    push_cast; ring
  change ‖1 - (u:ℂ)*((sgn s:ℂ)+y)/2‖ ≤ _
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real u,Real.norm_eq_abs]
  have t := mul_le_of_le_one_left (norm_nonneg ((sgn s:ℂ)-y)) h.unit
  have f : ‖(sgn s:ℂ)-y‖ ≤ 18*δ := close_sign h (by norm_num) _
  linarith only [h.small,t,f,l]

lemma residual (h : Accurate s δ u) (n : ℕ) :
    ‖(sgn s:ℂ) - (partialValue u n).eval 1‖ * 4^n ≤ 2*δ := by
  induction n with
  | zero =>
    simp only [partialValue,increment,eval_C,add_zero,mul_one,
      pow_zero,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h.close
  | succ n ih =>
    rw [residual_step,norm_mul,pow_succ]
    have e := mul_le_mul_of_nonneg_left (contraction h n)
      (mul_nonneg (norm_nonneg ((sgn s:ℂ) - (partialValue u n).eval 1)) (by positivity : (0:ℝ) ≤ 4^n))
    linarith only [ih,e]

lemma wire_bound (h : Accurate s δ u) {t : ℂ} (ht : ‖t‖ ≤ 4) (k : ℕ) :
    ‖(wire u s k).eval t - (sgn s:ℂ)‖ ≤ 20*δ := by
  rw [wire,eval_add,eval_mul,eval_C,eval_pow,eval_X,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow,norm_sub_rev ((partialValue u (k+1)).eval t)]
  have b := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht (k+1))
    (norm_nonneg _)).trans (residual h (k+1))
  linarith only [close_sign h ht (k+1),b]

lemma tube (h : Accurate s δ u) {t : ℂ} (ht : ‖t‖ ≤ 4) (k : ℕ) :
    ‖(wire u s k).eval t - (sgn s:ℂ)‖ ≤ ((1+10*√δ)-1)^2/(2*(1+10*√δ)) := by
  apply (wire_bound h ht k).trans
  rw [le_div_iff₀ (by positivity)]
  have a : √δ ≤ 1/8 := by nlinarith [Real.sq_sqrt h.nonneg,h.small]
  rw [add_sub_cancel_left,mul_pow,Real.sq_sqrt h.nonneg]
  nlinarith [mul_le_mul_of_nonneg_left a h.nonneg,h.nonneg]

end PartialComposition.Adaptive
