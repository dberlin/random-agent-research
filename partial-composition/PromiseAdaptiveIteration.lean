module

public import WeightedRounding
public import EllipseGrowth

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Polynomial

variable {u δ : ℝ} {s : Bool}

/-- One physical sign and its requested precision. Both the signed margin
and the absolute bound are needed for the complex disk estimate. -/
structure Accurate (s : Bool) (δ u : ℝ) : Prop where
  nonneg : 0 ≤ δ
  small : δ ≤ 1/64
  unit : |u| ≤ 1
  margin : 1-2*δ ≤ sgn s*u

lemma Accurate.close (h : Accurate s δ u) : |sgn s-u| ≤ 2*δ := by
  have a := abs_le.mp h.unit
  have b := h.margin
  cases s <;> norm_num [sgn,abs_le] at b ⊢ <;> constructor <;> linarith [h.nonneg]

lemma Accurate.square (h : Accurate s δ u) : |1-u^2| ≤ 4*δ := by
  have cap := abs_le.mp h.unit
  have q : (sgn s*u)^2 = u^2 := by rw [mul_pow,sgn_sq,one_mul]
  have pos : 0 ≤ 1-2*δ := by linarith [h.small]
  have a := pow_le_pow_left₀ pos h.margin 2
  rw [q] at a
  rw [abs_le]
  constructor <;> nlinarith [cap.1,cap.2,h.nonneg]

/-- Picard iteration for q=(1-(1-u²)t)^(-1/2)-1. We never take a
limit: the last error is inserted at an order beyond the retained part. -/
def increment (u : ℝ) : ℕ → ℂ[X]
  | 0 => 0
  | n+1 => C (1/2) * (C (↑(1-u^2:ℝ)) * X * ((1 + increment u n)*(1 + increment u n)) -
      increment u n * increment u n)

def partialValue (u : ℝ) (n : ℕ) := C (u:ℂ) * (1+increment u n)

def wire (u : ℝ) (s : Bool) (k : ℕ) : ℂ[X] :=
  partialValue u (k+1) + C ((sgn s:ℂ)-(partialValue u (k+1)).eval 1)*X^(k+1)

lemma endpoint (u : ℝ) (s : Bool) (k : ℕ) : (wire u s k).eval 1 = (sgn s:ℂ) := by
  simp [wire]

lemma step_eval (u : ℝ) (n : ℕ) (t : ℂ) :
    (increment u (n+1)).eval t = (1/2:ℂ) *
      ((↑(1-u^2:ℝ)) * t * (1+(increment u n).eval t)^2 - ((increment u n).eval t)^2) := by
  simp only [increment,eval_mul,eval_C,eval_sub,eval_add,eval_one,eval_X,sq]

lemma Accurate.disk (h : Accurate s δ u) {t : ℂ} (ht : ‖t‖ ≤ 4) (n : ℕ) :
    ‖(increment u n).eval t‖ ≤ 16*δ := by
  have p := h.nonneg
  induction n with
  | zero => simp only [increment,eval_zero,norm_zero]; positivity
  | succ n ih =>
    let x := (increment u n).eval t
    have a : ‖x‖ ≤ 1/4 := by unfold x; linarith only [ih,h.small]
    have b : ‖1+x‖ ≤ 5/4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    rw [step_eval,norm_mul,norm_div,norm_one,Complex.norm_ofNat]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by norm_num : (0:ℝ) ≤ 1/2))
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have e := mul_le_mul ih a (norm_nonneg _) (by positivity : 0 ≤ 16*δ)
    change 1/2 * (|1-u^2| * ‖t‖ * ‖1+x‖^2 + ‖x‖^2) ≤ _
    calc
      _ ≤ 1/2 * (4*δ * 4 * (5/4)^2 + 16*δ*(1/4)) := by
        rw [sq ‖x‖]
        have := h.square
        change ‖x‖*‖x‖ ≤ 16*δ*(1/4) at e
        gcongr
      _ ≤ _ := by linarith

end PartialComposition.Adaptive
