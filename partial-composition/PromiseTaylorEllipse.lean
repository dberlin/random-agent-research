module

public import EllipseGrowth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseTaylor
open Finset Real
open scoped Classical

variable {h : ℝ} {L : ℕ}

lemma room (hp : 0 < h) :
    132*h ≤ (exp (20*√h) - 1)^2 / (2*exp (20*√h)) := by
  let u := 10*√h
  have a : u ≤ sinh u := self_le_sinh_iff.mpr (by unfold u; positivity)
  have q := pow_le_pow_left₀ (by unfold u; positivity : 0 ≤ u) a 2
  have s : u^2 = 100*h := by unfold u; rw [mul_pow,sq_sqrt hp.le]; ring
  have c : 1+132*h ≤ cosh (20*√h) := by
    rw [show 20*√h = 2*u by unfold u; ring,cosh_two_mul,cosh_sq]
    linarith
  rw [cosh_eq,exp_neg] at c
  have p := exp_pos (20*√h)
  field_simp at c ⊢
  linarith

def shift (h : ℝ) (y : ℂ) := 1 + (y+1)/(4*h)

def pull (h : ℝ) (w : ℂ) := 4*h*(w-1)-1

lemma cancel (hp : 0 < h) (w : ℂ) : shift h (pull h w) = w := by
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  unfold shift pull
  rw [sub_add_cancel,mul_div_cancel_left₀ _ (by simp [hn]),add_comm,sub_add_cancel]

lemma within (hp : 0 < h) {w : ℂ} (hw : ‖w‖ ≤ 32) :
    ‖pull h w - ((-1:ℝ):ℂ)‖ ≤ (exp (20*√h) - 1)^2 / (2*exp (20*√h)) := by
  unfold pull
  rw [Complex.ofReal_neg,Complex.ofReal_one,sub_neg_eq_add,sub_add_cancel,norm_mul,
    norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have a : ‖w-1‖ ≤ 33 := by
    apply (norm_sub_le w 1).trans
    rw [norm_one]
    linarith
  exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 4*h)).trans
    (by linarith only [room hp])

/-- The exponent in the ellipse estimate can be spent one Taylor order at a
time; in particular the truncation may be a constant (j=0). -/
lemma spending (h : ℝ) (L j : ℕ) (pay : 20*L*√h < (j:ℝ)+1) :
    ((10:ℝ)/9 * exp (20*√h)^L) * (2/32)^(j+1) ≤ 2/9 := by
  have buy : exp (20*√h)^L ≤ 3^(j+1) := by
    rw [← exp_nat_mul]
    apply le_trans (b:=exp (↑(j+1 : ℕ) * 1))
    · apply exp_le_exp.mpr; push_cast; linarith
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
  calc
    _ ≤ (10:ℝ)/9 * 3^(j+1) * (2/32)^(j+1) := by gcongr
    _ = (10:ℝ)/9 * (3*(2/32))^(j+1) := by rw [mul_pow,mul_assoc]
    _ ≤ (10:ℝ)/9 * (3*(2/32))^1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos _)
    _ ≤ _ := by norm_num

end PartialComposition.Unbounded.PromiseTaylor
