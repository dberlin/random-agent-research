module

public import PromiseAnnulusPath
public import PromiseAnnulusTransfer
public import Mathlib.Algebra.Order.Round

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {G : ℕ}

def score (w : Fin G → ℕ) (t : Fin G → ℝ) := ∑ i, ((dyadic i:ℝ)/w i)*t i

def centre (w : Fin G → ℕ) (d : ℕ) (t : Fin G → ℝ) := round ((d:ℝ)/32*score w t)

def localError (G d : ℕ) (a : ℝ) := a+(d:ℝ)*G*((2:ℝ)^G*a)^3

lemma path_tangent (w : Fin G → ℕ) (wp : ∀ i, 1 ≤ w i) (d : ℕ) (t : Fin G → ℝ)
    (unit : ∀ i, |t i| ≤ 1) {a x : ℝ} (small : |x| ≤ a) :
    |(∑ i, path w d x i*t i) - (centre w d t:ℝ)*x| ≤ localError G d a := by
  have ha := (abs_nonneg _).trans small
  have each (i : Fin G) : |path w d x i*t i - d/32*((dyadic i:ℝ)/w i*t i)*x| ≤
      (d:ℝ)*((2:ℝ)^G*a)^3 := by
    have wi : (1:ℝ) ≤ w i := by exact_mod_cast wp i
    have cap : (d:ℝ)/(32*w i)*2 ≤ d := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left wi (Nat.cast_nonneg (α:=ℝ) d)]
    rw [path,show (d:ℝ)/(32*w i)*bump (dyadic i) x*t i - d/32*((dyadic i:ℝ)/w i*t i)*x =
        (d:ℝ)/(32*w i)*(bump (dyadic i) x-(dyadic i:ℝ)*x)*t i by ring,
      abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)/(32*w i))]
    apply (mul_le_of_le_one_right (by positivity) (unit i)).trans
    apply (mul_le_mul_of_nonneg_left (bump_error (v:=dyadic i) (by unfold dyadic; positivity) x)
      (by positivity : 0 ≤ (d:ℝ)/(32*w i))).trans
    rw [← mul_assoc]
    have vi : (dyadic i:ℝ) ≤ (2:ℝ)^G := by
      unfold dyadic
      push_cast
      exact pow_le_pow_right₀ (by norm_num) i.isLt.le
    gcongr
  apply (abs_sub_le _ ((d:ℝ)/32*score w t*x) _).trans
  unfold localError
  rw [add_comm a,mul_assoc (d:ℝ) (G:ℝ),mul_left_comm (d:ℝ) (G:ℝ)]
  apply add_le_add
  · rw [score,mul_sum,sum_mul,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum fun i _ => each i).trans
    simp
  rw [← sub_mul,abs_mul]
  have e := abs_sub_round ((d:ℝ)/32*score w t)
  unfold centre
  exact (mul_le_of_le_one_left (abs_nonneg _) (e.trans (by norm_num))).trans small

lemma phase_distance (x y : ℝ) : ‖unitPhase x - unitPhase y‖ ≤ |x-y| := by
  have e : unitPhase x - unitPhase y = (unitPhase (x-y)-1)*unitPhase y := by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel]
  rw [e,norm_mul,norm_phase,mul_one,chord]
  have h := Real.abs_sin_le_abs (x:=(x-y)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith only [h]

lemma centre_bound (w : Fin G → ℕ) (wp : ∀ i, 1 ≤ w i) (d : ℕ) (t : Fin G → ℝ)
    (unit : ∀ i, |t i| ≤ 1) : |centre w d t| ≤ ((d*G*2^G+1:ℕ):ℤ) := by
  have b : |score w t| ≤ (G:ℝ)*2^G := by
    unfold score
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b:=∑ _ : Fin G, (2:ℝ)^G) _ (by simp)
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (dyadic i:ℝ)/w i)]
    apply (mul_le_of_le_one_right (by positivity) (unit i)).trans
    apply (div_le_self (by positivity) (by exact_mod_cast wp i)).trans
    unfold dyadic
    push_cast
    exact pow_le_pow_right₀ (by norm_num) i.isLt.le
  have h : |(centre w d t:ℝ)| ≤ d*G*(2:ℝ)^G+1 := by
    have z := abs_sub_round ((d:ℝ)/32*score w t)
    have e := abs_sub_le (0:ℝ) ((d:ℝ)/32*score w t) (centre w d t:ℝ)
    rw [zero_sub,zero_sub,abs_neg,abs_neg,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ d/32)] at e
    unfold centre at e ⊢
    linarith only [z,e,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) d),
      show 0 ≤ (d:ℝ)*G*2^G by positivity]
  exact_mod_cast h

end PartialComposition.PromiseGuard.Annulus
