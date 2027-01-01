module

public import PromiseMajorityCharacters
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open ProductLaw Unbounded.PromiseCode
variable {I : Type} {m : ℕ}

open Real

def interaction (x y : Message m) (a : Column m) := walsh a x * walsh a y

lemma sign_cancel {x y : Message m} (ne : x ≠ y) : ∑ a, interaction x y a = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have sign : bit i x * bit i y = -1 := by
    unfold bit
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy,sgn] at hi ⊢
  let shift (a : Column m) := symmDiff a {i}
  have inv : Function.Involutive shift := by
    intro a
    unfold shift
    rw [symmDiff_assoc,symmDiff_self]
    simp
  have e (a : Column m) : interaction x y (shift a) = -interaction x y a := by
    unfold interaction shift
    rw [← walsh_product,← walsh_product,show walsh {i} x = bit i x by simp [walsh],
      show walsh {i} y = bit i y by simp [walsh]]
    linear_combination walsh a x * walsh a y * sign
  have h := Equiv.sum_comp (inv.toPerm) (interaction x y)
  change ∑ a, interaction x y (shift a) = ∑ a, interaction x y a at h
  simp_rw [e] at h
  rw [sum_neg_distrib] at h
  linarith only [h]

lemma interaction_mgf {x y : Message m} (ne : x ≠ y) (t : ℝ) :
    ∑ a, Real.exp (t * interaction x y a) ≤ Fintype.card (Column m)*Real.exp (t^2/2) := by
  have e (a : Column m) : Real.exp (t*interaction x y a) =
      Real.cosh t + Real.sinh t * interaction x y a := by
    have one : |interaction x y a| = 1 := by simp [interaction,abs_mul,abs_walsh]
    rcases eq_or_eq_neg_of_abs_eq one with h|h
    · rw [h,mul_one,mul_one,Real.cosh_eq,Real.sinh_eq]
      ring
    rw [h,mul_neg_one,mul_neg_one,Real.cosh_eq,Real.sinh_eq]
    ring
  simp_rw [e]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sign_cancel ne,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq t) (Nat.cast_nonneg _)

variable [Fintype I]

def score (x y : Message m) (A : I → Column m) := ∑ i, interaction x y (A i)

lemma score_corr (x y : Message m) (A : I → Column m) :
    corr (word (encode A) x) (word (encode A) y) = score x y A / Fintype.card I := by
  simp only [corr,word,encode,read_value,score,interaction]

lemma family_mgf {x y : Message m} (ne : x ≠ y) (t : ℝ) :
    ∑ A : I → Column m, Real.exp (t * score x y A) ≤
      Fintype.card (I → Column m)*Real.exp (Fintype.card I*(t^2/2)) := by
  simp only [score,mul_sum,Real.exp_sum]
  rw [← Fintype.prod_sum (fun _ : I => fun a => Real.exp (t*interaction x y a)),
    prod_const,card_univ,Fintype.card_fun,Nat.cast_pow,Real.exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) (interaction_mgf ne t) _

end PartialComposition.MajoritySeed
