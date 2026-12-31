module

public import UpperComposition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
import all FilterLower

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Interpolate Finset Real
open scoped Classical
variable {m k : ℕ}

/-- One column in the designated basis. A negative sign denotes a one. -/
abbrev Col (m : ℕ) := Cube (Fin m)
abbrev Table (m k : ℕ) := Fin k → Col m

def bias : ℝ := 11/50

def law (x : Col m) := prob (fun _ => bias) x

def density (X : Table m k) := ∏ j, law (X j)

theorem law_pos (x : Col m) : 0 ≤ law x := Interpolate.nonneg (fun _ => by norm_num [bias]) x

theorem density_pos (X : Table m k) : 0 ≤ density X := prod_nonneg fun _ _ => law_pos _

private lemma same_univ {K : Type} {a b : Fintype K} :
    @Finset.univ K a = @Finset.univ K b := by rw [Subsingleton.elim a b]

private lemma law_total (m : ℕ) : ∑ x : Col m, law x = 1 := by
  refine Eq.trans ?_ (Interpolate.total (fun _ : Fin m => bias))
  exact sum_congr same_univ (fun _ _ => rfl)

private lemma law_character (S : Finset (Fin m)) :
    ∑ x : Col m, law x * χ S x = bias ^ S.card := by
  have h := char_value S (fun _ => bias)
  rw [value,prod_const] at h
  refine Eq.trans ?_ h
  exact sum_congr same_univ (fun _ _ => rfl)

theorem density_total (m k : ℕ) : ∑ X : Table m k, density X = 1 := by
  unfold density
  rw [← Fintype.prod_sum (κ:=fun _ => Col m) (fun _ : Fin k => law)]
  simp only [law_total,prod_const_one]

lemma char_sign (S : Finset (Fin m)) (x : Col m) : χ S x = 1 ∨ χ S x = -1 := by
  apply sq_eq_one_iff.mp
  rw [χ,← prod_pow]
  exact prod_eq_one fun _ _ => sgn_sq _

private lemma scalar_exp (n : ℕ) (t : ℝ) :
    cosh t + bias^n * sinh t ≤ exp (t*bias^n + t^2/2) := by
  have hb : |-(bias^n)| ≤ 1 := by
    rw [abs_neg,abs_of_nonneg (pow_nonneg (by norm_num [bias] : 0 ≤ bias) _)]
    exact pow_le_one₀ (by norm_num [bias]) (by norm_num [bias])
  have h := hoeffding_mgf hb t
  rw [neg_mul_neg,neg_mul,sub_neg_eq_add] at h
  exact h

lemma weighted_exp (S : Finset (Fin m)) (t : ℝ) :
    ∑ x : Col m, law x * exp (t*χ S x) ≤ exp (t*bias^S.card + t^2/2) := by
  have e (x : Col m) : law x * exp (t*χ S x) =
      law x * cosh t + law x * χ S x * sinh t := by
    rcases char_sign S x with h|h
    · rw [h,mul_one,cosh_eq,sinh_eq]; ring
    rw [h,mul_neg_one,cosh_eq,sinh_eq]; ring
  simp only [e,sum_add_distrib,← sum_mul,law_character,law_total,one_mul]
  exact scalar_exp _ _

def tilt (X : Table m k) (S : Finset (Fin m)) (t : ℝ) :=
  exp (t*((∑ j, χ S (X j)) - k*(bias^S.card + t)))

theorem mean_tilt (k : ℕ) (S : Finset (Fin m)) (t : ℝ) :
    ∑ X : Table m k, density X * tilt X S t ≤ exp (-(k:ℝ)*t^2/2) := by
  let f := fun x : Col m => law x * exp (t*χ S x)
  let a := exp (-(t*(k*(bias^S.card + t))))
  have e (X : Table m k) : density X * tilt X S t = (∏ j, f (X j)) * a := by
    unfold density tilt f a
    rw [prod_mul_distrib,← Real.exp_sum,← mul_sum,mul_sub,sub_eq_add_neg,Real.exp_add,mul_assoc]
  simp only [e,← sum_mul]
  rw [← Fintype.prod_sum (κ:=fun _ => Col m) (fun _ : Fin k => f),prod_const,card_univ,Fintype.card_fin]
  have nn : 0 ≤ ∑ x, f x := sum_nonneg fun x _ => mul_nonneg (law_pos x) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn (weighted_exp S t) k) (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1; ring

end PartialComposition.Secret.Linear.Worst
