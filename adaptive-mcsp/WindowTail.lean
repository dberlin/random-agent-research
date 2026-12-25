module

public import SpliceModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
namespace AdaptiveMCSP
open Finset Real

private theorem window_mgf (X : ℕ) (t : ℝ) :
    (∑ y : Fin X → Bool, exp (t * ↑(∑ x, sign (y x)))) ≤
      2 ^ X * exp (X * (t ^ 2 / 2)) := by
  have h := Fintype.prod_sum (fun (_ : Fin X) (b : Bool) => exp (t * ↑(sign b)))
  simp only [Fintype.sum_bool, sign, Bool.false_eq_true, ↓reduceIte, Int.cast_neg,
    Int.cast_one, mul_neg, mul_one, prod_const, card_univ, Fintype.card_fin] at h
  simp only [Int.cast_sum, mul_sum, exp_sum]
  unfold sign
  rw [← h, exp_nat_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hc := cosh_le_exp_half_sq t
  rw [cosh_eq] at hc
  linarith

/-- Two-sided sign tail, counted over all Boolean strings. -/
theorem window_tail {X R q : ℕ} (hq : 1 ≤ q) (hX : 2 * q ^ 2 * (R + 1) ≤ X) :
    #{y : Fin X → Bool | (X : ℤ) < q * |∑ x, sign (y x)|} * 2 ^ R < 2 ^ X := by
  let B : Finset (Fin X → Bool) := {y | (X : ℤ) < q * |∑ x, sign (y x)|}
  let S (y : Fin X → Bool) : ℝ := ↑(∑ x, sign (y x))
  let t : ℝ := (q : ℝ)⁻¹
  let a := (X : ℝ) * (t ^ 2 / 2)
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have ha : (R : ℝ) + 1 ≤ a := by
    have h : 2 * (q : ℝ) ^ 2 * (R + 1) ≤ X := by exact_mod_cast hX
    dsimp [a, t]
    field_simp
    linarith
  have hsum : (B.card : ℝ) * exp (a + a) ≤ 2 * (2 ^ X * exp a) := by
    calc
      _ = ∑ _y ∈ B, exp (a + a) := by simp
      _ ≤ ∑ y ∈ B, (exp (t * S y) + exp (-t * S y)) := by
        refine sum_le_sum fun y hy => ?_
        have h : (X : ℝ) < q * |S y| := by
          dsimp [S]
          exact_mod_cast (mem_filter.mp hy).2
        have ht : a + a ≤ t * |S y| := by
          dsimp [a, t]
          field_simp
          linarith
        rcases le_total 0 (S y) with hs | hs
        · rw [abs_of_nonneg hs] at ht
          exact (exp_le_exp.mpr ht).trans (le_add_of_nonneg_right (exp_pos _).le)
        · rw [abs_of_nonpos hs, mul_neg, ← neg_mul] at ht
          exact (exp_le_exp.mpr ht).trans (le_add_of_nonneg_left (exp_pos _).le)
      _ ≤ ∑ y, (exp (t * S y) + exp (-t * S y)) :=
        sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ ≤ _ := by
        rw [sum_add_distrib, two_mul]
        exact add_le_add (window_mgf X t) (by simpa only [neg_sq] using window_mgf X (-t))
  rw [exp_add, ← mul_assoc, ← mul_assoc] at hsum
  have hB := le_of_mul_le_mul_right hsum (exp_pos a)
  have hp : (2 : ℝ) ^ (R + 1) < exp a := by
    have h2 : (2 : ℝ) < exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    calc
      _ < exp 1 ^ (R + 1) := pow_lt_pow_left₀ h2 (by norm_num) (by omega)
      _ = exp (↑R + 1) := by rw [← exp_nat_mul]; simp
      _ ≤ _ := exp_le_exp.mpr ha
  have hfinal : (B.card : ℝ) * 2 ^ R < 2 ^ X := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ exp a from (exp_pos _).le)
    calc
      _ = B.card * exp a * 2 ^ R := by ring
      _ ≤ 2 * 2 ^ X * 2 ^ R := by gcongr
      _ = 2 ^ X * (2 : ℝ) ^ (R + 1) := by ring
      _ < _ := by gcongr
  exact_mod_cast hfinal

#check window_tail
#print axioms window_tail

end AdaptiveMCSP
