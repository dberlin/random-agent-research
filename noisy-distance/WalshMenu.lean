module

public import WalshMoment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace Noise.Walsh
noncomputable section
open Finset Real

variable {a B : ℕ}

private theorem row_prod (i j : Bits a) :
    sign (walshBit i j) = -∏ k, (-1 : ℝ) ^ (if i k && j k then 1 else 0 : ℕ) := by
  rw [prod_pow_eq_pow_sum]
  unfold walshBit sign
  generalize (∑ k, if i k && j k then 1 else 0 : ℕ) = n
  by_cases h : Odd n
  · simp [h, h.neg_one_pow]
  · simp [h, (Nat.not_odd_iff_even.mp h).neg_one_pow]

/-- Walsh rows are orthogonal even with the globally reversed sign convention. -/
private theorem orthogonal (i k : Bits a) :
    (∑ j, sign (walshBit i j) * sign (walshBit k j)) =
      if i = k then (2 : ℝ)^a else 0 := by
  by_cases h : i = k
  · subst k
    simp [← sq, Bits]
  rw [ite_eq_right h]
  obtain ⟨l, hl⟩ := Function.ne_iff.mp h
  simp_rw [row_prod, neg_mul_neg, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun l (b : Bool) =>
    (-1 : ℝ) ^ (if i l && b then 1 else 0 : ℕ) * (-1 : ℝ) ^ (if k l && b then 1 else 0 : ℕ))]
  apply prod_eq_zero (mem_univ l)
  rw [Fintype.sum_bool]
  cases h₁ : i l <;> cases h₂ : k l <;> simp_all

private def coeff (p : Bits a → Bool) (j : Bits a) : ℝ :=
  ∑ i, sign (p i) * sign (walshBit i j)

private theorem energy (p : Bits a → Bool) :
    (∑ j, coeff p j ^ 2) = ((2 : ℝ)^a)^2 := by
  have row (i : Bits a) :
      (∑ j, ∑ k, sign (p i) * sign (walshBit i j) * (sign (p k) * sign (walshBit k j))) =
        (2 : ℝ)^a := by
    rw [sum_comm, sum_eq_single i]
    · simp [← sq, mul_pow, Bits]
    · intro k _ hki
      have ho := orthogonal i k
      rw [ite_eq_right (Ne.symm hki)] at ho
      calc
        _ = sign (p i) * sign (p k) * ∑ j, sign (walshBit i j) * sign (walshBit k j) := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [ho, mul_zero]
    · simp
  simp_rw [coeff, sq, sum_mul_sum]
  rw [sum_comm]
  simp [row, Bits]

/-- A score is linear in the input signs. -/
def score (p x : Bits a → Bool) : ℝ := ∑ i, sign (p i) * corr x i

private theorem linear_score (p x : Bits a → Bool) (t : ℝ) :
    t * score p x = ∑ j, sign (x j) * (t * coeff p j) := by
  simp only [score, corr_eq, coeff, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- Subgaussian estimate via factorization over the independent uniform bits. -/
private theorem signed_mgf {I : Type} [Fintype I] [DecidableEq I] (c : I → ℝ) :
    (∑ x : I → Bool, exp (∑ j, sign (x j) * c j)) ≤
      (Fintype.card (I → Bool) : ℝ) * exp ((∑ j, c j ^ 2) / 2) := by
  simp_rw [exp_sum]
  rw [← Fintype.prod_sum (fun j (b : Bool) => exp (sign b * c j))]
  calc
    _ ≤ ∏ j, 2 * exp (c j ^ 2 / 2) := by
      refine prod_le_prod₀ (fun j _ => sum_nonneg fun b _ => (exp_pos _).le) ?_
      intro j _
      have h := cosh_le_exp_half_sq (c j)
      rw [cosh_eq] at h
      rw [Fintype.sum_bool]
      simp [sign]
      linarith only [h]
    _ = _ := by
      rw [prod_mul_distrib, ← exp_sum, ← sum_div]
      simp

/-- Pay for all messages before selecting one. The exponential tangent at the
    bound avoids taking logarithms or assuming that the selector is injective. -/
private theorem menu {X S : Type} [Fintype X] [Fintype S] (sel : X → S)
    (F : S → X → ℝ) (V : ℝ) (hcard : Fintype.card S ≤ 2 ^ B)
    (h : ∀ s, (∑ x, exp (F s x)) ≤ (Fintype.card X : ℝ) * exp V) :
    (∑ x, F (sel x) x) ≤ (Fintype.card X : ℝ) * (B + V) := by
  have hc : (Fintype.card S : ℝ) ≤ exp B := by
    calc
      _ ≤ (2 : ℝ)^B := by exact_mod_cast hcard
      _ ≤ exp 1 ^ B := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
      _ = exp B := by rw [← exp_nat_mul, mul_one]
  have hu : (∑ x, exp (F (sel x) x)) ≤ (Fintype.card X : ℝ) * exp (B + V) := by
    calc
      _ ≤ ∑ x, ∑ s, exp (F s x) :=
        sum_le_sum fun x _ => single_le_sum (fun s _ => (exp_pos (F s x)).le) (mem_univ (sel x))
      _ ≤ ∑ _s : S, (Fintype.card X : ℝ) * exp V := by
        rw [sum_comm]
        exact sum_le_sum fun s _ => h s
      _ = (Fintype.card S : ℝ) * ((Fintype.card X : ℝ) * exp V) := by simp
      _ ≤ exp B * ((Fintype.card X : ℝ) * exp V) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [exp_add]; ring
  have hl := sum_le_sum (s := univ) fun x _ => add_one_le_exp (F (sel x) x - (B + V))
  simp only [exp_sub, ← sum_div, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul] at hl
  linarith only [hl, (div_le_iff₀ (exp_pos _)).mpr hu]

theorem menu_score {S : Type} [Fintype S] (sel : (Bits a → Bool) → S)
    (out : S → Bits a → Bool) (t : ℝ) (hcard : Fintype.card S ≤ 2 ^ B) :
    t * (∑ x, score (out (sel x)) x) ≤
      (Fintype.card (Bits a → Bool) : ℝ) * (B + t^2 * ((2 : ℝ)^a)^2 / 2) := by
  rw [mul_sum]
  apply menu sel (fun s x => t * score (out s) x) _ hcard
  intro s
  have h := signed_mgf (fun j => t * coeff (out s) j)
  simp only [mul_pow, ← mul_sum, energy] at h
  simp_rw [linear_score]
  exact h

end
end Noise.Walsh
