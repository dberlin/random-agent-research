module

public import Mathlib

/-!
# Theorem 6: common restrictions force bias

Signs are real numbers of absolute value one. Correlation and density bounds
are written with the positive domain size cleared.
-/

@[expose] public section

namespace SelectiveLookup

open Finset Real
open scoped Classical

variable {X Y P : Type*} [Fintype X] [Nonempty X]

/-- A pattern label and a single global sign for each member of the family.
Only the restrictions to `S` have to match. -/
structure BiasCover (f : Y → X → ℝ) (S : Finset X) (P : Type*) (τ : ℝ) where
  unit : ∀ y x, |f y x| = 1
  corr : ∀ i j, i ≠ j → |∑ x, f i x * f j x| ≤ τ * Fintype.card X
  label : Y → P
  pattern : P → X → ℝ
  sign : Y → ℝ
  sign_unit : ∀ y, |sign y| = 1
  agree : ∀ y x, x ∈ S → sign y * f y x = pattern (label y) x

variable {f : Y → X → ℝ} {S : Finset X} {τ δ : ℝ} {M L s : ℕ}

private theorem bias_group (g : Y → X → ℝ) (A : Finset Y)
    (hu : ∀ i x, |g i x| = 1)
    (hc : ∀ i j, i ≠ j → (∑ x, g i x * g j x) ≤ τ * Fintype.card X)
    (ha : ∀ i ∈ A, ∀ j ∈ A, ∀ x ∈ S, g i x = g j x)
    (hd : δ * Fintype.card X ≤ S.card) (ht : τ < δ) (hδ : δ ≤ 1) :
    (A.card : ℝ) ≤ (1 - τ) / (δ - τ) := by
  obtain h | ⟨a, hA⟩ := A.eq_empty_or_nonempty
  · rw [h, card_empty, Nat.cast_zero]
    exact div_nonneg (by linarith) (by linarith)
  have hsq (i : Y) (x : X) : g i x ^ 2 = 1 := by
    rw [← sq_abs, hu, one_pow]
  let q : ℝ := A.card
  let n : ℝ := Fintype.card X
  have hn : 0 < n := by unfold n; positivity
  have hq : 0 < q := by unfold q; exact_mod_cast card_pos.mpr ⟨a, hA⟩
  have low : δ * n * q ^ 2 ≤ ∑ x, (∑ i ∈ A, g i x) ^ 2 := by
    calc
      _ ≤ (S.card : ℝ) * q ^ 2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      _ = ∑ x ∈ S, (∑ i ∈ A, g i x) ^ 2 := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun x hx => ?_
        rw [sum_congr (s₂ := A) (g := fun _ => g a x) rfl
          (fun i hi => ha i hi a hA x hx), sum_const, nsmul_eq_mul, mul_pow, hsq, mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have row (i : Y) (hi : i ∈ A) :
      (∑ j ∈ A, ∑ x, g i x * g j x) ≤ q * (τ * n) + (1 - τ) * n := by
    calc
      _ ≤ ∑ j ∈ A, (τ * n + if i = j then (1 - τ) * n else 0) := by
        refine sum_le_sum fun j _ => ?_
        by_cases e : i = j
        · subst j
          simp only [↓reduceIte, ← sq, hsq, sum_const, card_univ, nsmul_eq_mul, mul_one]
          unfold n
          exact le_of_eq (by ring)
        · simpa [e, n] using hc i j e
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq_of_mem A i _ hi]
  have high : (∑ x, (∑ i ∈ A, g i x) ^ 2) ≤ q * (q * (τ * n) + (1 - τ) * n) := by
    simp only [sq, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ i ∈ A, ∑ j ∈ A, ∑ x, g i x * g j x := sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _i ∈ A, (q * (τ * n) + (1 - τ) * n) := sum_le_sum row
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
  apply le_of_mul_le_mul_left _ (mul_pos hq hn)
  change q * n * (q * (δ - τ)) ≤ _
  linarith only [low.trans high]

variable [Fintype Y] [Fintype P]

/-- The finite bound, allowing arbitrary real lower bounds on density and
unused labels, including empty fibers and the empty family. -/
theorem BiasCover.card_le (C : BiasCover f S P τ)
    (hd : δ * Fintype.card X ≤ S.card) (ht : τ < δ) (hδ : δ ≤ 1) :
    (Fintype.card Y : ℝ) ≤ Fintype.card P * ((1 - τ) / (δ - τ)) := by
  let g := fun i x => C.sign i * f i x
  have hu (i : Y) (x : X) : |g i x| = 1 := by simp [g, abs_mul, C.unit, C.sign_unit]
  have hc (i j : Y) (h : i ≠ j) : (∑ x, g i x * g j x) ≤ τ * Fintype.card X := by
    calc
      _ = C.sign i * C.sign j * ∑ x, f i x * f j x := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => mul_mul_mul_comm _ _ _ _
      _ ≤ _ := by
        apply (le_abs_self _).trans
        rw [abs_mul, abs_mul, C.sign_unit, C.sign_unit, one_mul, one_mul]
        exact C.corr i j h
  rw [← card_univ, card_eq_sum_card_fiberwise (f := C.label) (t := univ)
    (fun _ _ => mem_univ _), Nat.cast_sum]
  calc
    _ ≤ ∑ _p : P, (1 - τ) / (δ - τ) := by
      refine sum_le_sum fun p _ => bias_group g _ hu hc ?_ hd ht hδ
      intro i hi j hj x hx
      unfold g
      rw [C.agree i x hx, C.agree j x hx, (mem_filter.mp hi).2, (mem_filter.mp hj).2]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- Theorem 6's logarithmic obstruction for a common subset of relative size
at least `2⁻ˢ`. No integrality of the subset's target size is needed. -/
theorem theorem6_bias (C : BiasCover f S P τ) (hY : Fintype.card Y = 2 ^ M)
    (hP : Fintype.card P ≤ 2 ^ L) (hd : 1 / (2 : ℝ) ^ s * Fintype.card X ≤ S.card)
    (ht : τ < 1 / (2 : ℝ) ^ s) :
    (M : ℝ) ≤ L + logb 2 ((1 - τ) / (1 / (2 : ℝ) ^ s - τ)) := by
  have hδ : 1 / (2 : ℝ) ^ s ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hr := div_pos (sub_pos.mpr (ht.trans_le hδ)) (sub_pos.mpr ht)
  have h := (C.card_le hd ht hδ).trans (mul_le_mul_of_nonneg_right
    (show (Fintype.card P : ℝ) ≤ 2 ^ L by exact_mod_cast hP) hr.le)
  rw [hY, Nat.cast_pow, Nat.cast_ofNat] at h
  have t := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
  rwa [logb_mul (by positivity) hr.ne', logb_pow, logb_pow, logb_self_eq_one (by norm_num),
    mul_one, mul_one] at t

/-- The strict exponent bound does not assume positive bias or `τ < 2⁻ˢ`. -/
theorem theorem6_bias_exponent (C : BiasCover f S P τ) (hY : Fintype.card Y = 2 ^ M)
    (hP : Fintype.card P ≤ 2 ^ L) (hd : 1 / (2 : ℝ) ^ s * Fintype.card X ≤ S.card)
    (hτ : 0 ≤ τ) (gap : L + (s + 1) < M) :
    1 / (2 : ℝ) ^ (s + 1) < τ ∧ logb 2 (1 / τ) < (s : ℝ) + 1 := by
  have hhalf : 1 / (2 : ℝ) ^ (s + 1) < τ := by
    by_contra! h
    have e : 1 / (2 : ℝ) ^ s = 2 * (1 / (2 : ℝ) ^ (s + 1)) := by
      rw [pow_succ]; field_simp
    have ht : τ < 1 / (2 : ℝ) ^ s := by
      have : 0 < 1 / (2 : ℝ) ^ (s + 1) := by positivity
      linarith
    have H := theorem6_bias C hY hP hd ht
    have r : (1 - τ) / (1 / (2 : ℝ) ^ s - τ) ≤ 2 ^ (s + 1) := by
      apply (div_le_iff₀ (sub_pos.mpr ht)).mpr
      calc
        _ ≤ 1 := by linarith
        _ = (2 : ℝ) ^ (s + 1) * (1 / (2 : ℝ) ^ (s + 1)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hδ : 1 / (2 : ℝ) ^ s ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have t := logb_le_logb_of_le (b := 2) (by norm_num)
      (div_pos (sub_pos.mpr (ht.trans_le hδ)) (sub_pos.mpr ht)) r
    rw [logb_pow, logb_self_eq_one (by norm_num), mul_one, Nat.cast_add, Nat.cast_one] at t
    have g : (L : ℝ) + (s + 1) < M := by exact_mod_cast gap
    linarith
  have hp : 0 < τ := lt_trans (by positivity) hhalf
  have hrec : 1 / τ < (2 : ℝ) ^ (s + 1) := by
    rw [div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hhalf
  have t : logb 2 (1 / τ) < logb 2 ((2 : ℝ) ^ (s + 1)) :=
    div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hrec) (Real.log_pos (by norm_num))
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one, Nat.cast_add, Nat.cast_one] at t
  exact ⟨hhalf, t⟩

#print axioms BiasCover.card_le
#print axioms theorem6_bias
#print axioms theorem6_bias_exponent

end SelectiveLookup
