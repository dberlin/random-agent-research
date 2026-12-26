module
public import FractionalPacking
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
namespace PartialComposition.FractionalPacking
open Finset
open scoped Classical

/-- Round the scaled masses down to copies and the coordinate degrees strictly up.
The total loss is at most one copy per input, even when some capacities vanish. -/
theorem Feasible.copies {I : Type} [Fintype I] {f : Promise (Cube I)} {x : Cube I}
    {a : I → ℝ} {p : Cube I → ℝ} (h : Feasible (ordinary I) f x a p)
    (ha : ∀ i, 0 ≤ a i) (r : ℝ) (hr : 1 ≤ r) :
    ∃ (J : Type) (_ : Fintype J) (z : J → Cube I) (D : I → ℕ),
      (∀ j, Opposite f x (z j)) ∧
      r^2 * (∑ y, p y) - Fintype.card (Cube I) ≤ (Fintype.card J : ℝ) ∧
      (∀ i, 0 < D i) ∧
      (∀ i, ((univ.filter fun j => z j i ≠ x i).card : ℝ) ≤ 4 * (D i : ℝ)^2 / Real.pi^2) ∧
      ∀ i, (D i : ℝ) ≤ r * (Real.pi / 2) * Real.sqrt (a i) + 1 := by
  let n (y : Cube I) := ⌊r^2 * p y⌋₊
  let J := Σ y : Cube I, Fin (n y)
  let b (i : I) := r * (Real.pi / 2) * Real.sqrt (a i)
  let D (i : I) := ⌊b i⌋₊ + 1
  have hb (i) : 0 ≤ b i := by unfold b; positivity
  refine ⟨J, inferInstance, Sigma.fst, D, ?_, ?_, fun i => Nat.succ_pos _, ?_, ?_⟩
  · rintro ⟨y,k⟩
    apply h.opposite
    intro zero
    have pos := k.isLt
    simp [n, zero] at pos
  · have loss (y) : r^2 * p y - 1 ≤ (n y : ℝ) :=
      sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    simp only [J, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    simpa only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
      using sum_le_sum (s := univ) (fun y _ => loss y)
  · intro i
    have up : b i ≤ (D i : ℝ) := by
      simp only [D, Nat.cast_succ]
      exact (Nat.lt_floor_add_one _).le
    calc
      _ = ∑ y, (n y : ℝ) * flag (y i ≠ x i) := by
        rw [← sum_boole, Fintype.sum_sigma]
        refine sum_congr rfl fun y _ => ?_
        by_cases hy : y i = x i <;> simp [flag, hy]
      _ ≤ r^2 * load (ordinary I) x p i := by
        rw [load, mul_sum]
        apply sum_le_sum
        intro y _
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (sq_nonneg r) (h.1 y)))
        unfold flag; split <;> simp
      _ ≤ r^2 * a i := mul_le_mul_of_nonneg_left (h.2.2 i) (sq_nonneg r)
      _ ≤ 4 * (D i : ℝ)^2 / Real.pi^2 := by
        apply (le_div_iff₀ (pow_pos Real.pi_pos 2)).mpr
        calc
          _ = 4 * (b i)^2 := by
            unfold b
            rw [mul_pow, Real.sq_sqrt (ha i)]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb i) up 2) (by norm_num)
  · intro i
    simp only [D, Nat.cast_succ]
    exact add_le_add_left (Nat.floor_le (hb i)) 1

#check Feasible.copies
#print axioms Feasible.copies
end PartialComposition.FractionalPacking
