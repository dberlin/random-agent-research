module
public import LinearPreprocess

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep
open Finset

variable {m : ℕ}

def chi (v : Finset (Fin m)) (x : Fin m → Bool) : ℤ :=
  ∏ j ∈ v, if x j then (1 : ℤ) else -1

theorem factor_eq (v : Finset (Fin m)) (x : Fin m → Bool) :
    (Greedy.factor v x : ℤ) = 2 + chi v x := by
  have h : |chi v x| = |(1 : ℤ)| := by
    rw [chi, abs_prod, abs_one]
    apply prod_eq_one
    intro j _
    cases x j <;> simp
  change ((if chi v x = -1 then 1 else 3 : ℕ) : ℤ) = _
  rcases eq_or_eq_neg_of_abs_eq h with e | e <;> norm_num [e]

theorem chi_mul (v : Finset (Fin m)) (x y : Fin m → Bool) :
    chi v (fun j => x j == y j) = chi v x * chi v y := by
  unfold chi
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hx : x j = true <;> by_cases hy : y j = true <;> simp [hx, hy]

/-- Restoring the empty row gives the powerset expansion of a product
whose factors are two for positive signs and zero for negative signs. -/
theorem chi_sum (x : Fin m → Bool) :
    1 + ∑ v ∈ Greedy.rows (Fin m), chi v x = if x = (fun _ => true) then (2 : ℤ)^m else 0 := by
  have he : chi ∅ x = 1 := by simp [chi]
  rw [← he, Greedy.rows, add_sum_erase _ (fun v => chi v x) (by simp)]
  unfold chi
  rw [← prod_one_add]
  split
  · next h => simp [h, one_add_one_eq_two]
  · next h =>
      obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      apply prod_eq_zero (mem_univ j)
      simp [hj]

#check factor_eq
#print axioms factor_eq
#check chi_mul
#print axioms chi_mul
#check chi_sum
#print axioms chi_sum
end PartialComposition.Secret.Linear.Sweep
