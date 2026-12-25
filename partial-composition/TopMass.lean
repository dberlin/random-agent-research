module
public import HalfDual
import all HalfDual

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset Unbounded
open scoped Classical
noncomputable section

variable {J B : Type} [Fintype J] [Fintype B]

private theorem block_indicator (x : Cube (J × B)) :
    (if (∀ i, ¬ ∀ b, x (i,b) = true) then (1 : ℝ) else 0) = legal x := by
  split <;> rename_i h
  · symm
    apply prod_eq_one
    intro i _
    exact ite_eq_right (fun e => h i (congrFun e))
  · obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    exact prod_eq_zero (mem_univ i) (ite_eq_left (funext (not_not.mp hi)))

private theorem row_count : (∑ x : Cube B, rowGood x) = (2 : ℝ)^Fintype.card B - 1 := by
  have split (x : Cube B) : rowGood x = 1 - if x = fun _ => true then 1 else 0 := by
    unfold rowGood
    split <;> simp
  simp_rw [split]
  rw [sum_sub_distrib]
  simp [Cube]

theorem block_count [Nonempty B] :
    (∑ x : Cube (J × B), if (∀ i, ¬ ∀ b, x (i,b) = true) then (1 : ℝ) else 0) =
      ((2 : ℝ)^Fintype.card B - 1)^Fintype.card J := by
  simp_rw [block_indicator]
  calc
    _ = ∏ _ : J, ∑ z : Cube B, rowGood z := by
      rw [Fintype.prod_sum (κ := fun _ => Cube B)]
      exact Fintype.sum_equiv (Equiv.curry J B Bool) _ _ (fun _ => rfl)
    _ = _ := by simp [row_count]

theorem block_mass [Nonempty B] :
    |∑ x : Cube (J × B), (∏ i, sgn (x i)) *
      (if (∀ i, ¬ ∀ b, x (i,b) = true) then (1 : ℝ) else 0)| = 1 := by
  simp_rw [block_indicator]
  exact legal_mass (J := J) (B := B)

#check block_count
#print axioms block_count
#check block_mass
#print axioms block_mass
end
end PartialComposition.Secret.Linear.ParityPrice
