module
public import SlotModel

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset
open scoped Classical
noncomputable section
variable {G A : Type} [Fintype G] [Fintype A]

/-- Remove the top interaction. When the empty group has probability at
    least one half, the remaining law is nonnegative and always broken. -/
theorem filter_law [Nonempty G]
    (μ : Cube A → ℝ) (mass : ∑ x, μ x = 1) (pos : ∀ x, 0 ≤ μ x)
    (atom : 1/2 ≤ μ (fun _ => false)) :
    ∃ w : (G → Cube A) → ℝ, (∑ x, w x) = 1 ∧ (∀ x, 0 ≤ w x) ∧
      (∀ x, w x ≠ 0 → dead (joint x)) ∧
      ∀ {d : ℕ} {f : Row G A → ℝ}, d < Fintype.card G → Deg (ordinary _).coord d f →
        mean (fun _ : G => μ) (fun x => f (joint x)) = ∑ x, w x * f (joint x) := by
  let z : Cube A := fun _ => false
  let ν (x : Cube A) := μ x - if x = z then 1 else 0
  have zero : ∑ x, ν x = 0 := by simp [ν,sum_sub_distrib,mass]
  have dom (x : Cube A) : |ν x| ≤ μ x := by
    by_cases eq : x = z
    · subst x; unfold ν; rw [ite_eq_left rfl,abs_le]; change 1/2 ≤ μ z at atom; constructor <;> linarith
    · simp [ν,eq,abs_of_nonneg (pos x)]
  let w (x : G → Cube A) : ℝ := (∏ i, μ (x i)) - ∏ i, ν (x i)
  refine ⟨w,?_,?_,?_,?_⟩
  · unfold w
    rw [sum_sub_distrib,← Fintype.prod_sum (κ:=fun _ : G => Cube A) (fun _ => μ),
      ← Fintype.prod_sum (κ:=fun _ : G => Cube A) (fun _ => ν)]
    simp [mass,zero]
  · intro x
    apply sub_nonneg.mpr
    refine (le_abs_self _).trans ?_
    suffices cmp : ∀ t : Finset G, |∏ i ∈ t, ν (x i)| ≤ ∏ i ∈ t, μ (x i) from cmp univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [prod_insert hi,prod_insert hi,abs_mul]
      exact mul_le_mul (dom _) ih (abs_nonneg _) (pos _)
  · intro x hx
    by_contra broken
    apply hx
    apply sub_eq_zero.mpr
    apply prod_congr rfl
    intro i _
    have ne : x i ≠ z := fun h => broken ⟨i,congrFun h⟩
    simp [ν,ne]
  · intro d f low deg
    have c := cancels (fun _ : G => μ) (fun _ => ν) univ (r:=1)
      (by simpa using low) (fun _ => vanishes_one _ zero) f deg
    have eq : chooseRows (fun _ : G => μ) (fun _ => ν) univ = fun _ => ν := by
      funext i; simp [chooseRows]
    rw [eq] at c
    rw [← sub_zero (mean _ _),← c]
    unfold mean
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro x _
    rw [← mul_sub,mul_comm]

theorem filter_bound {d : ℕ} (low : d < Fintype.card G) {f : Row G A → ℝ}
    (deg : Deg (ordinary _).coord d f) (unit : ∀ x, dead x → |f x| ≤ 1)
    (μ : Cube A → ℝ) (mass : ∑ x, μ x = 1) (pos : ∀ x, 0 ≤ μ x)
    (atom : 1/2 ≤ μ (fun _ => false)) :
    |mean (fun _ : G => μ) (fun x => f (joint x))| ≤ 1 := by
  let _ : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w,total,nn,supp,eq⟩ := filter_law (G:=G) μ mass pos atom
  rw [eq low deg]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ total.le
  apply sum_le_sum; intro x _
  rw [abs_mul,abs_of_nonneg (nn x)]
  by_cases hx : w x = 0
  · simp [hx]
  exact mul_le_of_le_one_right (nn x) (unit _ (supp _ hx))

#check filter_law
#print axioms filter_law
#check filter_bound
#print axioms filter_bound
end
end PartialComposition.Secret.Linear.Slot
