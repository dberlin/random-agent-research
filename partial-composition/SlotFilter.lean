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
theorem filter_bound {d : ℕ} (low : d < Fintype.card G) {f : Row G A → ℝ}
    (deg : Deg (ordinary _).coord d f) (unit : ∀ x, dead x → |f x| ≤ 1)
    (μ : Cube A → ℝ) (mass : ∑ x, μ x = 1) (pos : ∀ x, 0 ≤ μ x)
    (atom : 1/2 ≤ μ (fun _ => false)) :
    |mean (fun _ : G => μ) (fun x => f (joint x))| ≤ 1 := by
  let z : Cube A := fun _ => false
  let ν (x : Cube A) := μ x - if x = z then 1 else 0
  have zero : ∑ x, ν x = 0 := by simp [ν,sum_sub_distrib,mass]
  have dom (x : Cube A) : |ν x| ≤ μ x := by
    by_cases eq : x = z
    · subst x; unfold ν; rw [ite_eq_left rfl,abs_le]; change 1/2 ≤ μ z at atom; constructor <;> linarith
    · simp [ν,eq,abs_of_nonneg (pos x)]
  have cancel : mean (fun _ : G => ν) (fun x => f (joint x)) = 0 := by
    have c := cancels (fun _ : G => μ) (fun _ => ν) univ (r:=1)
      (by simpa using low) (fun _ => vanishes_one _ zero) f deg
    have eq : chooseRows (fun _ : G => μ) (fun _ => ν) univ = fun _ => ν := by
      funext i; simp [chooseRows]
    rwa [eq] at c
  let w (x : G → Cube A) := (∏ i, μ (x i)) - ∏ i, ν (x i)
  have total : ∑ x, w x = 1 := by
    let _ : Nonempty G := Fintype.card_pos_iff.mp (by omega)
    unfold w
    rw [sum_sub_distrib,← Fintype.prod_sum (κ:=fun _ : G => Cube A) (fun _ => μ),
      ← Fintype.prod_sum (κ:=fun _ : G => Cube A) (fun _ => ν)]
    simp [mass,zero]
  rw [← sub_zero (mean _ _),← cancel]
  unfold mean
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ total.le
  apply sum_le_sum
  intro x _
  rw [← mul_sub,abs_mul]
  have cmp (t : Finset G) : |∏ i ∈ t, ν (x i)| ≤ ∏ i ∈ t, μ (x i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [prod_insert hi,prod_insert hi,abs_mul]
      exact mul_le_mul (dom _) ih (abs_nonneg _) (pos _)
  have nn : 0 ≤ w x := sub_nonneg.mpr ((le_abs_self _).trans (cmp univ))
  change |f (joint x)| * |w x| ≤ w x
  rw [abs_of_nonneg nn]
  by_cases broken : dead (joint x)
  · exact mul_le_of_le_one_left nn (unit _ broken)
  have eq : w x = 0 := by
    apply sub_eq_zero.mpr
    apply prod_congr rfl
    intro i _
    have ne : x i ≠ z := fun h => broken ⟨i,congrFun h⟩
    simp [ν,ne]
  simp [eq]

#check filter_bound
#print axioms filter_bound
end
end PartialComposition.Secret.Linear.Slot
