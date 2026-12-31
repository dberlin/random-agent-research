module

public import ResidualOrdinary

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Residual
open Unbounded (Nonconstant)
open scoped Classical
variable {n m : ℕ} {J : Fin n → Type} {g : ∀ i, Promise (Cube (J i))}
    (e : Fin m ≃ Active g)

lemma select_linear (a : Sigma (family e)) :
    Deg (blocks J).coord 1 (fun x => (blocks (family e)).coord a (select e x)) :=
  Deg.var (x := (blocks J).coord) ⟨(e a.1).val,a.2⟩

lemma restore_linear (a : Sigma J) :
    Deg (blocks (family e)).coord 1 (fun y => (blocks J).coord a (restore e y)) := by
  obtain ⟨i,j⟩ := a
  change Deg _ 1 (fun y => sgn (restore e y i j))
  by_cases hi : Nonconstant (g i)
  · obtain ⟨k,rfl⟩ := retained e hi
    simp only [restore_at]
    exact Deg.var (x := (blocks (family e)).coord) ⟨k,j⟩
  · simp only [restore,dite_eq_right hi]
    exact Deg.constant _

variable [∀ i, Fintype (J i)]

lemma same_degree {F : Promise (Blocks J)} {G : Promise (Blocks (family e))}
    (down : ∀ x b, F x = some b → G (select e x) = some b)
    (up : ∀ y b, G y = some b → F (restore e y) = some b) :
    degree (blocks J) F = degree (blocks (family e)) G := by
  apply le_antisymm
  · obtain ⟨p,d,u,v⟩ := optimal (blocks (family e)) G
    have h := d.subst (select e) (select_linear e)
    rw [mul_one] at h
    exact minimum (p := fun x => p (select e x))
      ⟨h,fun x => u _,fun x b hx => v _ _ (down x b hx)⟩
  · obtain ⟨p,d,u,v⟩ := optimal (blocks J) F
    have h := d.subst (restore e) (restore_linear e)
    rw [mul_one] at h
    exact minimum (p := fun y => p (restore e y))
      ⟨h,fun y => u _,fun y b hy => v _ _ (up y b hy)⟩

/-- No layer assumption is needed. Neither direction assumes that the
    value of a constant block is defined on its entire input cube. -/
theorem degree_reduction (f : Promise (Cube (Fin n))) :
    degree (blocks J) (wildcard f g) = degree (blocks (family e)) (wildcard (outer e f) (inner e)) ∧
    degree (blocks J) (composition f g) = if ∀ i, inhabitedAt (g i) then
      degree (blocks (family e)) (composition (outer e f) (inner e)) else 0 := by
  refine ⟨same_degree e (wildcard_select e f) (wildcard_restore e f),?_⟩
  split
  · rename_i all
    exact same_degree e (ordinary_select e f) (ordinary_restore e f all)
  · rename_i missing
    exact empty_ordinary f missing

end PartialComposition.Weighted.Residual
