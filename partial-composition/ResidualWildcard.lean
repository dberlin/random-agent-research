module

public import ResidualSigns

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Residual
open Unbounded (Nonconstant)
open scoped Classical
variable {n m : ℕ} {J : Fin n → Type} {g : ∀ i, Promise (Cube (J i))}
    (e : Fin m ≃ Active g)

def select (x : Blocks J) : Blocks (family e) := fun j => x (e j).val

def restore (y : Blocks (family e)) : Blocks J := fun i =>
  if hi : Nonconstant (g i) then
    Equiv.piCongrLeft (fun a : Active g => Cube (J a.val)) e y ⟨i,hi⟩
  else representative (g i)

lemma restore_at (y : Blocks (family e)) (j : Fin m) : restore e y (e j).val = y j := by
  rw [restore,dite_eq_left (e j).property]
  exact Equiv.piCongrLeft_apply_apply (fun a : Active g => Cube (J a.val)) e y j

lemma retained {i} (hi : Nonconstant (g i)) : ∃ j, (e j).val = i :=
  ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩

lemma cohere {s : Cube (Fin m)} {z : Cube (Fin n)} (h : Matches e s z) {j : Fin m} :
    z (e j).val = s j := congrFun h.1 j

private lemma forced {k : ℕ} {V : Fin k → Type} (F : Promise (Cube (Fin k)))
    (G : ∀ i, Promise (Cube (V i))) (x : Blocks V) (b : Bool) :
    wildcard F G x = some b ↔ ∀ z, agrees G x z → F z = some b := by
  unfold wildcard
  split
  · rename_i h
    constructor
    · intro eq z hz
      exact (h.choose_spec z hz).trans eq
    · intro hh
      let z (i) := (G i (x i)).getD false
      have hz : agrees G x z := by intro i w v; unfold z; rw [v]; rfl
      exact (h.choose_spec z hz).symm.trans (hh z hz)
  · rename_i h
    exact ⟨fun eq => by contradiction,fun hh => (h ⟨b,hh⟩).elim⟩

variable (f : Promise (Cube (Fin n)))

/-- An illegal constant block can only add completion requirements. -/
theorem wildcard_select (x : Blocks J) (b : Bool) (hx : wildcard f g x = some b) :
    wildcard (outer e f) (inner e) (select e x) = some b := by
  refine (forced _ _ _ _).mpr fun s hs => (outer_iff _ _ _ _).mpr fun z hz =>
    (forced _ _ _ _).mp hx z ?_
  intro i w v
  by_cases hi : Nonconstant (g i)
  · obtain ⟨j,rfl⟩ := retained e hi
    exact (cohere e hz).trans (hs j w v)
  · exact hz.2 i hi _ _ v

theorem wildcard_restore (y : Blocks (family e)) (b : Bool)
    (hy : wildcard (outer e f) (inner e) y = some b) : wildcard f g (restore e y) = some b := by
  refine (forced _ _ _ _).mpr fun z hz => (outer_iff e f (restrict e z) b).mp
    ((forced _ _ _ _).mp hy (restrict e z) ?_) z ⟨rfl,?_⟩
  · intro j w v
    exact hz (e j).val w (by rw [restore_at]; exact v)
  · intro i hi x w v
    exact hz i w (by rw [restore,dite_eq_right hi]; exact fixed hi v)

end PartialComposition.Weighted.Residual
