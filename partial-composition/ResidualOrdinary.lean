module

public import ResidualWildcard

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Residual
open Unbounded (Nonconstant)
open scoped Classical
variable {n m : ℕ} {J : Fin n → Type} {g : ∀ i, Promise (Cube (J i))}
    (e : Fin m ≃ Active g) (f : Promise (Cube (Fin n)))

private lemma legal {k : ℕ} {V : Fin k → Type} {F : Promise (Cube (Fin k))}
    {G : ∀ i, Promise (Cube (V i))} {x : Blocks V} {b : Bool}
    (h : composition F G x = some b) : ∃ z, complete G x z ∧ F z = some b := by
  unfold composition at h
  split at h
  · rename_i hz
    exact ⟨_,hz.choose_spec,h⟩
  · contradiction

theorem ordinary_select (x : Blocks J) (b : Bool) (hx : composition f g x = some b) :
    composition (outer e f) (inner e) (select e x) = some b := by
  obtain ⟨z,hz,lab⟩ := legal hx
  have full : complete (inner e) (select e x) (restrict e z) := fun j => hz (e j).val
  refine (Spectral.complete_value _ full).trans ((outer_iff _ _ _ _).mpr fun v hv => ?_)
  have eq : v = z := by
    funext i
    by_cases hi : Nonconstant (g i)
    · obtain ⟨j,rfl⟩ := retained e hi
      exact cohere e hv
    · exact hv.2 i hi _ _ (hz i)
  exact (congrArg f eq).trans lab

theorem ordinary_restore (all : ∀ i, inhabitedAt (g i)) (y : Blocks (family e)) (b : Bool)
    (hy : composition (outer e f) (inner e) y = some b) : composition f g (restore e y) = some b := by
  obtain ⟨s,hs,lab⟩ := legal hy
  obtain ⟨z,hz⟩ := matching e s
  have full : complete g (restore e y) z := by
    intro i
    by_cases hi : Nonconstant (g i)
    · obtain ⟨j,rfl⟩ := retained e hi
      rw [restore_at,cohere e hz]
      exact hs j
    · obtain ⟨x,w,v⟩ := all i
      rw [restore,dite_eq_right hi,hz.2 i hi x w v]
      exact fixed hi v
  exact (Spectral.complete_value f full).trans ((outer_iff e f s b).mp lab z hz)

lemma empty_ordinary [∀ i, Fintype (J i)] (missing : ¬ ∀ i, inhabitedAt (g i)) :
    degree (blocks J) (composition f g) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine minimum (p := fun _ => 0) ⟨Deg.const _,by simp,?_⟩
  intro x b hx
  obtain ⟨z,hz,_⟩ := legal hx
  exact (missing fun i => ⟨x i,z i,hz i⟩).elim

end PartialComposition.Weighted.Residual
