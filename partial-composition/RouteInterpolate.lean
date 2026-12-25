module
public import PromiseDegree

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open Finset
open scoped Classical
noncomputable section

/-- A color determined by affine Boolean reads admits exact signed interpolation
    on the given inputs, with at most one degree per read. -/
theorem interpolate {I Ω J : Type} (x : Ω → Cube I) (color : Ω → Bool)
    (S : Finset J) (b : Ω → J → Bool)
    (read : ∀ j ∈ S, ∃ p : Cube I → ℝ, Deg (ordinary I).coord 1 p ∧ ∀ c, p (x c) = sgn (b c j))
    (det : ∀ a c, (∀ j ∈ S, b a j = b c j) → color a = color c) :
    ∃ p : Cube I → ℝ, Deg (ordinary I).coord S.card p ∧ ∀ c, p (x c) = sgn (color c) := by
  choose r deg eval using fun j : S => read j.val j.property
  let proj (c : Ω) : Cube S := fun j => b c j.val
  let f (z : Cube S) : ℝ := if h : ∃ a, proj a = z then sgn (color h.choose) else 0
  have correct (c : Ω) : f (proj c) = sgn (color c) := by
    have h : ∃ a, proj a = proj c := ⟨c,rfl⟩
    unfold f
    rw [dite_eq_left h]
    exact congrArg sgn (det _ _ fun j hj => congrFun h.choose_spec ⟨j,hj⟩)
  have hd : Deg (ordinary S).coord S.card f := by
    simpa using exactDegree (ordinary S) f
  let u (y : Cube I) : Cube S := fun j => decide (r j y = 1)
  have hu (c : Ω) : u (x c) = proj c := by
    funext j
    simp only [u,eval,proj]
    cases b c j.val <;> norm_num [sgn]
  obtain ⟨p,hp,agree⟩ := hd.lift (fun y => ∃ c, x c = y) u r deg (by
    rintro j _ ⟨c,rfl⟩
    rw [hu]
    exact eval j c)
  rw [mul_one] at hp
  refine ⟨p,hp,fun c => ?_⟩
  rw [agree _ ⟨c,rfl⟩,hu,correct]

#check interpolate
#print axioms interpolate
end
end PartialComposition.Secret.Linear.Signal
