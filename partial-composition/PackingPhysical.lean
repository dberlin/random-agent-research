module

public import PackingOptimum
import all FractionalPacking

@[expose] public section
noncomputable section
namespace PartialComposition.FractionalPacking
open Finset
open scoped Classical
variable {I : Type} {J : I → Type}

/-- Reindexing physical signs does not select any extension of the promise. -/
def flatten (J : I → Type) : Blocks J ≃ Cube (Sigma J) where
  toFun := (blocks J).encode
  invFun z i j := z ⟨i,j⟩
  left_inv _ := rfl
  right_inv _ := rfl

def physical (F : Promise (Blocks J)) : Promise (Cube (Sigma J)) := F ∘ (flatten J).symm

lemma physical_legal [Fintype I] {f : Promise (Cube I)} {g : ∀ i, Promise (Cube (J i))}
    {u : Blocks J} {x : Cube I} {b : Bool} (hu : complete g u x) (hx : f x = some b) :
    physical (composition f g) (flatten J u) = some b :=
  (eval_complete f hu).trans hx

variable [Fintype I] [∀ i, Fintype (J i)]

lemma physical_totals (F : Promise (Blocks J)) (u : Blocks J) (a : Sigma J → ℝ) :
    totals (blocks J) F u a = totals (ordinary _) (physical F) (flatten J u) a := by
  have load_eq (p : Cube (Sigma J) → ℝ) (i : Sigma J) :
      load (blocks J) u (p ∘ flatten J) i = load (ordinary _) (flatten J u) p i :=
    Equiv.sum_comp (flatten J) (fun z => p z * flag (z i ≠ flatten J u i))
  ext t
  constructor
  · rintro ⟨p,hp,h⟩
    let q := p ∘ (flatten J).symm
    refine ⟨q,⟨fun z => hp.1 ((flatten J).symm z),
      fun z hz => hp.2.1 ((flatten J).symm z) hz,fun i => ?_⟩,?_⟩
    · rw [← load_eq]
      exact hp.2.2 i
    · exact (Equiv.sum_comp (flatten J).symm p).trans h
  · rintro ⟨p,hp,h⟩
    refine ⟨p ∘ flatten J,⟨fun z => hp.1 (flatten J z),
      fun z hz => hp.2.1 (flatten J z) hz,fun i => ?_⟩,
      (Equiv.sum_comp (flatten J) p).trans h⟩
    rw [load_eq]
    exact hp.2.2 i

theorem physical_cost {g : ∀ i, Promise (Cube (J i))} {u : Blocks J} {x : Cube I}
    (f : Promise (Cube I)) (hu : complete g u x) {a : Sigma J → ℝ} (ha : ∀ s, 0 ≤ a s) :
    cost (ordinary _) (physical (composition f g)) (flatten J u) a =
      cost (ordinary I) f x (innerCosts g u a) := by
  rw [← composition_cost f hu ha]
  exact congrArg sSup (physical_totals _ _ _).symm

end PartialComposition.FractionalPacking
