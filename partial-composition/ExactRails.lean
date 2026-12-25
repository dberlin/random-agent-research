module
public import PromiseDegree

@[expose] public section
namespace PartialComposition.Secret.Linear
open scoped Classical
noncomputable section

variable {N : ℕ} {A B : Type}

/-- Replace each variable by an AND on a disjoint set of coordinates. -/
def andLift (B : Type) (f : Promise (Cube A)) : Promise (Cube (A × B)) :=
  fun x => f (fun i => decide (∀ j : B, x (i,j) = true))

/-- A term in the unrestricted list hits an input supported on the selected wires. -/
def railHit (v : Valid N) (l : List ℕ) (wire : A → ℕ) (x : Cube A) (c : Choices N l) :=
  ∀ p, ∃ a, keyAt v l c p = wire a ∧ x a = true

/-- A subpromise on distinct physical input variables. All unselected bits
    are zero. Uniqueness is tested against arbitrary retained terms. -/
structure Rails (v : Valid N) (l : List ℕ) (f : Promise (Cube A)) where
  wire : A → ℕ
  inj : Function.Injective wire
  bound : ∀ i, wire i < inputs N l
  legal : ∀ x b, f x = some b → ∃ c, railHit v l wire x c ∧ colorAt N l c = b ∧
    ∀ d, railHit v l wire x d → d = c

end
end PartialComposition.Secret.Linear
