module

public import Model

@[expose] public section
namespace Noise
open scoped Classical

/-- An address-aware binary merge. Only the state is passed between levels. -/
structure Block {X : Type} [Fintype X] (H : Family X) (n K g b : ℕ) where
  State : Type
  finite : Fintype State
  bound : @Fintype.card State finite ≤ 2 ^ b
  good : ℕ → Finset X → (X → Bool) → State → Prop
  leaf : X → Bool → State
  merge : ℕ → Finset X → Finset X → State → State → State
  report : State → Bool
  init : ∀ x f, good 0 {x} f (leaf x (f x))
  combine : ∀ l A B f u v, l < n → Disjoint A B → good l A f u → good l B f v →
    good (l+1) (A ∪ B) f (merge l A B u v)
  finish : ∀ f u, good n Finset.univ f u →
    (Near H K f → report u = true) ∧ (Far H (K+g) f → report u = false)

end Noise
