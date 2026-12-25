module
public import PathAccess

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead
open Finset
open scoped Classical

abbrev Tape := ℕ → Bool

/-- A predicate whose truth depends on a fixed set of at most `K` positions. -/
def SmallTest (K : ℕ) (f : Tape → Prop) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ K ∧ ∀ x y : Tape, (∀ i ∈ S, x i = y i) → (f x ↔ f y)

/-- Guess one half bit at each level. Each history is checked by `h+1` local tests. -/
abbrev History (h : ℕ) := Fin h → Bool

theorem history_card (h : ℕ) : Fintype.card (History h) = 2^h := by simp [History]

def Traces (K h : ℕ) (P : Tape → Prop) : Prop :=
  ∃ F : History h → Fin (h+1) → Tape → Prop,
    (∀ a j, SmallTest K (F a j)) ∧
    (∀ x, P x ↔ ∃ a, ∀ j, F a j x) ∧
    ∀ x a b, (∀ j, F a j x) → (∀ j, F b j x) → a = b

/-- Both polarities of each actual input bit are supplied to the monotone layers. -/
def literals {n : ℕ} (b : Fin n → Bool) : Cube (Fin n × Bool) :=
  fun p => b p.1 == p.2

#check history_card
#print axioms history_card
end PartialComposition.Secret.Linear.LocalRead
