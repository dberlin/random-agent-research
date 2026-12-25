module
public import UnboundedComposition

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset
open scoped Classical
noncomputable section
variable {S G A : Type}

/-- An empty group makes every word in this slot unavailable. -/
def dead (x : Row G A) : Prop := ∃ i, ∀ a, x (i,a) = false

def atSlot (x : Cube (S × G × A)) (s : S) : Row G A := fun j => x (s,j)

def empty (x : Cube (S × G × A)) : Prop := ∀ i, dead (atSlot x i)

def unique (x : Cube (S × G × A)) : Prop :=
  ∃ i a, atSlot x i = single a ∧ ∀ j, j ≠ i → dead (atSlot x j)

def gate (S G A : Type) : Promise (Cube (S × G × A)) := fun x =>
  if unique x then some true else if empty x then some false else none

/-- A one-sided extrapolation estimate. No control is required on rows
    that are neither broken nor singleton words. -/
def Growth (G A : Type) (k : ℕ) (M : ℝ) : Prop :=
  ∀ f : Row G A → ℝ, Deg (ordinary _).coord (k-1) f →
    (∀ x, dead x → |f x| ≤ 1) → ∃ a : G → A, f (single a) ≤ M

theorem single_live (a : G → A) : ¬ dead (single a) := by
  rintro ⟨i,h⟩
  simpa [single] using h (a i)

theorem gate_true {x : Cube (S × G × A)} : gate S G A x = some true ↔ unique x := by
  unfold gate; split <;> simp_all

theorem gate_false {x : Cube (S × G × A)} : gate S G A x = some false ↔ empty x := by
  have disjoint : unique x → ¬empty x := by
    rintro ⟨i,a,eq,_⟩ h
    exact single_live a (eq ▸ h i)
  unfold gate; split <;> simp_all

#check gate_true
#print axioms gate_true
#check gate_false
#print axioms gate_false
end
end PartialComposition.Secret.Linear.Slot
