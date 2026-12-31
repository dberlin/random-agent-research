module

public import WeightedComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Residual
open Unbounded (Nonconstant)
open scoped Classical
variable {n m : ℕ} {J : Fin n → Type}

abbrev Active (g : ∀ i, Promise (Cube (J i))) := {i // Nonconstant (g i)}

def inhabitedAt {I : Type} (q : Promise (Cube I)) := ∃ x b, q x = some b

def representative {I : Type} (q : Promise (Cube I)) : Cube I :=
  if h : inhabitedAt q then h.choose else fun _ => false

lemma fixed {I : Type} {q : Promise (Cube I)} (h : ¬ Nonconstant q)
    {x b} (v : q x = some b) : q (representative q) = some b := by
  have existsLabel : inhabitedAt q := ⟨x,b,v⟩
  rw [representative,dite_eq_left existsLabel]
  obtain ⟨c,hc⟩ := existsLabel.choose_spec
  by_cases eq : c = b
  · exact hc.trans (congrArg some eq)
  · exfalso
    apply h
    intro w
    have : w = b ∨ w = c := by cases w <;> cases b <;> cases c <;> simp_all
    rcases this with rfl|rfl
    · exact ⟨x,v⟩
    · exact ⟨_,hc⟩

variable {g : ∀ i, Promise (Cube (J i))} (e : Fin m ≃ Active g)

abbrev family (j : Fin m) := J (e j).val
abbrev inner (j : Fin m) : Promise (Cube (family e j)) := g (e j).val

def restrict (z : Cube (Fin n)) : Cube (Fin m) := fun j => z (e j).val

def patch (s : Cube (Fin m)) (z : Cube (Fin n)) : Cube (Fin n) := fun i =>
  if h : Nonconstant (g i) then s (e.symm ⟨i,h⟩) else z i

lemma restrict_patch (s : Cube (Fin m)) (z : Cube (Fin n)) : restrict e (patch e s z) = s := by
  funext j
  rw [restrict,patch,dite_eq_left (e j).property]
  exact congrArg s (e.symm_apply_apply j)

def Matches (s : Cube (Fin m)) (z : Cube (Fin n)) : Prop :=
  restrict e z = s ∧ ∀ i, ¬ Nonconstant (g i) → ∀ x b, g i x = some b → z i = b

lemma matching (s : Cube (Fin m)) : ∃ z, Matches e s z := by
  let v (i) := (g i (representative (g i))).getD false
  refine ⟨patch e s v,restrict_patch e s v,fun i hi x b h => ?_⟩
  rw [patch,dite_eq_right hi,show v i = b by unfold v; rw [fixed hi h]; rfl]

/-- Fix every nonempty constant sign; all completions of the empty
    blocks must be legal with the same output. -/
def outer (f : Promise (Cube (Fin n))) : Promise (Cube (Fin m)) := fun s =>
  if h : ∃ b, ∀ z, Matches e s z → f z = some b then some h.choose else none

theorem outer_iff (f : Promise (Cube (Fin n))) (s : Cube (Fin m)) (b : Bool) :
    outer e f s = some b ↔ ∀ z, Matches e s z → f z = some b := by
  unfold outer
  split
  · rename_i h
    constructor
    · intro eq z hz
      exact (h.choose_spec z hz).trans eq
    · intro hh
      obtain ⟨z,hz⟩ := matching e s
      exact (h.choose_spec z hz).symm.trans (hh z hz)
  · rename_i h
    exact ⟨fun eq => by contradiction,fun hh => (h ⟨b,hh⟩).elim⟩

end PartialComposition.Weighted.Residual
