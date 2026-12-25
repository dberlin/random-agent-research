module
public import ParityExact

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {N : ℕ}

def first (N : ℕ) : Group N := ⟨0, by unfold groups; positivity⟩

def half (t : ℕ) (l : List ℕ) (f : Mask (labels N)) :=
  f.val (finish t l (first N) 0 0 true)

def slot (t : ℕ) (l : List ℕ) (f : Mask (labels N)) (s : ℕ) :=
  f.val (finish t l (first N) s 0 false)

def clean (t : ℕ) (l : List ℕ) (f : Mask (labels N)) : Prop :=
  ∀ a, f.val (finish t l (first N) 0 a false) = 1

def column (N : ℕ) (j : Group N) := (reader N (fun i => decide (i = j))).val

def active (N : ℕ) (g : Mask (labels N)) := univ.filter fun j : Group N => g.val (column N j) = -1

def compatible (N t : ℕ) (l : List ℕ) (g : Mask (labels N)) (f : Group N → Mask (labels N)) : Prop :=
  (∀ j, clean (N:=N) t l (f j)) ∧ (∀ j, half (N:=N) t l (f j) = g.val (column N j)) ∧
  ∀ s, ∏ j, slot (N:=N) t l (f j) s = 1

def priced (N t : ℕ) (l : List ℕ) (P : Price N) (f : Mask (labels N)) (d : ℕ) : Prop :=
  P f d ∧ clean (N:=N) t l f ∧ half (N:=N) t l f = -1

end
end PartialComposition.Secret.Linear.ParityPrice
