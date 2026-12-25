module

public import CopyFamily

@[expose] public section
noncomputable section
namespace Multi.Prism
open Finset Classical

variable {V I : Type}

abbrev Vertex (V I : Type) := V ⊕ (I × Fin 8)

def old (v : V) : Vertex V I := .inl v
def new (i : I) (j : Fin 8) : Vertex V I := .inr (i,j)

/-- A marked vertex chooses one incident edge, independently at each end. -/
structure Marks (V I : Type) where
  mark : I ↪ V
  pick : I → Finset V
  next : Equiv.Perm I

def Valid (m : Marks V I) (E : Finset (Finset V)) : Prop :=
  ∀ i, m.pick i ∈ E ∧ m.mark i ∈ m.pick i

variable (m : Marks V I)

def owner : Vertex V I → V
  | .inl v => v
  | .inr (i,_) => m.mark i

def port (e : Finset V) (v : V) : Vertex V I :=
  if h : ∃ i, m.mark i = v ∧ m.pick i = e then new h.choose 1 else old v

theorem port_cases (e : Finset V) (v : V) :
    port m e v = old v ∨ ∃ i, m.mark i = v ∧ m.pick i = e ∧ port m e v = new i 1 := by
  unfold port
  split
  · next h => exact .inr ⟨_,h.choose_spec.1,h.choose_spec.2,rfl⟩
  · exact .inl rfl

@[simp] theorem port_pick (i : I) : port m (m.pick i) (m.mark i) = new i 1 := by
  have h : ∃ j, m.mark j = m.mark i ∧ m.pick j = m.pick i := ⟨i,rfl,rfl⟩
  rw [port, dite_eq_left h, m.mark.injective h.choose_spec.1]

@[simp] theorem owner_port (e : Finset V) (v : V) : owner m (port m e v) = v := by
  rcases port_cases m e v with h | ⟨i,hi,_,h⟩
  · rw [h]; rfl
  · rw [h]; exact hi

def rep (e : Finset V) := e.image (port m e)

@[simp] theorem owner_rep (e : Finset V) : (rep m e).image (owner m) = e := by
  simp [rep, image_image, Function.comp_def]

theorem rep_injective : Function.Injective (rep m) := by
  intro e f h
  rw [← owner_rep m e, h, owner_rep]

/-- Positions 0,1 are p,q. The prism between i and its successor consists of
positions 5,6,7 of i and 2,3,4 of the successor, with two matching edges. -/
def block (i : I) : Finset (Finset (Vertex V I)) :=
  let x := new (V := V) i
  let y := new (V := V) (m.next i)
  {{old (m.mark i), x 0}, {x 0, x 1}, {x 0, x 2}, {x 1, x 5},
   {x 2, x 3}, {x 2, x 4}, {x 3, x 4}, {x 5, x 6}, {x 5, x 7}, {x 6, x 7},
   {x 6, y 3}, {x 7, y 4}}

def graph [Fintype I] (E : Finset (Finset V)) := E.image (rep m) ∪ univ.biUnion (block m)

theorem mem_graph [Fintype I] {E : Finset (Finset V)} {f : Finset (Vertex V I)} :
    f ∈ graph m E ↔ (∃ e ∈ E, rep m e = f) ∨ ∃ i, f ∈ block m i := by
  simp only [graph, mem_union, mem_image, mem_biUnion, mem_univ, true_and]

#check graph
#print axioms owner_rep
#print axioms mem_graph
end Multi.Prism
