module

public import LiftRectangles

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open scoped Classical

variable {I T J : Type}

abbrev Transcript (J : Type) := J → Fin 2 × Bool

def record (key : T → J → I) (t : T) (y : Bob I (Fin 2)) : Transcript J :=
  fun j => (y.1 (key t j),y.2 (key t j))

def boxes (key : T → J → I) (value : T → J → Bool) (color : T → Bool) :
    Rectangles (Alice I (Fin 2)) (Bob I (Fin 2)) (T × Transcript J) where
  row p x := ∀ j, (x (key p.1 j,(p.2 j).1) == (p.2 j).2) = value p.1 j
  col p y := p.2 = record key p.1 y
  color p := color p.1

/-- It suffices that exactly one conjunction fires on each legal word and
    carries its label. Neither distinct literals nor any condition on
    illegal words is required. -/
def UniqueTerms (f : Promise (Cube I)) (key : T → J → I) (value : T → J → Bool) (color : T → Bool) :=
  ∀ z b, f z = some b → ∃ t, (∀ j, z (key t j) = value t j) ∧ color t = b ∧
    ∀ u, (∀ j, z (key u j) = value u j) → u = t

lemma boxes_cover {f : Promise (Cube I)} {key : T → J → I} {value : T → J → Bool} {color : T → Bool}
    (h : UniqueTerms f key value color) : (boxes key value color).Covers (fun x y => f (gadget x y)) := by
  intro x y b e
  obtain ⟨t,r,c,u⟩ := h _ _ e
  refine ⟨(t,record key t y),r,rfl,c,?_⟩
  rintro ⟨s,a⟩ hs ha
  change a = record key s y at ha
  subst a
  have he := u s hs
  subst s
  rfl

lemma Upper.mono [Fintype I] {f : Promise (Cube I)} {n m : ℕ} (h : Upper f n) (e : n ≤ m) :
    Upper f m := by
  obtain ⟨⟨U,ft,k,b⟩,R,r,hR⟩ := h
  exact ⟨⟨U,ft,k.trans e,b⟩,R,r.trans e,hR⟩

/-- Two-address gadget: exactly four choices per literal. -/
theorem conjunctions [Fintype I] [Fintype T] [Fintype J] {f : Promise (Cube I)}
    {key : T → J → I} {value : T → J → Bool} {color : T → Bool} (h : UniqueTerms f key value color) :
    Upper f (Fintype.card T * 4^Fintype.card J) := by
  have e : Fintype.card (T × Transcript J) = Fintype.card T * 4^Fintype.card J := by
    simp [Transcript]
  have g := boxes_cover h
  obtain ⟨R,k,hR⟩ := Rectangles.completion g
  exact ⟨⟨T × Transcript J,inferInstance,e.le,boxes key value color,g⟩,R,k.trans e.le,hR⟩

end PartialComposition.Pattern
