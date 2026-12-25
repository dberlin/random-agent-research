module
public import ThreeTrace
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Image

@[expose] public section
namespace ThreePoint.Four
open Finset
open scoped Classical
noncomputable section

abbrev Row := Fin 4
abbrev Rows (I : Type) := Row → Point I
abbrev Tag := Bool × Bool × Bool
variable {I : Type}

def norm (v : Row → Bool) : Tag := (v 1 ^^ v 0, v 2 ^^ v 0, v 3 ^^ v 0)
def zero : Tag := (false, false, false)
def bit (t : Tag) (j : Row) : Bool :=
  if j = 0 then false else if j = 1 then t.1 else if j = 2 then t.2.1 else t.2.2

def tag (X : Rows I) (f : Wire I) : Tag := norm fun j => f (X j)
def oddTag (t : Tag) : Bool := t.1 ^^ t.2.1 ^^ t.2.2

def indicator (X : Rows I) : Wire I := fun u => decide (∃ j, X j = u)

def spanCols [Fintype I] (X : Rows I) : Finset I :=
  univ.filter fun i => tag X (input i) ≠ zero

def types (X : Rows I) (L : List (Gate I)) : Finset Tag :=
  univ.filter fun t => t ≠ zero ∧ ∃ f, Avail L f ∧ tag X f = t

def fee (T : Finset Tag) : ℕ := min 4 (max (T.filter fun t => oddTag t).card (T.card - 2))

def price [Fintype I] (X : Rows I) : ℕ :=
  Fintype.card I + (spanCols X).card + fee (types X []) - 5

def varying (X : Rows I) (L : List (Gate I)) : ℕ :=
  (L.filter fun g => decide (tag X g.val ≠ zero)).length

/-- The only signal type distinguishing the endpoints is the indicated primary. -/
def Alone (T : Finset Tag) (t : Tag) (a b : Row) : Prop :=
  bit t a ≠ bit t b ∧ ∀ u ∈ T, u ≠ t → bit u a = bit u b

def FourRows (a b c d : Row) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Paired (T : Finset Tag) (a b c d : Row) : Prop :=
  ∃ u ∈ T, bit u a = bit u b ∧ bit u c = bit u d ∧ bit u a ≠ bit u c

def Double (T : Finset Tag) (t : Tag) : Prop :=
  ∃ a b c d, FourRows a b c d ∧ Alone T t a b ∧ Alone T t c d

def Discount (T : Finset Tag) (t : Tag) : Prop :=
  Double T t ∨ ∃ a b c d, FourRows a b c d ∧ Alone T t a b ∧ Paired T a b c d

#check price
#print axioms price
end
end ThreePoint.Four
