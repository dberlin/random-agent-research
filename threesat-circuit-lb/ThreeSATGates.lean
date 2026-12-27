module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Push

@[expose] public section

/-! The ten gates, with input and output complementation absorbed into the labels. -/
namespace ThreeSAT

inductive Gate where
  | lin (bit : Bool)
  | mul (left right bit : Bool)
  deriving DecidableEq

namespace Gate

def run : Gate → Bool → Bool → Bool
  | lin c, x, y => (x ^^ y) ^^ c
  | mul a b c, x, y => ((x ^^ a) && (y ^^ b)) ^^ c

def wt : Gate → ℕ
  | lin _ => 2
  | mul .. => 1

def nl : Gate → ℕ
  | lin _ => 0
  | mul .. => 1

theorem cost (g : Gate) : 0 < g.wt ∧ g.wt + g.nl = 2 := by cases g <;> decide +revert

def flip : Gate → Gate
  | lin c => lin c
  | mul a b c => mul b a c

@[simp] theorem flip_run (g : Gate) (x y : Bool) : g.flip.run x y = g.run y x := by
  cases g <;> simp only [flip, run, Bool.xor_comm y x, Bool.and_comm (y ^^ _) (x ^^ _)]

@[simp] theorem flip_wt (g : Gate) : g.flip.wt = g.wt := by cases g <;> rfl
@[simp] theorem flip_flip (g : Gate) : g.flip.flip = g := by cases g <;> rfl

@[simp] theorem kill (a b c y : Bool) : (mul a b c).run a y = c := by
  cases a <;> cases c <;> rfl

@[simp] theorem kill_right (a b c x : Bool) : (mul a b c).run x b = c := by
  rw [← flip_run]; exact kill b a c x

@[simp] theorem fire (a b c : Bool) : (mul a b c).run (!a) (!b) = !c := by
  cases a <;> cases b <;> cases c <;> rfl

def absorb (p q : Bool) : Gate → Gate
  | lin c => lin ((p ^^ q) ^^ c)
  | mul a b c => mul (p ^^ a) (q ^^ b) c

theorem absorb_run (p q : Bool) (g : Gate) (x y : Bool) :
    (absorb p q g).run x y = g.run (x ^^ p) (y ^^ q) := by
  cases g with
  | lin c => revert p q c x y; decide
  | mul a b c => simp only [absorb, run, Bool.xor_assoc]

@[simp] theorem absorb_wt (p q : Bool) (g : Gate) : (absorb p q g).wt = g.wt := by
  cases g <;> rfl

@[simp] theorem absorb_nl (p q : Bool) (g : Gate) : (absorb p q g).nl = g.nl := by
  cases g <;> rfl

/-- Cost of a truth table after deletion of unary and constant operations. -/
def price (f : Bool → Bool → Bool) : ℕ :=
  if (∀ x, f x false = f x true) ∨ (∀ y, f false y = f true y) then 0
  else if f false false = f true true ∧ f false true = f true false then 2 else 1

/-- M2, including all orientations by `flip`. -/
theorem nested_price (g h : Gate) : price (fun x u => h.run x (g.run x u)) ≤ h.wt := by
  cases g with
  | lin a => cases h with
    | lin b => revert a b; decide
    | mul b c d => revert a b c d; decide
  | mul a b c => cases h with
    | lin d => revert a b c d; decide
    | mul d e f => revert a b c d e f; decide

/-- M3: the composite is a unary function of the common input. -/
theorem opposite (a b c d e x u v : Bool) :
    (mul (!a) d e).run x ((mul a b c).run x u) =
      (mul (!a) d e).run x ((mul a b c).run x v) := by
  by_cases h : x = a
  · simp [h]
  · have t : x = !a := by cases x <;> cases a <;> simp_all
    simp [t]

/-- Case 5a, all 64 polarities. The right side gives the actual replacement gate. -/
theorem mux (a b c d e f x u : Bool) :
    (mul (!c) (!e) f).run ((mul a b c).run x (!b)) ((mul (!a) d e).run x u) =
      (mul (!a) (!d) f).run x u := by
  revert a b c d e f x u; decide

/-- A nonconstant Boolean unary operation is just a polarity change. -/
theorem unary (p : Bool → Bool) :
    (∀ x, p x = p false) ∨ (∀ x, p x = (x ^^ p false)) := by
  cases h : p false <;> cases k : p true
  · left; intro x; cases x <;> simp [h, k]
  · right; intro x; cases x <;> simp [h, k]
  · right; intro x; cases x <;> simp [h, k]
  · left; intro x; cases x <;> simp [h, k]

end Gate
end ThreeSAT
