module

public import Cascade
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace MonoidRestrictions.Width

variable {I X : Type}

/-- One input address and one next-state table per active vertex. -/
structure Level (I X : Type) where
  addr : Fin 4 → I
  next : Fin 4 → X → State

abbrev Read (I X : Type) := I × (X → Cascade)

def advance (s : Scratch) : State → State
  | .inl i => s i
  | .inr b => .inr b

def table (l : Level I X) (x : I → X) : Scratch := fun i => l.next i (x (l.addr i))

def execute (x : I → X) : List (Level I X) → State → State
  | [], y => y
  | l :: ls, y => execute x ls (advance (table l x) y)

def product (x : I → X) (w : List (Read I X)) : Cascade :=
  (w.map fun r => r.2 (x r.1)).prod

def put (i : Fin 4) (y : State) : Cascade where
  act c := (fun j => if j = i then y else c.1 j, c.2)
  patch j := by
    by_cases h : j = i
    · exact Or.inr ⟨y, fun _ => ite_eq_left h⟩
    · exact Or.inl fun _ => ite_eq_right h
  sinks _ _ := rfl

def useTable : Cascade where
  act c := (c.1, advance c.1 c.2)
  patch _ := Or.inl fun _ => rfl
  sinks _ _ := rfl

def load (l : Level I X) (i : Fin 4) : Read I X :=
  (l.addr i, fun a => put i (l.next i a))

/-- Fold the fixed transition into the last read, not a fifth address. -/
def block (l : Level I X) : List (Read I X) :=
  [load l 0, load l 1, load l 2, (l.addr 3, fun a => put 3 (l.next 3 a) * useTable)]

def compile (ls : List (Level I X)) := ls.flatMap block

private theorem loaded (l : Level I X) (x : I → X) (s : Scratch) (y : State) :
    (product x (block l)).act (s,y) = (table l x, advance (table l x) y) := by
  let c := (put 3 (table l x 3)).act ((put 2 (table l x 2)).act
    ((put 1 (table l x 1)).act ((put 0 (table l x 0)).act (s,y))))
  have eq : c.1 = table l x := by funext i; fin_cases i <;> rfl
  change (c.1, advance c.1 y) = _
  rw [eq]

/-- All start states and all initial scratch contents, including the empty
    program, repeated addresses and either external absorbing answer. -/
theorem simulation (ls : List (Level I X)) :
    (compile ls).length = 4 * ls.length ∧
    ∀ (x : I → X) (s : Scratch) (y : State),
      ((product x (compile ls)).act (s,y)).2 = execute x ls y := by
  induction ls with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | cons l ls ih =>
    have step : compile (l :: ls) = block l ++ compile ls := rfl
    rw [step, List.length_append, ih.1, List.length_cons, Nat.mul_succ]
    refine ⟨Nat.add_comm _ _, ?_⟩
    intro x s y
    have append : product x (block l ++ compile ls) = product x (block l) * product x (compile ls) := by
      rw [product, List.map_append, List.prod_append]; rfl
    rw [append, Cascade.act_mul, loaded, ih.2, execute]

end MonoidRestrictions.Width
