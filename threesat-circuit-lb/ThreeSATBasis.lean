module

public import ThreeSATGates

@[expose] public section

namespace ThreeSAT.Gate

/-- The four entries are ordered 00, 01, 10, 11. -/
def table (a b c d x y : Bool) := if x then (if y then d else c) else (if y then b else a)

/-- Explicitly checked on all 16 binary truth tables, not an assumption on input
circuits. Cases of zero price are exactly the functions of at most one port. -/
theorem classify (f : Bool → Bool → Bool) :
    (price f = 0 ∧ ((∀ x y, f x y = f x false) ∨ ∀ x y, f x y = f false y)) ∨
    (∃ g : Gate, price f = g.wt ∧ f = g.run) := by
  have all : ∀ a b c d, let t := table a b c d;
    (price t = 0 ∧ ((∀ x y, t x y = t x false) ∨ ∀ x y, t x y = t false y)) ∨
    (∃ e, price t = 2 ∧ ∀ x y, t x y = (lin e).run x y) ∨
    (∃ e u v, price t = 1 ∧ ∀ x y, t x y = (mul e u v).run x y) := by decide
  have e : f = table (f false false) (f false true) (f true false) (f true true) := by
    funext x y; cases x <;> cases y <;> rfl
  rw [e]
  rcases all (f false false) (f false true) (f true false) (f true true) with h | ⟨p, k, h⟩ | ⟨p,q,r,k,h⟩
  · exact .inl h
  · exact .inr ⟨.lin p, k, funext fun x => funext (h x)⟩
  · exact .inr ⟨.mul p q r, k, funext fun x => funext (h x)⟩

theorem price_run (g : Gate) : price g.run = g.wt := by cases g <;> decide +revert

theorem run_injective : Function.Injective run := by
  intro g h e
  have t : ∀ x y, g.run x y = h.run x y := fun x y => congrFun (congrFun e x) y
  clear e
  cases g <;> cases h <;> revert t <;> decide +revert

/-- The replacement in 5a is genuinely nonlinear for each of the 64 choices. -/
theorem mux_price (a b c d e f : Bool) :
    price (fun x u => (mul (!c) (!e) f).run ((mul a b c).run x (!b))
      ((mul (!a) d e).run x u)) = 1 := by
  simp only [mux]
  exact price_run (.mul (!a) (!d) f)

end ThreeSAT.Gate
