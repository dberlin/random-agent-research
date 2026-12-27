module

public import FormulaComposition.CountSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace FormulaComposition.Count

open Finset Function
open scoped Classical
noncomputable section

variable {k u : ℕ} {α : Type}

abbrev Tree (k u : ℕ) := Formula (Coord k u)
abbrev Hole (k u : ℕ) := Context (Coord k u)

def sub (t : Tree k u) : Piece k u := fun x _ => t.eval (flatten x)
def ctx (c : Hole k u) : Piece k u := fun x b => c.evalCtx (flatten x) b

def asPiece (t : Formula (Option (Coord k u))) : Piece k u :=
  fun x b => t.eval (fun a => a.elim b (flatten x))

def Can (n : ℕ) (P : Piece k u) := ∃ t : Formula (Option (Coord k u)), t.leaves ≤ n + 1 ∧ asPiece t = P

private def embed : Formula α → Formula (Option α)
  | .lit a b => .lit (some a) b
  | .const b => .const b
  | .and l r => .and (embed l) (embed r)
  | .or l r => .or (embed l) (embed r)

private theorem embed_leaf (t : Formula α) : (embed t).leaves = t.leaves := by
  induction t <;> simp_all [embed, Formula.leaves]

private theorem embed_eval (t : Formula α) (b : Bool) (x : α → Bool) :
    (embed t).eval (fun a => a.elim b x) = t.eval x := by
  induction t <;> simp_all [embed, Formula.eval]

private def code : Context α → Formula (Option α)
  | .hole => .lit none true
  | .andL c r => .and (code c) (embed r)
  | .andR l c => .and (embed l) (code c)
  | .orL c r => .or (code c) (embed r)
  | .orR l c => .or (embed l) (code c)

private theorem code_leaf (t : Context α) : (code t).leaves = t.leavesCtx + 1 := by
  induction t <;> simp_all [code, Formula.leaves, Context.leavesCtx, embed_leaf] <;> omega

private theorem code_eval (t : Context α) (b : Bool) (x : α → Bool) :
    (code t).eval (fun a => a.elim b x) = t.evalCtx x b := by
  induction t <;> simp_all [code, Formula.eval, Context.evalCtx, embed_eval]

theorem can_sub (t : Tree k u) : Can t.leaves (sub t) :=
  ⟨embed t, by rw [embed_leaf]; omega, funext fun x => funext fun b => embed_eval t b (flatten x)⟩

theorem can_ctx (t : Hole k u) : Can t.leavesCtx (ctx t) :=
  ⟨code t, (code_leaf t).le, funext fun x => funext fun b => code_eval t b (flatten x)⟩

def bind (f : Rule) (A B : Piece k u) : Piece k u := fun x _ => (f (A x)).getD (B x false)

def force : Rule := fun t => if t false then some true else if t true then none else some false

theorem bind_ctx (c : Hole k u) (t : Tree k u) : bind force (ctx c) (sub t) = sub (c.plug t) := by
  funext x b
  simp only [bind, force, ctx, sub, Context.eval_plug]
  rw [Context.monotone_context_decomp _ c (t.eval _)]
  by_cases h : c.evalCtx (flatten x) false <;> by_cases j : c.evalCtx (flatten x) true <;> simp [h, j]

def test (g : Bool) : Rule := fun t => if t false = g then none else some (t false)

theorem bind_gate (g : Bool) (a b : Tree k u) :
    bind (test g) (sub a) (sub b) = sub (.gate g a b) := by
  funext x z
  cases g <;> cases h : a.eval (flatten x) <;> simp [bind, test, sub, Formula.gate, Formula.eval, h]

theorem gate_swap (g : Bool) (a b : Tree k u) : sub (.gate g a b) = sub (.gate g b a) := by
  funext x z; cases g <;> simp [sub, Formula.gate, Formula.eval, Bool.and_comm, Bool.or_comm]

/-- A minimum subtree crossing the real size threshold. -/
theorem split_tree (t : Formula α) (r v : ℝ) (hv : 0 < v) (hr : v < r)
    (ht : r ≤ t.leaves * v) : ∃ (c : Context α) (g : Bool) (a b : Formula α),
      c.plug (.gate g a b) = t ∧ r ≤ (a.leaves + (b.leaves : ℝ)) * v ∧
      a.leaves * v < r ∧ b.leaves * v < r := by
  induction t with
  | const b => simp [Formula.leaves] at ht; linarith
  | lit a b => simp [Formula.leaves] at ht; linarith
  | and a b ha hb | or a b ha hb =>
    by_cases h : r ≤ a.leaves * v
    · obtain ⟨c, g, l, t, hc, hs⟩ := ha h
      subst a
      first | exact ⟨.andL c b, g, l, t, rfl, hs⟩
            | exact ⟨.orL c b, g, l, t, rfl, hs⟩
    by_cases j : r ≤ b.leaves * v
    · obtain ⟨c, g, l, t, hc, hs⟩ := hb j
      subst b
      first | exact ⟨.andR a c, g, l, t, rfl, hs⟩
            | exact ⟨.orR a c, g, l, t, rfl, hs⟩
    simp only [Formula.leaves, Nat.cast_add] at ht
    first | exact ⟨.hole, true, a, b, rfl, ht, lt_of_not_ge h, lt_of_not_ge j⟩
          | exact ⟨.hole, false, a, b, rfl, ht, lt_of_not_ge h, lt_of_not_ge j⟩

/-- Cutting just below the gate also charges exactly its complement. -/
theorem child_cut (c : Hole k u) (g : Bool) (a b : Tree k u) :
    ∃ e : Hole k u, e.leavesCtx = c.leavesCtx + b.leaves ∧
      e.plug a = c.plug (.gate g a b) := by
  induction c with
  | hole =>
    cases g
    · exact ⟨.orL .hole b, rfl, rfl⟩
    · exact ⟨.andL .hole b, rfl, rfl⟩
  | andL c r ih | andR r c ih | orL c r ih | orR r c ih =>
    obtain ⟨e, he, hp⟩ := ih
    first | exact ⟨.andL e r, by simp [Context.leavesCtx, he]; omega, congrArg (fun t => t.and r) hp⟩
          | exact ⟨.andR r e, by simp [Context.leavesCtx, he, Nat.add_assoc], congrArg (fun t => r.and t) hp⟩
          | exact ⟨.orL e r, by simp [Context.leavesCtx, he]; omega, congrArg (fun t => t.or r) hp⟩
          | exact ⟨.orR r e, by simp [Context.leavesCtx, he, Nat.add_assoc], congrArg (fun t => r.or t) hp⟩

end
end FormulaComposition.Count
