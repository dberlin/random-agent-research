module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace CutSeparators
abbrev Point := ℝ × ℝ
structure Aff where
  a : ℝ
  b : ℝ
  c : ℝ

def Aff.eval (f : Aff) (q : Point) : ℝ := f.a*q.1 + f.b*q.2 + f.c
instance : Zero Aff := ⟨⟨0,0,0⟩⟩
instance : Add Aff := ⟨fun f g => ⟨f.a+g.a,f.b+g.b,f.c+g.c⟩⟩
instance : Sub Aff := ⟨fun f g => ⟨f.a-g.a,f.b-g.b,f.c-g.c⟩⟩
@[simp] theorem Aff.eval_zero (p : Point) : (0 : Aff).eval p = 0 := by
  change 0*p.1+0*p.2+0 = (0:ℝ); ring
@[simp] theorem Aff.eval_add (f g : Aff) (p : Point) : (f+g).eval p = f.eval p + g.eval p := by
  change (f.a+g.a)*p.1+(f.b+g.b)*p.2+(f.c+g.c) = _; unfold Aff.eval; ring
@[simp] theorem Aff.eval_sub (f g : Aff) (p : Point) : (f-g).eval p = f.eval p - g.eval p := by
  change (f.a-g.a)*p.1+(f.b-g.b)*p.2+(f.c-g.c) = _; unfold Aff.eval; ring

inductive Expr where
  | leaf : Aff → Expr
  | plus : Expr → Expr → Expr
  | min : Expr → Expr → Expr

namespace Expr
def pick : Expr → Point → Aff
  | leaf a, _ => a
  | plus l r, p => l.pick p + r.pick p
  | min l r, p => if (l.pick p).eval p ≤ (r.pick p).eval p then l.pick p else r.pick p

def depth : Expr → ℕ
  | leaf _ => 0
  | plus l r => max l.depth r.depth
  | min l r => max l.depth r.depth + 1

def count : Expr → ℕ
  | leaf _ => 0
  | plus l r => l.count + r.count
  | min l r => l.count + r.count + 1
end Expr
end CutSeparators
