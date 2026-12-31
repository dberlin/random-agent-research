module

public import BranchPorts

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Branch
open Exec Classical

private def mem (z : Prefix) (a : Fin z.atoms) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, 0 => if h : t < z.size then if z.contains ⟨t,h⟩ a then 1 else 0 else 0
  | t+1, j+1 => mem z a t j

private lemma read_mem {z : Prefix} {a : Fin z.atoms} {j : Fin z.size} {t : ℕ} (h : j.val < t) :
    mem z a t (t-1-j.val) = if z.contains j a then 1 else 0 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : j.val = t
    · subst t
      rw [show j.val+1-1-j.val = 0 by omega,mem,dite_eq_left j.isLt]
    rw [show t+1-1-j.val = (t-1-j.val)+1 by omega,mem]
    exact ih (by omega)

variable {X : Type} {ρ : X → Env} {f : X → Prefix} {k : ℕ}
  {i : ∀ x, Fin (f x).size} {a : ∀ x, Fin (f x).atoms}

private lemma next (h : View ρ f k) (hi : N ρ (fun x => (i x).val))
    (ha : N ρ (fun x => (a x).val))
    (prev : ∀ j : ∀ y : Σ x, Fin (f x).size, Fin (f y.1).size,
      N (ext ρ (fun x => (f x).size)) (fun y => (j y).val) →
      P (ext ρ (fun x => (f x).size)) (fun y => (j y).val < (i y.1).val ∧ (f y.1).contains (j y) (a y.1))) :
    P ρ (fun x => (f x).contains (i x) (a x)) := by
  let u := fun x => (f x).size
  have test := prev (fun y => y.2) (N.idx ρ u)
  have edge := parent (X:=Σ x, Fin (u x)) (f:=fun y => f y.1)
    (i:=fun y => i y.1) (j:=fun y => y.2) (liftView h u) (hi.up u) (N.idx ρ u)
  have more := (size h).ex (fun x j => (j.val < (i x).val ∧ (f x).contains j (a x)) ∧
    (f x).parent (i x) j) (test.and edge)
  refine ((hi.eq ha).or more).congr fun x => ?_
  rw [(f x).expand]
  exact or_congr_right (exists_congr fun _ => by tauto)

/-- This is an actual `Expr.tab`, not an input port for the support
    matrix. Compute a column from the two direct parents of each gate. -/
lemma contains (h : View ρ f k) (hi : N ρ (fun x => (i x).val))
    (ha : N ρ (fun x => (a x).val)) : P ρ (fun x => (f x).contains (i x) (a x)) := by
  let u := fun x => (f x).size
  let prev := fun x => mem (f x) (a x)
  let Γ := stepEnv ρ prev u
  have hv : View Γ (fun y => f y.1) (k+2) := by
    intro y j
    rw [show k+2+j = (k+j+1)+1 by omega]
    exact h y.1 j
  have ix : N Γ (fun y => y.2.val) := N.read 0 (N.const 0)
  have ax : N Γ (fun y => (a y.1).val) :=
    ((ha.pull (fun y : Σ x, Fin (u x) => y.1)).push (fun y => prev y.1 y.2.val)).push (fun y _ => y.2.val)
  have body : P Γ (fun y => (f y.1).contains y.2 (a y.1)) := by
    apply next (X:=Σ x, Fin (u x)) (f:=fun y => f y.1) (i:=fun y => y.2) (a:=fun y => a y.1) hv ix ax
    intro j hj
    let r := fun y : Σ x, Fin (u x) => u y.1
    have t := ix.up r
    have read := N.read 2 ((t.sub (N.const 1)).sub hj)
    refine ((hj.lt t).and (read.eq (N.const 1))).congr fun y => ?_
    change ((j y).val < y.1.2.val ∧ mem (f y.1.1) (a y.1.1) y.1.2.val
      (y.1.2.val-1-(j y).val) = 1) ↔ _
    by_cases e : (j y).val < y.1.2.val
    · rw [read_mem e]; simp
    simp [e]
  have loop := (size h).tab (N.const 1) (((size h).sub (N.const 1)).sub hi) prev
    (fun _ _ => rfl) (fun _ _ _ => rfl) (by
      intro x t
      change mem (f x) (a x) (t.val+1) 0 ≤ 1
      rw [mem,dite_eq_left t.isLt]; split <;> decide)
    (N.congr body (by
      intro y
      change _ = mem (f y.1) (a y.1) (y.2.val+1) 0
      rw [mem,dite_eq_left y.2.isLt]))
  exact loop.congr fun x => read_mem (i x).isLt

end Multi.UnorderedGap.Branch
