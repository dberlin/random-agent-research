module

public import CubeDegree
public import Mathlib.Order.Preorder.Finite

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.FalseSide
open Finset
open scoped Classical
variable {I : Type} {f R : Cube I → Prop} {d : ℕ}

/-- Existence of a deterministic decision tree, with at most the given
    number of queries on every branch consistent with the restriction. -/
inductive Tree (f : Cube I → Prop) : (Cube I → Prop) → ℕ → Prop where
  | stop {R : Cube I → Prop} {d : ℕ} (b : Bool) (h : ∀ x, R x → (f x ↔ b = true)) : Tree f R d
  | read {R : Cube I → Prop} {d : ℕ} (i : I) (h : ∀ b, Tree f (fun x => R x ∧ x i = b) d) :
      Tree f R (d+1)

lemma Tree.widen (h : Tree f R d) {S : Cube I → Prop} {e : ℕ}
    (hs : ∀ x, S x → R x) (he : d ≤ e) : Tree f S e := by
  induction h generalizing S e with
  | stop b t => exact .stop b fun x hx => t x (hs x hx)
  | read i _ ih =>
    cases e with
    | zero => omega
    | succ m => exact .read i fun b => ih b (fun x hx => ⟨hs x hx.1,hx.2⟩) (by omega)

lemma Tree.batch (s : Finset I)
    (h : ∀ a : Cube I, Tree f (fun x => R x ∧ ∀ i ∈ s, x i = a i) d) :
    Tree f R (d+s.card) := by
  induction s using Finset.induction_on generalizing R with
  | empty =>
    rw [card_empty,Nat.add_zero]
    exact (h (fun _ => false)).widen (fun _ hx => ⟨hx,by simp⟩) le_rfl
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,← Nat.add_assoc]
    apply Tree.read i
    intro b
    refine ih (R:=fun x => R x ∧ x i = b) fun a => ?_
    apply (h (Function.update a i b)).widen _ le_rfl
    rintro x ⟨⟨hx,xi⟩,xs⟩
    refine ⟨hx,fun j hj => ?_⟩
    rcases mem_insert.mp hj with e|e
    · subst j; rw [Function.update_self,xi]
    · rw [Function.update_of_ne (show j ≠ i from fun t => hi (t ▸ e))]
      exact xs j e

lemma Tree.polynomial (h : Tree f R d) : ∃ p, Deg (ordinary I).coord d p ∧
    ∀ x, R x → p x = if f x then (1:ℝ) else 0 := by
  induction h with
  | stop b t =>
    refine ⟨fun _ => if b then 1 else 0,Deg.constant _,fun x hx => ?_⟩
    rw [t x hx]
    cases b <;> simp
  | read i _ ih =>
    obtain ⟨p,hp,ep⟩ := ih true
    obtain ⟨q,hq,eq⟩ := ih false
    have h₁ := ((Deg.constant 1).add (Deg.var (x:=(ordinary I).coord) i)).div 2
    have h₀ := ((Deg.constant 1).sub (Deg.var (x:=(ordinary I).coord) i)).div 2
    refine ⟨_,(hp.mul h₁).add (hq.mul h₀),fun x hx => ?_⟩
    cases e : x i
    · simp only [ordinary,Bits.coord,bit,id_eq,e,sgn,Bool.false_eq_true,ite_false,eq x ⟨hx,e⟩]
      ring
    · simp only [ordinary,Bits.coord,bit,id_eq,e,sgn,ite_true,ep x ⟨hx,e⟩]
      ring

end PartialComposition.Pattern.FalseSide
