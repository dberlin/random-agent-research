module

public import DepthLadder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace Multi.DepthLadder
open Finset Multi.ParityEdges

/-- Formula syntax for the application of the external leaf theorem.
    The index bounds the longest root-to-leaf path; it is not a gate count. -/
inductive Form (b : ℕ) : ℕ → Type where
  | const {d} (a : Bool) : Form b d
  | lit {d} (i : Fin b) (a : Bool) : Form b d
  | all {d k} (children : Fin k → Form b d) : Form b (d+1)
  | any {d k} (children : Fin k → Form b d) : Form b (d+1)

variable {b d w : ℕ}

def Form.eval (x : Cube b) : {d : ℕ} → Form b d → Prop
  | _, .const a => a = true
  | _, .lit i a => x i = a
  | _, .all fs => ∀ j, (fs j).eval x
  | _, .any fs => ∃ j, (fs j).eval x

def Form.nodes : {d : ℕ} → Form b d → ℕ
  | _, .const _ => 1
  | _, .lit _ _ => 1
  | _, .all fs => 1 + ∑ j, (fs j).nodes
  | _, .any fs => 1 + ∑ j, (fs j).nodes

private theorem price {k : ℕ} (kw : k ≤ w) (fs : Fin k → Form b d)
    (h : ∀ j, (fs j).nodes ≤ (w+1)^d) : 1 + ∑ j, (fs j).nodes ≤ (w+1)^(d+1) := by
  have cost : ∑ j, (fs j).nodes ≤ k*(w+1)^d := by
    simpa using sum_le_sum (s := univ) (fun j _ => h j)
  rw [pow_succ',Nat.add_mul,one_mul,Nat.add_comm (w * _)]
  exact Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) (cost.trans (Nat.mul_le_mul_right _ kw))

/-- A semantic bounded-fan-in presentation is sufficient: after duplicating
    all shared subcomputations even the number of *nodes* is bounded. -/
theorem Gate.unroll {F : Cube b → Prop} (h : Gate (switches b) w d F) :
    ∃ t : Form b d, t.nodes ≤ (w+1)^d ∧ ∀ x, t.eval x ↔ F x := by
  classical
  induction h with
  | const p =>
    exact ⟨.const (decide p),Nat.one_le_pow _ _ (by omega),fun _ => decide_eq_true_iff⟩
  | pos i => exact ⟨.lit i true,Nat.one_le_pow _ _ (by omega),fun _ => Iff.rfl⟩
  | neg i =>
    refine ⟨.lit i false,Nat.one_le_pow _ _ (by omega),fun x => ?_⟩
    simp [Form.eval,switches]
  | conj cap _ ih =>
    choose t ht eq using ih
    refine ⟨.all t,price cap t ht,fun x => ?_⟩
    exact forall_congr' fun i => eq i x
  | disj cap _ ih =>
    choose t ht eq using ih
    refine ⟨.any t,price cap t ht,fun x => ?_⟩
    exact exists_congr fun i => eq i x

end Multi.DepthLadder
