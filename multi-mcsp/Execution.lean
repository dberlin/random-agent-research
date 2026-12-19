module

public import Steps
public import VerifyProg

@[expose] public section
namespace Multi.Exec
open SignedRepair (Poly)

/-- Execute `length` once, then run `bit` at every address and emit its low
    Boolean answer. The output tape is represented newest cell first. -/
structure Writer where
  length : Expr
  bit : Expr

def Writer.write (w : Writer) (ρ : Env) (i : ℕ) (tape : List Bool) : List Bool × ℕ :=
  let (v,k) := w.bit.run (push (fun _ => i) ρ)
  (decide (v = 1) :: tape,k+1)

def Writer.run (w : Writer) (ρ : Env) : List Bool × ℕ :=
  let (n,k) := w.length.run ρ
  let (tape,t) := scan [] (w.write ρ) n
  (tape,k+t+1)

private theorem tape_correct (w : Writer) (ρ : Env) (n : ℕ) :
    (scan [] (w.write ρ) n).1.reverse =
      (List.range n).map (fun i => decide (w.bit.eval (push (fun _ => i) ρ) = 1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [scan,Writer.write,Expr.correct,ih,List.range_succ]

theorem Writer.correct (w : Writer) (ρ : Env) : (w.run ρ).1.reverse =
    (List.range (w.length.eval ρ)).map (fun i => decide (w.bit.eval (push (fun _ => i) ρ) = 1)) := by
  simp only [run,tape_correct,Expr.correct]

private theorem tape_cost (w : Writer) (ρ : Env) (n r : ℕ)
    (h : ∀ i, i < n → (w.bit.run (push (fun _ => i) ρ)).2 ≤ r) :
    (scan [] (w.write ρ) n).2 ≤ 1+n*(r+2) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have a := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have b := h n (Nat.lt_succ_self _)
    simp only [scan,Writer.write,Nat.succ_mul]; omega

theorem Writer.polynomial (w : Writer) :
    ∃ q, Poly q ∧ ∀ x ρ, Small ρ (x+1) → (w.run ρ).1.length ≤ q x ∧ (w.run ρ).2 ≤ q x := by
  have hp := Poly.arg.add (.const 1)
  obtain ⟨f,hf,F⟩ := w.length.polynomial hp
  obtain ⟨g,hg,G⟩ := w.bit.polynomial (hp.add hf)
  refine ⟨_,(hf.add (hf.mul (hg.add (.const 2)))).add (.const 2),fun x ρ h => ?_⟩
  obtain ⟨hv,ht⟩ := F x ρ h
  have bound := tape_cost w ρ (w.length.run ρ).1 (g x) fun i hi =>
    (G x (push (fun _ => i) ρ) ((h.mono (Nat.le_add_right ..)).push (fun _ => by omega))).2
  have hm := Nat.mul_le_mul_right (g x+2) hv
  constructor
  · rw [← List.length_reverse,Writer.correct,List.length_map,List.length_range,← Expr.correct]
    omega
  · simp only [run]; omega

noncomputable section
open scoped Classical

/-- The three zero-terminated unary fields give the number of data inputs
    (the guard is implicit), number of outputs, and gate budget. -/
def header (b m s : ℕ) := b + m + s + 3

def unaryBit (b m s i : ℕ) : Prop :=
  i < b ∨ (b < i ∧ i < b+m+1) ∨ (b+m+1 < i ∧ i < header b m s - 1)

/-- Address in the same array that the verifier reads on port 5. -/
def encodedBit {D : Type} [Fintype D] {b : ℕ} (idx : D ≃ Fin b) (out : List (Bits D))
    (s i : ℕ) : Prop :=
  unaryBit b out.length s i ∨
    (header b out.length s ≤ i ∧ verifyInput idx out s [] 5 (i - header b out.length s) = 1)

def encode {D : Type} [Fintype D] {b : ℕ} (idx : D ≃ Fin b) (out : List (Bits D))
    (s : ℕ) : List Bool :=
  (List.range (inputSize out s)).map fun i => decide (encodedBit idx out s i)

@[simp] theorem encode_length {D : Type} [Fintype D] {b : ℕ} (idx : D ≃ Fin b)
    (out : List (Bits D)) (s : ℕ) : (encode idx out s).length = inputSize out s := by
  simp [encode]

end
end Multi.Exec

namespace Multi
open Exec
open SignedRepair (Poly)

/-- One verifier program for all input widths, numbers of outputs and budgets.
    Input and certificate are three unary fields and indexed bit arrays. The
    clock depends on the instance size alone, not on the proposed certificate. -/
def InNP : Prop :=
  ∃ e : Expr, ∃ q, Poly q ∧ ∀ (D : Type) [Fintype D] {b : ℕ} (idx : D ≃ Fin b)
    (out : List (Bits D)) (s : ℕ), out ≠ [] →
    let z := inputSize out s
    (realizes out s ↔ ∃ l : List (Bits D), l.length ≤ s ∧
      (e.run (verifyInput idx out s l)).1 = 1) ∧
    ∀ l : List (Bits D), l.length ≤ s →
      l.length * rows D ≤ z^2 ∧ (e.run (verifyInput idx out s l)).1 = (verify out s l).toNat ∧
      (e.run (verifyInput idx out s l)).2 ≤ q z

theorem inNP : InNP := by
  obtain ⟨e,he⟩ := verifyProg
  obtain ⟨q,hq,H⟩ := e.polynomial Poly.arg
  refine ⟨e,q,hq,?_⟩
  intro D inst b idx out s ne z
  have hv (l : List (Bits D)) (hl : l.length ≤ s) :
      (e.run (verifyInput idx out s l)).1 = (verify out s l).toNat :=
    (e.correct _).trans (he D idx out s l ne hl)
  constructor
  · rw [verify_iff]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    rw [hv l hl]; simp
  · intro l hl
    refine ⟨?_,hv l hl,(H z _ (verifyInput_bound idx out s l ne hl)).2⟩
    have hr : rows D ≤ out.length * rows D := Nat.le_mul_of_pos_left _ (List.length_pos_iff.mpr ne)
    rw [sq]
    exact Nat.mul_le_mul (by unfold z inputSize; omega) (by unfold z inputSize; omega)

end Multi
