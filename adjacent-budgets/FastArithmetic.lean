module
public import FastTools
public import NumericOps

@[expose] public section
namespace Adjacent.StackCode
open Machine Printable

/-- An interpretation of numeric registers by word programs. Only the
registers actually mentioned by the fixed expression are evaluated. -/
def Registers (ρ : Frames → Env) := ∀ i : ℕ, NatFn (fun r => (ρ r)[i]?.getD 0)

namespace Registers
variable {ρ : Frames → Env} {x : Frames → ℕ}

theorem nil : Registers (fun _ => []) := by
  intro i; simp only [List.getElem?_nil,Option.getD_none]; exact NatFn.const 0

theorem cons (h : Registers ρ) (hx : NatFn x) : Registers (fun r => x r :: ρ r) := by
  rintro (_|i)
  · exact hx
  · exact h i

def lift (ρ : Frames → Env) (r : Frames) := (r[0]?.getD []).length :: ρ r.tail

theorem under (h : Registers ρ) : Registers (lift ρ) :=
  cons (ρ := fun r => ρ r.tail) (fun i => NatFn.weaken (h i)) (NatFn.length (Fast.get 0))

@[simp] theorem push (ρ : Frames → Env) (i : ℕ) (r : Frames) :
    lift ρ (unary i :: r) = i :: ρ r := by simp [lift,unary]
end Registers

private theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate
private theorem unary_zero (n : ℕ) : unary n = [] ↔ n = 0 := by simp [unary]

private theorem bounded_iteration {b m a : Frames → ℕ} {f : Frames → ℕ}
    (hb : NatFn b) (hm : NatFn m) (ha : NatFn a) (hf : NatFn f) :
    NatFn (fun r => (fun x => min (m r) (f (unary x :: r)))^[b r] (a r)) := by
  let body := fun r => unary (min (m r.tail) (f r))
  have fast : Fast body := NatFn.min (NatFn.weaken hm) hf
  have eq (r : Frames) (i : ℕ) :
      (fun w => body (w :: r))^[i] (unary (a r)) =
      unary ((fun x => min (m r) (f (unary x :: r)))^[i] (a r)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']; rfl
  obtain ⟨e,he⟩ := NatFn.bound (NatFn.add ha hm)
  have bound : ∀ r i, i ≤ (unary (b r)).length →
      ((fun w => body (w :: r))^[i] (unary (a r))).length ≤ clock e (store r).length := by
    intro r i _
    rw [eq,unary_length]
    apply le_trans _ (he r)
    cases i with
    | zero => exact Nat.le_add_right ..
    | succ i => rw [Function.iterate_succ_apply']; exact (min_le_left ..).trans (Nat.le_add_left ..)
  have run := Fast.loop hb ha fast ⟨e,bound⟩
  simp_rw [eq,unary_length] at run
  exact run

theorem numeric {a} (h : Numeric a) {ρ} (hr : Registers ρ) : NatFn (fun r => a (ρ r)) := by
  induction h generalizing ρ with
  | const n => exact NatFn.const n
  | get i => exact hr i
  | add _ _ a b => exact NatFn.add (a hr) (b hr)
  | sub _ _ a b => exact NatFn.sub (a hr) (b hr)
  | mul _ _ a b => exact NatFn.mul (a hr) (b hr)
  | branch _ _ _ a b c =>
    simpa only [NatFn,unary_zero,apply_ite unary] using Fast.empty (a hr) (b hr) (c hr)
  | sum _ _ b f => simpa only [Registers.push] using NatFn.sum (b hr) (f hr.under)
  | loop _ _ _ _ b m a f =>
    simpa only [Registers.push] using bounded_iteration (b hr) (m hr) (a hr) (f hr.under)
  | bind _ _ a f => exact f (hr.cons (a hr))

theorem printer {a} (h : Prints a) {ρ} (hr : Registers ρ) : Fast (fun r => a (ρ r)) := by
  induction h generalizing ρ with
  | const w => exact Fast.const w
  | append _ _ a b => exact Fast.append (a hr) (b hr)
  | branch h _ _ b c =>
    simpa only [unary_zero] using Fast.empty (numeric h hr) (b hr) (c hr)
  | emit h _ f =>
    simpa only [unary_length,Registers.push] using Fast.emit (numeric h hr) (f hr.under)
  | bind h _ f => exact f (hr.cons (numeric h hr))

namespace NatFn
variable {a b : Frames → ℕ}

private theorem lift₁ (ha : NatFn a) (f : ℕ → ℕ)
    (h : Numeric (fun r => f (r[0]?.getD 0))) : NatFn (fun r => f (a r)) :=
  numeric h (Registers.nil.cons ha)

private theorem lift₂ (ha : NatFn a) (hb : NatFn b) (f : ℕ → ℕ → ℕ)
    (h : Numeric (fun r => f (r[0]?.getD 0) (r[1]?.getD 0))) :
    NatFn (fun r => f (a r) (b r)) := numeric h ((Registers.nil.cons hb).cons ha)

theorem div (ha : NatFn a) (hb : NatFn b) : NatFn (fun r => a r / b r) :=
  lift₂ ha hb (· / ·) (.div (.get 0) (.get 1))
theorem mod (ha : NatFn a) (hb : NatFn b) : NatFn (fun r => a r % b r) :=
  lift₂ ha hb (· % ·) (.mod (.get 0) (.get 1))
theorem pair (ha : NatFn a) (hb : NatFn b) : NatFn (fun r => Nat.pair (a r) (b r)) :=
  lift₂ ha hb Nat.pair (.pair (.get 0) (.get 1))
theorem unpair₁ (ha : NatFn a) : NatFn (fun r => (a r).unpair.1) :=
  lift₁ ha (fun i => i.unpair.1) (.unpair₁ (.get 0))
theorem unpair₂ (ha : NatFn a) : NatFn (fun r => (a r).unpair.2) :=
  lift₁ ha (fun i => i.unpair.2) (.unpair₂ (.get 0))
theorem entry (ha : NatFn a) (hb : NatFn b) : NatFn (fun r => Machine.entry (a r) (b r)) :=
  lift₂ ha hb Machine.entry (.entry (.get 0) (.get 1))
theorem testBit (ha : NatFn a) (hb : NatFn b) :
    NatFn (fun r => ((a r).testBit (b r)).toNat) :=
  lift₂ ha hb (fun i j => (i.testBit j).toNat) (.testBit (.get 0) (.get 1))
theorem clog (ha : NatFn a) : NatFn (fun r => Nat.clog 2 (a r)) :=
  lift₁ ha (Nat.clog 2) (.clog (.get 0))
end NatFn

#print axioms numeric
#print axioms printer
#print axioms NatFn.entry
#print axioms NatFn.clog
end Adjacent.StackCode
