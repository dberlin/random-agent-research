module
public import CounterMachine
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

/-! Simulation of a counter machine by a one-work-tape machine. Cell `y` of
the work tape holds digit `y` of every register (least significant first)
and a flag marking cell zero. One step of the counter machine is simulated
by a sweep computing the tests, a return, a sweep applying the operations
with ripple carries, and a return. -/

@[expose] public section
namespace QuantumSpaceGap
open WorkMachine CappedInstrument

inductive Phase where
  | scan
  | back1
  | app
  | back2
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.scan, .back1, .app, .back2}, by intro x; cases x <;> simp⟩

abbrev WCell (ι : Type) := Option (Bool × (ι → Bool))

abbrev St (P : Type) (ι : Type) := Option (Phase × P × Tests ι × (ι → Bool))

variable {α P : Type} {ι : Type}

def acc0 : Tests ι := (fun _ => true, fun _ _ => .eq)

def nc : ι → Bool := fun _ => false

def accStep (a : Tests ι) (b : ι → Bool) : Tests ι :=
  (fun i => a.1 i && !b i, fun i j => if b i = b j then a.2 i j else if b j then .lt else .gt)

def opA (o : Op ι) (b : ι → Bool) (i : ι) : Bool :=
  match o with
  | .keep => b i
  | .zero => false
  | .inc => b i
  | .dec => b i
  | .copy j => b j
  | .add _ => b i

def opB (o : Op ι) (z : Bool) (b : ι → Bool) : Bool :=
  match o with
  | .dec => !z
  | .add j => b j
  | _ => false

def opC (o : Op ι) : Bool :=
  match o with
  | .inc => true
  | _ => false

def opDrop (o : Op ι) (z : Bool) : Bool :=
  match o with
  | .dec => !z
  | _ => false

def nextSt : Ctl P → Ctl (St P ι)
  | .run p => .run (some (.scan, p, acc0, nc))
  | .accept => .accept
  | .reject => .reject

namespace CM
variable (M : CM α P ι)

def newCarry (p : P) (s : Cell α) (t : Tests ι) (c b : ι → Bool) : ι → Bool :=
  fun i => maj (opA ((M.δ p s t).ops i) b i) (opB ((M.δ p s t).ops i) (t.1 i) b) (c i)

def newBits (p : P) (s : Cell α) (t : Tests ι) (c b : ι → Bool) : ι → Bool :=
  fun i => xor3 (opA ((M.δ p s t).ops i) b i) (opB ((M.δ p s t).ops i) (t.1 i) b) (c i)

def extBits (p : P) (s : Cell α) (t : Tests ι) (c : ι → Bool) : ι → Bool :=
  fun i => c i && !opDrop ((M.δ p s t).ops i) (t.1 i)

open Classical in
/-- The simulating machine. -/
noncomputable def compile : TM α (St P ι) (WCell ι) where
  start := none
  blank := none
  δ := fun q s x =>
    match q with
    | none => ⟨.run (some (.scan, M.start, acc0, nc)), some (true, nc), .stay, .stay⟩
    | some (.scan, p, a, _) =>
      match x with
      | some (f, b) => ⟨.run (some (.scan, p, accStep a b, nc)), some (f, b), .stay, .right⟩
      | none => ⟨.run (some (.back1, p, a, nc)), none, .stay, .left⟩
    | some (.back1, p, t, _) =>
      match x with
      | some (true, b) =>
        ⟨.run (some (.app, p, t, fun i => opC ((M.δ p s t).ops i))), some (true, b), .stay, .stay⟩
      | some (false, b) => ⟨.run (some (.back1, p, t, nc)), some (false, b), .stay, .left⟩
      | none => ⟨.reject, none, .stay, .stay⟩
    | some (.app, p, t, c) =>
      match x with
      | some (f, b) =>
        ⟨.run (some (.app, p, t, M.newCarry p s t c b)), some (f, M.newBits p s t c b), .stay, .right⟩
      | none =>
        ⟨.run (some (if ∃ i, M.extBits p s t c i = true then (.app, p, t, nc) else (.back2, p, t, nc))),
          if ∃ i, M.extBits p s t c i = true then some (false, M.extBits p s t c) else none,
          .stay, if ∃ i, M.extBits p s t c i = true then .right else .left⟩
    | some (.back2, p, t, _) =>
      match x with
      | some (true, b) => ⟨nextSt (M.δ p s t).next, some (true, b), (M.δ p s t).input, .stay⟩
      | some (false, b) => ⟨.run (some (.back2, p, t, nc)), some (false, b), .stay, .left⟩
      | none => ⟨.reject, none, .stay, .stay⟩
  leftMarker := by
    intro q x
    rcases q with _ | ⟨ph, p, t, c⟩
    · intro h
      cases h
    · cases ph <;> rcases x with _ | ⟨_ | _, b⟩ <;> first
        | exact M.leftMarker p t
        | (intro h; cases h)
  rightMarker := by
    intro q x
    rcases q with _ | ⟨ph, p, t, c⟩
    · intro h
      cases h
    · cases ph <;> rcases x with _ | ⟨_ | _, b⟩ <;> first
        | exact M.rightMarker p t
        | (intro h; cases h)

end CM
end QuantumSpaceGap
