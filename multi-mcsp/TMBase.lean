module

public import Steps

@[expose] public section
namespace Multi.TM
open SignedRepair

abbrev Bits := List Bool
abbrev Store := List Bits

/-- A transition reads the current and next cell on each track. -/
structure Sweep (Q A : Type) where
  start : Q
  blank : A
  bit : Bool → A
  halt : Q → Bool
  accept : Q → A → Bool
  output : A → Option Bool
  next : Q → A → Bool → Q
  cell : Q → A → Bool → Option A → A → A → A

namespace Sweep
variable {Q A : Type} (M : Sweep Q A)

abbrev Row (A : Type) := ℕ → A

def initial (x : Bits) : Row A := fun i => (x[i]?.map M.bit).getD M.blank

def step (q : Q) (u : Row A) (b : Bool) : Row A :=
  fun i => M.cell q (u 0) b (if i = 0 then none else some (u (i-1))) (u i) (u (i+1))

def Quiet : Prop := ∀ q h b, M.cell q h b (some M.blank) M.blank M.blank = M.blank

inductive Finishes (M : Sweep Q A) : Q → Row A → ℕ → Q → Row A → Prop where
  | stop {q u} : M.halt q = true → Finishes M q u 0 q u
  | more {q u b n r v} : M.halt q = false →
      Finishes M (M.next q (u 0) b) (M.step q u b) n r v → Finishes M q u (n+1) r v

def Deterministic : Prop :=
  (∀ q h b, M.next q h b = M.next q h false) ∧
  ∀ q h b l a r, M.cell q h b l a r = M.cell q h false l a r

end Sweep

/-- A semi-infinite tape with a finite control, one read/write and one unit move. -/
structure OneTape (Q A : Type) where
  start : Q
  blank : A
  bit : Bool → A
  accept : Q → Bool
  output : A → Option Bool
  move : Q → A → Bool → Q × A × Fin 3

namespace OneTape
variable {Q A : Type} (M : OneTape Q A)

structure Cfg (Q A : Type) where
  q : Q
  pos : ℕ
  tape : ℕ → A

def initial (x : Bits) : Cfg Q A := ⟨M.start,0,fun i => (x[i]?.map M.bit).getD M.blank⟩

def step (c : Cfg Q A) (b : Bool) : Cfg Q A :=
  let (q,a,d) := M.move c.q (c.tape c.pos) b
  ⟨q, if d = 0 then c.pos - 1 else if d = 1 then c.pos else c.pos + 1,
    fun i => if i = c.pos then a else c.tape i⟩

inductive Run (M : OneTape Q A) : Cfg Q A → ℕ → Cfg Q A → Prop where
  | nil {c} : Run M c 0 c
  | cons {c b n d} : Run M (M.step c b) n d → Run M c (n+1) d

def Deterministic : Prop := ∀ q a b, M.move q a b = M.move q a false

def Accepts (x : Bits) (n : ℕ) : Prop :=
  ∃ k ≤ n, ∃ d, M.Run (M.initial x) k d ∧ M.accept d.q = true

end OneTape
end Multi.TM
