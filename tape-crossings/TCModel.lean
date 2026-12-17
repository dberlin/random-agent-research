import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith

namespace TapeCrossings
open Finset
open scoped Classical
noncomputable section

inductive Token where
  | bit (b : Bool)
  | start
  | stop
  deriving DecidableEq

structure Machine where
  Q : Type
  Γ : Type
  states : Fintype Q
  alphabet : Fintype Γ
  init : Q
  blank : Γ
  digit : Bool → Γ
  halt : Q → Bool
  bits : ℕ
  step : Q → Γ → (Fin bits → Bool) → Q × Γ × ℤ × List Token
  unitMove : ∀ q a b, -1 ≤ (step q a b).2.2.1 ∧ (step q a b).2.2.1 ≤ 1

attribute [instance] Machine.states Machine.alphabet

/-- Trace data are observations of the run, not readable by the transition. -/
structure Action (Q : Type) where
  src : ℤ
  dst : ℤ
  state : Q
  out : List Token

inductive Event (Q : Type) where
  | emit (a : Token)
  | cross (q : Q)
  deriving DecidableEq

inductive Seen where
  | here (a : Token)
  | remoteEnd
  | boundary
  deriving DecidableEq

variable {Q : Type}

def side (r : ℕ) (x : ℤ) : Bool := decide ((r : ℤ) ≤ x)

def events (r : ℕ) (a : Action Q) : List (Event Q) :=
  a.out.map Event.emit ++ if side r a.src = side r a.dst then [] else [.cross a.state]

def trace (r : ℕ) (A : List (Action Q)) := A.flatMap (events r)

def printed (e : List (Event Q)) := e.filterMap fun
  | .emit a => some a
  | .cross _ => none

def crosses (e : List (Event Q)) := e.countP fun
  | .cross _ => true
  | .emit _ => false

/-- One tick per record (per bit in ordered mode), *not* per address digit. -/
def script (last : Token → Bool) (e : List (Event Q)) : List (Option Q) :=
  e.filterMap fun
    | .emit a => if last a then some none else none
    | .cross q => some (some q)

def view (last : Token → Bool) : Bool → List (Event Q) → List Seen
  | _, [] => []
  | b, .emit a :: es => (if b then [.here a] else if last a then [.remoteEnd] else []) ++ view last b es
  | b, .cross _ :: es => .boundary :: view last (!b) es

@[simp] theorem printed_trace (r : ℕ) (A : List (Action Q)) :
    printed (trace r A) = A.flatMap Action.out := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change printed (events r a ++ trace r A) = _
    unfold printed at *
    rw [List.filterMap_append, ih]
    simp only [events, List.filterMap_append, List.filterMap_map, List.flatMap_cons]
    split <;> simp

private theorem script_emit (last : Token → Bool) (w : List Token) (e : List (Event Q)) :
    script last (w.map Event.emit ++ e) = List.replicate (w.countP last) none ++ script last e := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.cons_append,script,List.filterMap_cons,List.countP_cons] at *
    cases h : last a <;> simp [ih,List.replicate_succ]

private theorem view_emit (last : Token → Bool) (b : Bool) (w : List Token) (e : List (Event Q)) :
    view last b (w.map Event.emit ++ e) =
      (if b then w.map Seen.here else List.replicate (w.countP last) Seen.remoteEnd) ++ view last b e := by
  induction w with
  | nil => cases b <;> simp
  | cons a w ih =>
    cases b <;> cases h : last a <;> simp [view,ih,h,List.replicate_succ]

namespace Machine
variable (M : Machine)

/-- Cell-local iid stacks. The second field of each cell is an external coin
cursor; neither it, the position nor the clock is passed to `step`. -/
abbrev Tape := ℤ → M.Γ × ℕ
abbrev Coins := ℤ → ℕ → Fin M.bits → Bool
abbrev Bank (t : ℕ) := Fin (2*t+1) → Fin t → Fin M.bits → Bool

/-- Restrict independent fair bits to the light cone of a t-step computation. -/
def coins (n t : ℕ) (ω : M.Bank t) : M.Coins := fun x j =>
  let i := x - ((n:ℤ)-1) + t
  if hi : i.toNat < 2*t+1 then
    if hj : j < t then ω ⟨i.toNat,hi⟩ ⟨j,hj⟩ else fun _ => false
  else fun _ => false

def input (n N : ℕ) : M.Tape := fun x =>
  (if 0 ≤ x ∧ x < n then M.digit (N.testBit x.toNat) else M.blank, 0)

structure Config where
  pos : ℤ
  q : M.Q
  tape : M.Tape

def start (n N : ℕ) : M.Config := ⟨(n:ℤ)-1, M.init, M.input n N⟩

def advance (ω : M.Coins) (c : M.Config) : M.Config × Action M.Q :=
  let old := c.tape c.pos
  let s := M.step c.q old.1 (ω c.pos old.2)
  let y := c.pos + s.2.2.1
  (⟨y,s.1, Function.update c.tape c.pos (s.2.1,old.2+1)⟩, ⟨c.pos,y,s.1,s.2.2.2⟩)

/-- `none` means not halted at the deadline. A halting transition's emission
belongs to its source cell, including on crossings. -/
def run (ω : M.Coins) : ℕ → M.Config → Option (List (Action M.Q))
  | 0, c => if M.halt c.q then some [] else none
  | t+1, c => if M.halt c.q then some [] else
      let s := M.advance ω c
      (run ω t s.1).map (s.2 :: ·)

variable {M : Machine} {ω : M.Coins} {c : M.Config} {A : List (Action M.Q)} {t : ℕ}

theorem run_induction {P : M.Config → List (Action M.Q) → ℕ → Prop}
    (stop : ∀ c t, M.halt c.q = true → P c [] t)
    (go : ∀ c A t, M.halt c.q = false → P (M.advance ω c).1 A t →
      P c ((M.advance ω c).2 :: A) (t+1)) (h : M.run ω t c = some A) : P c A t := by
  induction t generalizing c A with
  | zero =>
    rw [run] at h
    split at h
    · cases h; exact stop _ _ ‹_›
    · contradiction
  | succ t ih =>
    rw [run] at h
    split at h
    · cases h; exact stop _ _ ‹_›
    · obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
      subst A
      exact go _ _ _ (by simpa using ‹¬ M.halt c.q = true›) (ih ha)

theorem travel (cuts : Finset ℕ) (h : M.run ω t c = some A) :
    ∑ r ∈ cuts, crosses (trace r A) ≤ t := by
  refine run_induction (P := fun _ A t => ∑ r ∈ cuts, crosses (trace r A) ≤ t) ?_ ?_ h
  · simp [trace,crosses]
  · intro c A t _ ih
    let a := (M.advance ω c).2
    have hmove : a.src-1 ≤ a.dst ∧ a.dst ≤ a.src+1 := by
      have := M.unitMove c.q (c.tape c.pos).1 (ω c.pos (c.tape c.pos).2)
      simp only [a,advance]; omega
    have bound (r : ℕ) : crosses (trace r (a::A)) ≤
        crosses (trace r A) + if r = (max a.src a.dst).toNat then 1 else 0 := by
      simp only [trace,List.flatMap_cons,events,crosses,List.countP_append,List.countP_map]
      split <;> simp [Function.comp_def]
      rename_i he
      simp only [side,decide_eq_decide] at he
      split <;> omega
    refine (sum_le_sum (fun r _ => bound r)).trans ?_
    rw [sum_add_distrib]
    apply Nat.add_le_add ih
    rw [sum_ite_eq']; split <;> decide

/-- A view in a local replay is generated deterministically. `none` means the
head is on the other side; no external transition or time counter is available. -/
def entry (r : ℕ) (b : Bool) : ℤ := if b then r else (r:ℤ)-1

def localHead (r : ℕ) (b : Bool) (c : M.Config) : Option (ℤ × M.Q) :=
  if side r c.pos = b then some (c.pos,c.q) else none

def restrictTape (r : ℕ) (b : Bool) (u : M.Tape) : M.Tape := fun x =>
  if side r x = b then u x else (M.blank,0)

inductive Replay (M : Machine) (ω : M.Coins) (r : ℕ) (b : Bool) (last : Token → Bool) :
    M.Tape → Option (ℤ × M.Q) → List (Option M.Q) → List Seen → Prop where
  | away (u) : Replay M ω r b last u none [] []
  | tick {u z v} : Replay M ω r b last u none z v →
      Replay M ω r b last u none (none :: z) (.remoteEnd :: v)
  | enter {u q z v} : Replay M ω r b last u (some (entry r b,q)) z v →
      Replay M ω r b last u none (some q :: z) (.boundary :: v)
  | stop (u x q) : M.halt q = true → Replay M ω r b last u (some (x,q)) [] []
  | go {u x q z v} (hn : M.halt q = false)
      (next : Replay M ω r b last (restrictTape r b (M.advance ω ⟨x,q,u⟩).1.tape)
        (localHead r b (M.advance ω ⟨x,q,u⟩).1) z v) :
      Replay M ω r b last u (some (x,q))
        (script last (events r (M.advance ω ⟨x,q,u⟩).2) ++ z)
        (view last true (events r (M.advance ω ⟨x,q,u⟩).2) ++ v)

variable {r : ℕ} {b : Bool} {last : Token → Bool} {u : M.Tape} {p : Option (ℤ × M.Q)}
    {z : List (Option M.Q)} {v w : List Seen}

theorem Replay.unique (h : Replay M ω r b last u p z v) (g : Replay M ω r b last u p z w) : v = w := by
  induction h generalizing w with
  | away => cases g; rfl
  | tick _ ih => cases g; exact congrArg _ (ih ‹_›)
  | enter _ ih => cases g; exact congrArg _ (ih ‹_›)
  | stop _ _ _ hh =>
    generalize hz : ([] : List (Option M.Q)) = zz at g
    cases g <;> grind
  | @go u x q z v hn _ ih =>
    generalize hz : script last (events r (M.advance ω ⟨x,q,u⟩).2) ++ z = zz at g
    cases g with
    | stop _ _ _ hh => grind
    | go _ next =>
      have e := List.append_cancel_left hz
      subst_vars
      exact congrArg _ (ih next)

private theorem Replay.ticks (k : ℕ) (h : Replay M ω r b last u none z v) :
    Replay M ω r b last u none (List.replicate k none ++ z) (List.replicate k .remoteEnd ++ v) := by
  induction k with
  | zero => exact h
  | succ _ ih => simpa [List.replicate_succ] using Replay.tick ih

private theorem entry_pos (h : side r c.pos ≠ b) (h' : side r (M.advance ω c).1.pos = b) :
    (M.advance ω c).1.pos = entry r b := by
  have := M.unitMove c.q (c.tape c.pos).1 (ω c.pos (c.tape c.pos).2)
  have hv : c.pos - 1 ≤ (M.advance ω c).1.pos ∧ (M.advance ω c).1.pos ≤ c.pos + 1 := by
    simp only [advance]; omega
  cases b with
  | false =>
    have h₁ : (r:ℤ) ≤ c.pos := of_decide_eq_true (Bool.eq_true_of_not_eq_false h)
    have h₂ : ¬ (r:ℤ) ≤ (M.advance ω c).1.pos := of_decide_eq_false h'
    change _ = (r:ℤ)-1; omega
  | true =>
    have h₁ : ¬ (r:ℤ) ≤ c.pos := of_decide_eq_false (Bool.eq_false_of_not_eq_true h)
    have h₂ : (r:ℤ) ≤ (M.advance ω c).1.pos := of_decide_eq_true h'
    change _ = (r:ℤ); omega

theorem replay (r : ℕ) (b : Bool) (last : Token → Bool) (h : M.run ω t c = some A) :
    Replay M ω r b last (restrictTape r b c.tape) (localHead r b c)
      (script last (trace r A)) (view last (decide (side r c.pos = b)) (trace r A)) := by
  refine run_induction (P := fun c A _ => Replay M ω r b last (restrictTape r b c.tape)
    (localHead r b c) (script last (trace r A))
    (view last (decide (side r c.pos = b)) (trace r A))) ?_ ?_ h
  · intro c t hh
    simp only [localHead,trace,List.flatMap_nil,view,script,List.filterMap_nil]
    split
    · exact .stop _ _ _ hh
    · exact .away _
  · intro c A t hn ih
    let d := (M.advance ω c).1
    let a := (M.advance ω c).2
    change Replay M ω r b last (restrictTape r b d.tape) (localHead r b d)
      (script last (trace r A)) (view last (decide (side r d.pos = b)) (trace r A)) at ih
    change Replay M ω r b last _ _ (script last (events r a ++ trace r A))
      (view last _ (events r a ++ trace r A))
    by_cases hc : side r c.pos = b
    · let j : M.Config := ⟨c.pos,c.q,restrictTape r b c.tape⟩
      have hj : j.tape c.pos = c.tape c.pos := by simp [j,restrictTape,hc]
      have ha : (M.advance ω j).2 = a := by
        change (M.advance ω ⟨c.pos,c.q,j.tape⟩).2 = _
        simp only [advance,hj]; rfl
      have hh : localHead r b (M.advance ω j).1 = localHead r b d := by
        change localHead r b (M.advance ω ⟨c.pos,c.q,j.tape⟩).1 = _
        simp only [localHead,advance,hj]; rfl
      have ht : restrictTape r b (M.advance ω j).1.tape = restrictTape r b d.tape := by
        funext x
        change restrictTape r b (M.advance ω ⟨c.pos,c.q,j.tape⟩).1.tape x = _
        simp only [restrictTape,advance,hj,d]
        by_cases hx : x = c.pos
        · subst x; simp
        · by_cases hs : side r x = b <;> simp [Function.update_of_ne hx,hs,j,restrictTape]
      rw [← hh,← ht] at ih
      have g := Replay.go (x := c.pos) (q := c.q) (u := j.tape) hn ih
      change Replay M ω r b last _ _ (script last (events r (M.advance ω j).2) ++ _)
        (view last true (events r (M.advance ω j).2) ++ _) at g
      rw [ha] at g
      have hs : side r a.src = b := hc
      have hd : a.dst = d.pos := rfl
      simp only [localHead,hc,ite_true,decide_true,events,hs,hd,List.append_assoc,script,
        List.filterMap_append,view_emit] at g ⊢
      by_cases he : side r d.pos = b
      · simp [he,view] at g ⊢; exact g
      · simp [Ne.symm he,he,view] at g ⊢; exact g
    · have ht : restrictTape r b d.tape = restrictTape r b c.tape := by
        funext x
        by_cases hx : x = c.pos
        · subst x; simp [restrictTape,hc]
        · simp [restrictTape,d,advance,Function.update_of_ne hx]
      rw [ht] at ih
      have hs : a.src = c.pos := rfl
      have hd : a.dst = d.pos := rfl
      simp only [localHead,hc,ite_false,decide_false,events,hs,hd,List.append_assoc,script_emit,view_emit,
        Bool.false_eq_true]
      apply Replay.ticks
      by_cases he : side r d.pos = b
      · have hy : d.pos = entry r b := entry_pos hc he
        simp only [localHead,he,ite_true,decide_true] at ih
        rw [hy] at ih
        simp only [he,hc,ite_false,List.singleton_append,script,List.filterMap_cons,view,Bool.not_false]
        exact .enter ih
      · have eq : side r c.pos = side r d.pos := by cases b <;> grind
        simp only [localHead,he,ite_false,decide_false] at ih
        simp only [eq,ite_true,List.nil_append]
        exact ih

#print axioms replay
#print axioms travel
end Machine
end
end TapeCrossings
