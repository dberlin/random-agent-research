module
public import DetBridge

/-! Deterministic machines with states and work symbols in arbitrary finite
types, and their transport to `DetTable` and to the quantum model. -/

@[expose] public section
namespace QuantumSpaceGap
open WorkMachine MeasureTheory CappedInstrument
noncomputable section

/-- Control of a typed machine. -/
inductive Ctl (Q : Type) where
  | run (q : Q)
  | accept
  | reject

structure TInstr (Q A : Type) where
  next : Ctl Q
  write : A
  input : Motion
  work : Motion

/-- A deterministic machine with a two-way read-only input tape and one
work tape. -/
structure TM (α : Type) (Q A : Type) where
  start : Q
  blank : A
  δ : Q → Cell α → A → TInstr Q A
  leftMarker : ∀ q x, (δ q none x).input ≠ .left
  rightMarker : ∀ q x, (δ q (some none) x).input ≠ .right

structure TConf (Q A : Type) where
  ctl : Ctl Q
  input : ℕ
  work : ℕ
  tape : ℕ → A
  peak : ℕ

namespace TM
variable {α Q A : Type} (T : TM α Q A) (w : List α)

def step (c : TConf Q A) : TConf Q A :=
  match c.ctl with
  | .run q =>
    let i := T.δ q (Tape.symbol w c.input) (c.tape c.work)
    { ctl := i.next
      input := advance c.input i.input
      work := advance c.work i.work
      tape := Function.update c.tape c.work i.write
      peak := max c.peak (advance c.work i.work + 1) }
  | .accept => c
  | .reject => c

def init : TConf Q A := ⟨.run T.start, 0, 0, fun _ => T.blank, 1⟩

/-- The configuration after `t` steps. -/
def conf (t : ℕ) : TConf Q A := (T.step w)^[t] T.init

theorem conf_succ (t : ℕ) : T.conf w (t + 1) = T.step w (T.conf w t) :=
  Function.iterate_succ_apply' _ _ _

/-- `c'` is reached from `c` in `n` steps. -/
def Reaches (n : ℕ) (c c' : TConf Q A) : Prop := (T.step w)^[n] c = c'

variable {T w} in
theorem Reaches.trans {n m : ℕ} {a b c : TConf Q A} (h1 : T.Reaches w n a b)
    (h2 : T.Reaches w m b c) : T.Reaches w (n + m) a c := by
  unfold Reaches at *
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

theorem reaches_zero (c : TConf Q A) : T.Reaches w 0 c c := rfl

theorem reaches_one (c : TConf Q A) : T.Reaches w 1 c (T.step w c) := rfl

theorem conf_reaches {t n : ℕ} {c : TConf Q A} (h : T.Reaches w n (T.conf w t) c) :
    T.conf w (t + n) = c := by
  unfold Reaches conf at *
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact h

section Transport
variable [Fintype α] [Fintype Q] [Fintype A]

open Classical in
def eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q

open Classical in
def eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A

def mapCtl : Ctl Q → Control (Fintype.card Q)
  | .run q => .active (eQ q)
  | .accept => .accept
  | .reject => .reject

/-- The same machine with numbered states and symbols. -/
@[reducible] def toDet : DetTable α where
  states := Fintype.card Q
  alphabet := Fintype.card A
  start := eQ T.start
  blank := eA T.blank
  δ := fun c s x =>
    ⟨mapCtl (T.δ (eQ.symm c) s (eA.symm x)).next, eA (T.δ (eQ.symm c) s (eA.symm x)).write,
      (T.δ (eQ.symm c) s (eA.symm x)).input, (T.δ (eQ.symm c) s (eA.symm x)).work⟩
  leftMarker := fun _ _ => T.leftMarker _ _
  rightMarker := fun _ _ => T.rightMarker _ _

def enc (c : TConf Q A) : T.toDet.DConf :=
  ⟨mapCtl c.ctl, c.input, c.work, fun i => eA (c.tape i), c.peak⟩

theorem enc_step (c : TConf Q A) : T.toDet.step w (T.enc c) = T.enc (T.step w c) := by
  cases hc : c.ctl with
  | run q =>
    have upd (a : A) : Function.update (fun i => eA (c.tape i)) c.work (eA a) =
        fun i => eA (Function.update c.tape c.work a i) := by
      funext i
      by_cases h : i = c.work <;> simp [h]
    simp only [DetTable.step, enc, hc, mapCtl, step, Equiv.symm_apply_apply, upd]
  | accept => simp [DetTable.step, enc, hc, mapCtl, step]
  | reject => simp [DetTable.step, enc, hc, mapCtl, step]

theorem enc_conf (t : ℕ) : T.toDet.conf w t = T.enc (T.conf w t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [DetTable.conf_succ, ih, enc_step, conf_succ]

/-- The quantum machine of a typed deterministic machine. -/
@[reducible] def machine : WorkMachine α := T.toDet.toMachine

theorem machine_accept (acc : ∃ t, (T.conf w t).ctl = .accept) :
    T.machine.outcomeLaw w (T.machine.accepted w) = 1 := by
  obtain ⟨t, ht⟩ := acc
  refine T.toDet.accept_prob_one w ⟨t, ?_⟩
  rw [enc_conf]
  simp [enc, ht, mapCtl]

theorem machine_reject (rej : ∀ t, (T.conf w t).ctl ≠ .accept) :
    T.machine.outcomeLaw w (T.machine.accepted w) = 0 := by
  refine T.toDet.accept_prob_zero w fun t => ?_
  rw [enc_conf]
  cases hc : (T.conf w t).ctl with
  | run q => simp [enc, hc, mapCtl]
  | accept => exact absurd hc (rej t)
  | reject => simp [enc, hc, mapCtl]

theorem machine_space_le {B : ℕ} (bound : ∀ t, (T.conf w t).peak ≤ B)
    (ω : ℕ → Option (Fin T.machine.outcomes)) : T.machine.space w ω ≤ B :=
  T.toDet.space_le w (fun t => by rw [enc_conf]; exact bound t) ω

theorem machine_time_le {τ : ℕ} (halt : ∀ q, (T.conf w τ).ctl ≠ .run q) :
    T.machine.expectedTime w ≤ τ := by
  refine T.toDet.expectedTime_le w ?_
  rw [enc_conf]
  cases hc : (T.conf w τ).ctl with
  | run q => exact absurd hc (halt q)
  | accept => simp [enc, hc, mapCtl, Control.running]
  | reject => simp [enc, hc, mapCtl, Control.running]

end Transport
end TM
end
end QuantumSpaceGap
