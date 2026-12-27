module
public import Events

/-! Deterministic machines inside the quantum model. A classical transition
table gives a `WorkMachine` with a trivial measurement (one outcome, the
identity operation on a one-qubit register that is never used). Its outcome
law is concentrated on one run, so acceptance probability, space and running
time are those of the deterministic computation `DetTable.conf`. -/

@[expose] public section
namespace QuantumSpaceGap
open WorkMachine MeasureTheory Finset CappedInstrument
noncomputable section

/-- One deterministic instruction. -/
structure DInstr (states alphabet : ℕ) where
  next : Control states
  write : Fin alphabet
  input : Motion
  work : Motion

/-- A deterministic machine with a two-way read-only input tape and one work
tape. -/
structure DetTable (α : Type) [Fintype α] where
  states : ℕ
  alphabet : ℕ
  start : Fin states
  blank : Fin alphabet
  δ : Fin states → Cell α → Fin alphabet → DInstr states alphabet
  leftMarker : ∀ c x, (δ c none x).input ≠ .left
  rightMarker : ∀ c x, (δ c (some none) x).input ≠ .right

namespace DetTable
variable {α : Type} [Fintype α] (D : DetTable α) (w : List α)

/-- Deterministic configuration; `peak` is the number of work cells used. -/
structure DConf where
  control : Control D.states
  input : ℕ
  work : ℕ
  tape : ℕ → Fin D.alphabet
  peak : ℕ

def step (c : D.DConf) : D.DConf :=
  match c.control with
  | .active q =>
    let i := D.δ q (Tape.symbol w c.input) (c.tape c.work)
    { control := i.next
      input := advance c.input i.input
      work := advance c.work i.work
      tape := Function.update c.tape c.work i.write
      peak := max c.peak (advance c.work i.work + 1) }
  | .accept => c
  | .reject => c

def init : D.DConf := ⟨.active D.start, 0, 0, fun _ => D.blank, 1⟩

/-- The configuration after `t` steps. -/
def conf (t : ℕ) : D.DConf := (D.step w)^[t] D.init

theorem conf_succ (t : ℕ) : D.conf w (t + 1) = D.step w (D.conf w t) :=
  Function.iterate_succ_apply' _ _ _

theorem step_halted (c : D.DConf) (h : c.control.running = false) : D.step w c = c := by
  unfold step
  cases hc : c.control with
  | active q => simp [Control.running, hc] at h
  | accept => rfl
  | reject => rfl

theorem conf_stable {s : ℕ} (h : (D.conf w s).control.running = false) (n : ℕ) :
    D.conf w (s + n) = D.conf w s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, conf_succ, ih, D.step_halted w _ h]

theorem peak_mono_step (c : D.DConf) : c.peak ≤ (D.step w c).peak := by
  unfold step
  cases c.control with
  | active q => exact le_max_left _ _
  | accept => exact le_rfl
  | reject => exact le_rfl

theorem peak_mono {s t : ℕ} (le : s ≤ t) : (D.conf w s).peak ≤ (D.conf w t).peak := by
  induction t, le using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (by rw [conf_succ]; exact D.peak_mono_step w _)

/-- The quantum machine of a table. -/
@[reducible] def toMachine : WorkMachine α where
  states := D.states
  alphabet := D.alphabet
  outcomes := 1
  rank := 1
  register := 1
  register_pos := Nat.one_pos
  start := D.start
  blank := D.blank
  initialOutcome := 0
  kraus := fun _ _ _ _ _ => 1
  complete := fun _ _ _ => by simp
  classical := fun c s x _ =>
    ⟨(D.δ c s x).next, (D.δ c s x).write, (D.δ c s x).input, (D.δ c s x).work, .stay⟩
  leftMarker := fun c x _ => D.leftMarker c x
  rightMarker := fun c x _ => D.rightMarker c x

instance : Unique D.toMachine.Choice :=
  { default := ((0 : Fin 1), (0 : Fin 1))
    uniq := fun _ => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _) }

theorem run_succ (t : ℕ) (h : Fin (t + 1) → D.toMachine.Choice) :
    D.toMachine.run w (t + 1) h = (D.toMachine.run w t fun i => h i.succ).tick (h 0) := rfl

/-- Agreement of a frame with a deterministic configuration. -/
def Agrees (z : D.toMachine.Frame w) (c : D.DConf) : Prop :=
  z.control = c.control ∧ z.input.val = c.input ∧ z.work = c.work ∧ z.tape = c.tape ∧
    z.peak = c.peak ∧ z.quantum = 0

variable {D w} in
theorem Agrees.tick {z : D.toMachine.Frame w} {c : D.DConf} (a : D.Agrees w z c)
    (e : D.toMachine.Choice) : D.Agrees w (z.tick e) (D.step w c) := by
  obtain ⟨hc, hi, hw, ht, hp, hq⟩ := a
  cases hcc : c.control with
  | active q =>
    have hz : z.control = .active q := hc.trans hcc
    have tk : z.tick e = z.next q e := by simp [Frame.tick, hz]
    have one : 1 ≤ z.peak := Nat.zero_lt_of_lt z.work_lt
    rw [tk]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Frame.next, Frame.command, toMachine, step, hcc, hi, hw, ht]
    · simp [Frame.next, Frame.command, toMachine, step, hcc, hi, hw, ht]
    · simp [Frame.next, Frame.command, toMachine, step, hcc, hi, hw, ht]
    · simp [Frame.next, Frame.command, toMachine, step, hcc, hi, hw, ht]
    · simp only [Frame.next, Frame.command, toMachine, step, hcc, hi, hw, ht, hq, advance, ← hp]
      omega
    · simp [Frame.next, Frame.command, toMachine, hq, advance]
  | accept =>
    have hz : z.control = .accept := hc.trans hcc
    have tk : z.tick e = { z with wave := 0 } := by simp [Frame.tick, hz]
    rw [tk, D.step_halted w c (by simp [hcc, Control.running])]
    exact ⟨hc, hi, hw, ht, hp, hq⟩
  | reject =>
    have hz : z.control = .reject := hc.trans hcc
    have tk : z.tick e = { z with wave := 0 } := by simp [Frame.tick, hz]
    rw [tk, D.step_halted w c (by simp [hcc, Control.running])]
    exact ⟨hc, hi, hw, ht, hp, hq⟩

theorem run_agrees (t : ℕ) (h : Fin t → D.toMachine.Choice) :
    D.Agrees w (D.toMachine.run w t h) (D.conf w t) := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    rw [run_succ, conf_succ]
    exact (ih _).tick _

theorem act_one {r : ℕ} (ψ : Wave r) (p : ℕ) : ψ.act p 1 = ψ := by
  funext u x
  simp [Wave.act, Matrix.one_apply, Finset.sum_ite_eq]

/-- While the computation runs, the quantum state is the initial one. -/
theorem run_wave (t : ℕ) (h : Fin t → D.toMachine.Choice)
    (alive : ∀ s < t, (D.conf w s).control.running = true) :
    (D.toMachine.run w t h).wave = Wave.start D.toMachine.register := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ]
    have a := D.run_agrees w t fun i => h i.succ
    have r := alive t (Nat.lt_succ_self t)
    rw [← a.1] at r
    cases hz : (D.toMachine.run w t fun i => h i.succ).control with
    | active q =>
      have tk : (D.toMachine.run w t fun i => h i.succ).tick (h 0) =
          (D.toMachine.run w t fun i => h i.succ).next q (h 0) := by simp [Frame.tick, hz]
      rw [tk]
      change ((D.toMachine.run w t fun i => h i.succ).wave.act _ 1) = _
      rw [act_one]
      exact ih _ fun s hs => alive s (Nat.lt_succ_of_lt hs)
    | accept => simp [hz, Control.running] at r
    | reject => simp [hz, Control.running] at r

/-- After halting, every continued history has zero amplitude. -/
theorem run_wave_zero {s : ℕ} (halt : (D.conf w s).control.running = false) (n : ℕ)
    (h : Fin (s + n + 1) → D.toMachine.Choice) : (D.toMachine.run w (s + n + 1) h).wave = 0 := by
  rw [run_succ]
  have a := D.run_agrees w (s + n) fun i => h i.succ
  have c := D.conf_stable w halt n
  have r : (D.toMachine.run w (s + n) fun i => h i.succ).control.running = false := by
    rw [a.1, c]
    exact halt
  exact (Frame.tick_halted _ _ r).1

theorem mass_start (t : ℕ) (h : Fin t → D.toMachine.Choice)
    (hw : (D.toMachine.run w t h).wave = Wave.start D.toMachine.register) : (D.toMachine.run w t h).mass = 1 := by
  have one : 1 ≤ (D.toMachine.run w t h).peak := Nat.zero_lt_of_lt (D.toMachine.run w t h).work_lt
  have e := congrArg Complex.re
    (Wave.trace_restrict_eq (Wave.start_supported D.toMachine.register) one)
  have init := D.toMachine.initial_mass w
  change (Matrix.vecMulVec ((D.toMachine.run w t h).wave.restrict _)
    (star ((D.toMachine.run w t h).wave.restrict _))).trace.re = 1
  rw [hw]
  exact e.symm.trans init

theorem mass_le_one (t : ℕ) (h : Fin t → D.toMachine.Choice) :
    (D.toMachine.run w t h).mass ≤ 1 := by
  by_cases alive : ∀ s < t, (D.conf w s).control.running = true
  · exact (D.mass_start w t h (D.run_wave w t h alive)).le
  · push Not at alive
    obtain ⟨s, lt, halt⟩ := alive
    obtain ⟨n, rfl⟩ : ∃ n, t = s + n + 1 := ⟨t - s - 1, by omega⟩
    have zero := D.run_wave_zero w (by simpa using halt) n h
    have : ¬0 < (D.toMachine.run w (s + n + 1) h).mass := fun pos =>
      (D.toMachine.run_mass_pos w _ h).mp pos zero
    linarith

/-! ## Acceptance, space and time of the quantum machine -/

/-- A deterministic accepting computation is accepted with probability one. -/
theorem accept_prob_one (acc : ∃ t, (D.conf w t).control = .accept) :
    D.toMachine.outcomeLaw w (D.toMachine.accepted w) = 1 := by
  classical
  have ex : ∃ t, (D.conf w t).control.running = false := by
    obtain ⟨t, ht⟩ := acc
    exact ⟨t, by simp [ht, Control.running]⟩
  set τ := Nat.find ex with hτ
  have halt : (D.conf w τ).control.running = false := Nat.find_spec ex
  have alive : ∀ s < τ, (D.conf w s).control.running = true := fun s hs => by
    simpa using Nat.find_min ex hs
  have accτ : (D.conf w τ).control = .accept := by
    obtain ⟨t, ht⟩ := acc
    rcases le_total τ t with le | le
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
      rw [← D.conf_stable w halt n]
      exact ht
    · rcases le.eq_or_lt with eq | lt
      · rw [← eq]; exact ht
      · have := alive t lt
        simp [ht, Control.running] at this
  refine le_antisymm prob_le_one ?_
  refine le_trans ?_ (D.toMachine.acceptBy_le_accepted w τ)
  rw [ENNReal.one_le_ofReal]
  have term : (1 : ℝ) ≤ D.toMachine.acceptAt w τ := by
    have a := D.run_agrees w τ default
    have m := D.mass_start w τ default (D.run_wave w τ default alive)
    have hc : (D.toMachine.run w τ default).control.accepting = true := by
      rw [a.1, accτ]
      rfl
    unfold acceptAt
    rw [Fintype.sum_unique]
    change 1 ≤ if (D.toMachine.run w τ default).control.accepting = true then
      (D.toMachine.run w τ default).mass else 0
    simp only [hc, ↓reduceIte, m, le_refl]
  refine term.trans ?_
  exact single_le_sum (f := fun t => D.toMachine.acceptAt w t)
    (fun t _ => D.toMachine.acceptAt_nonneg w t) (mem_range.mpr (Nat.lt_succ_self τ))

/-- A deterministic computation that never accepts is accepted with
probability zero. -/
theorem accept_prob_zero (rej : ∀ t, (D.conf w t).control ≠ .accept) :
    D.toMachine.outcomeLaw w (D.toMachine.accepted w) = 0 := by
  have empty : D.toMachine.accepted w = ∅ := by
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hω
    obtain ⟨t, h, _, acc, _⟩ := Set.mem_iUnion.mp hω
    rw [(D.run_agrees w t h).1] at acc
    cases hc : (D.conf w t).control with
    | active q => simp [hc, Control.accepting] at acc
    | accept => exact rej t hc
    | reject => simp [hc, Control.accepting] at acc
  rw [empty, measure_empty]

/-- The space of every run is the number of cells of the deterministic
computation. -/
theorem space_le {B : ℕ} (bound : ∀ t, (D.conf w t).peak ≤ B)
    (ω : ℕ → Option (Fin D.toMachine.outcomes)) : D.toMachine.space w ω ≤ B := by
  refine iSup_le fun t => iSup_le fun h => iSup_le fun _ => ?_
  rw [(D.run_agrees w t h).2.2.2.2.1]
  exact_mod_cast bound t

theorem peak_mem_historyPeaks (t : ℕ) (alive : ∀ s < t, (D.conf w s).control.running = true) :
    (D.conf w t).peak ∈ D.toMachine.historyPeaks w := by
  refine ⟨t, default, ?_, (D.run_agrees w t default).2.2.2.2.1⟩
  rw [D.run_wave w t default alive]
  intro eq
  have hz : Wave.start D.toMachine.register (fun _ => false) (fun _ => false) = (0 : ℂ) := by
    rw [eq]
    rfl
  simp [Wave.start] at hz

/-- The expected running time is at most the deterministic halting time. -/
theorem expectedTime_le {τ : ℕ} (halt : (D.conf w τ).control.running = false) :
    D.toMachine.expectedTime w ≤ τ := by
  rw [expectedTime_eq]
  have zero (t : ℕ) (ht : t ∉ range τ) : ENNReal.ofReal (D.toMachine.aliveMass w t) = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (mt mem_range.mpr ht))
    rw [ENNReal.ofReal_eq_zero]
    refine le_of_eq (sum_eq_zero fun h _ => ?_)
    have r : (D.toMachine.run w _ h).control.running = false := by
      rw [(D.run_agrees w _ h).1, D.conf_stable w halt n]
      exact halt
    simp [r]
  rw [tsum_eq_sum zero]
  calc ∑ t ∈ range τ, ENNReal.ofReal (D.toMachine.aliveMass w t)
      ≤ ∑ _t ∈ range τ, (1 : ENNReal) := sum_le_sum fun t _ => by
        rw [ENNReal.ofReal_le_one]
        unfold aliveMass
        rw [Fintype.sum_unique]
        split
        · exact D.mass_le_one w t default
        · exact zero_le_one
    _ = τ := by simp

end DetTable
end
end QuantumSpaceGap
