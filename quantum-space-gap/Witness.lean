module
public import DetBridge

/-! A machine satisfying the hypotheses of Theorem 1: it walks both heads to
the right end of the input and accepts, so it uses exactly `n + 2` work
cells on every input of length `n`. -/

@[expose] public section
namespace QuantumSpaceGap
open WorkMachine MeasureTheory CappedInstrument
noncomputable section

/-- Move right on both tapes until the right end marker, then accept. -/
@[reducible] def sweep (α : Type) [Fintype α] : DetTable α where
  states := 1
  alphabet := 1
  start := 0
  blank := 0
  δ := fun _ s x =>
    match s with
    | some none => ⟨.accept, x, .stay, .stay⟩
    | _ => ⟨.active 0, x, .right, .right⟩
  leftMarker := fun _ _ => by simp
  rightMarker := fun _ _ => by simp

namespace sweep
variable {α : Type} [Fintype α] (w : List α)

theorem conf_running (t : ℕ) (ht : t ≤ w.length + 1) :
    (sweep α).conf w t = ⟨.active (0 : Fin 1), t, t, fun _ => (0 : Fin 1), t + 1⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [DetTable.conf_succ, ih (by omega)]
    have sym : Tape.symbol w t ≠ some none := by
      cases t with
      | zero => simp [Tape.symbol]
      | succ i =>
        have : i < w.length := by omega
        simp [Tape.symbol, List.getElem?_eq_getElem this]
    cases hs : Tape.symbol w t with
    | none => simp [DetTable.step, sweep, hs, advance]
    | some o =>
      cases o with
      | none => exact absurd hs sym
      | some a => simp [DetTable.step, sweep, hs, advance]

theorem conf_final :
    (sweep α).conf w (w.length + 2) =
      ⟨.accept, w.length + 1, w.length + 1, fun _ => (0 : Fin 1), w.length + 2⟩ := by
  rw [DetTable.conf_succ, conf_running w (w.length + 1) le_rfl]
  have hs : Tape.symbol w (w.length + 1) = some none := by
    simp [Tape.symbol]
  simp [DetTable.step, sweep, hs, advance]

theorem peak_le (t : ℕ) : ((sweep α).conf w t).peak ≤ w.length + 2 := by
  have fin := conf_final w
  rcases le_total t (w.length + 2) with le | le
  · have := (sweep α).peak_mono w le
    rw [fin] at this
    exact this
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [(sweep α).conf_stable w (by rw [fin]; rfl) n, fin]

theorem worstCaseSpace_le (n : ℕ) : (sweep α).toMachine.worstCaseSpace n ≤ (n + 2 : ℕ) := by
  refine iSup_le fun w => iSup_le fun len => ?_
  refine essSup_le_of_ae_le _ (ae_of_all _ fun ω => ?_)
  rw [← len]
  exact (sweep α).space_le w (peak_le w) ω

theorem le_worstCaseSpace [Inhabited α] (n : ℕ) :
    ((n + 2 : ℕ) : ℕ∞) ≤ (sweep α).toMachine.worstCaseSpace n := by
  let w : List α := List.replicate n default
  have len : w.length = n := List.length_replicate
  have mem := (sweep α).peak_mem_historyPeaks w (w.length + 2) fun s hs => by
    rw [conf_running w s (by omega)]
    rfl
  rw [conf_final w, len] at mem
  refine le_trans ?_ (le_iSup_of_le w (le_iSup_of_le len le_rfl))
  rw [essSup_space]
  exact le_iSup₂_of_le (n + 2) mem le_rfl

end sweep

/-- **The hypotheses of Theorem 1 are satisfiable**: there is a machine whose
worst-case space is finite at every length and unbounded. -/
theorem exists_finite_unbounded :
    ∃ M : WorkMachine Bool, (∀ n, M.worstCaseSpace n < ⊤) ∧
      ∀ B : ℕ, ∃ n, (B : ℕ∞) < M.worstCaseSpace n := by
  refine ⟨(sweep Bool).toMachine, fun n => ?_, fun B => ⟨B, ?_⟩⟩
  · exact lt_of_le_of_lt (sweep.worstCaseSpace_le n) (ENat.natCast_lt_top _)
  · refine lt_of_lt_of_le ?_ (sweep.le_worstCaseSpace B)
    exact_mod_cast (by omega : B < B + 2)

end
end QuantumSpaceGap
