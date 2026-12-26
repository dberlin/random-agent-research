module
public import DensityTape
public import FirstTime
public import TapeSplice
public import WindowGap

/-! Support of a measured outcome in an actual finite instrument, and the
consequences of using that outcome for the first exit from a space cap. -/

@[expose] public section
namespace QuantumSpaceGap

variable {α : Type}

namespace CappedInstrument
variable {d q o k : ℕ} (M : CappedInstrument α d q o k)

/-- No time assumption on any other branch, even for the same word. -/
theorem finite_exit (w : List α) : (∃ t, 0 < M.exitMass w t) ↔
    ∃ t < (w.length + 2) * (d * q^2), 0 < M.exitMass w t := by
  constructor
  · intro h
    obtain ⟨t, lt, nz⟩ := (M.tape.detected_iff_bounded w).mp ((M.detected_iff w).mpr h)
    rw [← M.exitMass_eq] at nz
    exact ⟨t, lt, lt_of_le_of_ne (M.exitMass_nonneg w t) (Ne.symm nz)⟩
  · rintro ⟨t,_,ht⟩
    exact ⟨t,ht⟩

/-- Both the initial prefix and the instrument are preserved. The suffix
bound does not grow with the prefix length. Time is counted from step one. -/
theorem short_exit (x : List α) (h : ∃ y t, 0 < M.exitMass (x ++ y) t) :
    ∃ y : List α, y.length < (2 * (d * q^2) + 1).choose (d * q^2) ∧
      ∃ t < ((x ++ y).length + 2) * (d * q^2), 0 < M.exitMass (x ++ y) t := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hz,small⟩ := M.tape.short_continuation x ⟨y,(M.detected_iff _).mpr hy⟩
  exact ⟨z,small,(M.finite_exit _).mp ((M.detected_iff _).mp hz)⟩

end CappedInstrument

/-- A finite peak specification: the event that the peak exceeds `S` is
exactly positive first-exit mass in the instrument stopped at `S`. There is
no bound on the number of outcomes or the length of exit histories. -/
def RealizesPeak (peak : List α → ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ S ≥ 1, ∃ d q o k, ∃ M : CappedInstrument α d q o k, D S = d * q^2 ∧
    ∀ w, S < peak w ↔ ∃ t, 0 < M.exitMass w t

variable [Fintype α] {peak : List α → ℕ} {D : ℕ → ℕ} {C : ℕ}

theorem RealizesPeak.windows (realize : RealizesPeak peak D)
    (growth : ∀ S ≥ 1, D S ≤ 2 ^ (C * (S + 1)))
    (unbounded : ∀ B, ∃ n, B < worstCase peak n) :
    ∃ K : ℕ, 0 < K ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ m : ℕ,
      ∃ n, m ≤ n ∧ n < m + L ∧ Nat.log 2 (Nat.log 2 L) ≤ K * worstCase peak n := by
  apply window_gap _ growth unbounded
  intro S hS
  obtain ⟨d,q,o,k,M,dim,sem⟩ := realize S hS
  rw [dim]
  apply overflow_window_of_short_continuation
  intro x y over
  obtain ⟨z,len,t,_,ht⟩ := M.short_exit x ⟨y,(sem _).mp over⟩
  exact ⟨z,len,(sem _).mpr ⟨t,ht⟩⟩

/-- An upper budget which falls below every positive multiple of the double
log infinitely often forces a global constant bound on the actual peak. -/
theorem RealizesPeak.collapse (realize : RealizesPeak peak D)
    (growth : ∀ S ≥ 1, D S ≤ 2 ^ (C * (S + 1)))
    {s : ℕ → ℕ} (mono : Monotone s)
    (dom : ∃ A B N : ℕ, ∀ n ≥ N, worstCase peak n ≤ A * s n + B)
    (small : ∀ M : ℕ, 0 < M → ∀ N : ℕ, ∃ n ≥ N, M * s n < Nat.log 2 (Nat.log 2 n)) :
    ∃ B, ∀ w, peak w ≤ B := by
  by_contra! unbounded
  have large (B : ℕ) : ∃ n, B < worstCase peak n := by
    obtain ⟨w,hw⟩ := unbounded B
    exact ⟨w.length,lt_worstCase_iff.mpr ⟨w,rfl,hw⟩⟩
  obtain ⟨M,pos,N,lower⟩ := budget_omega_double_log (realize.windows growth large) mono dom
  obtain ⟨n,hn,lt⟩ := small M pos N
  exact lt.not_ge (lower n hn)

end QuantumSpaceGap
