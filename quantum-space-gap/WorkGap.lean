module
public import WorkTape
public import CapTest

/-! Worst-case space for a single program. Stopping at the first attempted
scan of cell `S` (zero-based) lets us state the budget directly in terms of
finite histories. No amplitude effectiveness or termination premise. -/

@[expose] public section
namespace QuantumSpaceGap.WorkMachine
variable {α : Type} [Fintype α] (M : WorkMachine α)

/-- No positive mass ever tries to leave the first `S` cells on either tape. -/
def Safe (S : ℕ) (w : List α) : Prop :=
  ∀ h : 1 ≤ S, ∀ t, (M.cap S h).exitMass w t = 0

/-- The worst-case peak is finite on each word, with the initial cells
counted. Its upper cuts are specified by absence of a finite overflow. -/
def IsPeak (peak : List α → ℕ) : Prop :=
  ∀ w, 1 ≤ peak w ∧ ∀ S ≥ 1, peak w ≤ S ↔ M.Safe S w

theorem realizes {peak : List α → ℕ} (spec : M.IsPeak peak) :
    RealizesPeak peak (fun S => M.d S * M.q S ^ 2) := by
  intro S hS
  refine ⟨_,_,_,_,M.cap S hS,rfl,?_⟩
  intro w
  rw [← not_le, (spec w).2 S hS]
  constructor
  · intro hfail
    unfold Safe at hfail
    push Not at hfail
    obtain ⟨_,t,ht⟩ := hfail
    exact ⟨t,lt_of_le_of_ne ((M.cap S hS).exitMass_nonneg w t) (Ne.symm ht)⟩
  · rintro ⟨t,ht⟩ safe
    exact ht.ne' (safe hS t)

/-- Theorem 1 for the finite upper cuts of the program's work usage. -/
theorem windows {peak : List α → ℕ} (spec : M.IsPeak peak)
    (unbounded : ∀ B, ∃ w, B < peak w) :
    ∃ K : ℕ, 0 < K ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ m : ℕ,
      ∃ n, m ≤ n ∧ n < m + L ∧ Nat.log 2 (Nat.log 2 L) ≤ K * worstCase peak n := by
  apply (M.realizes spec).windows M.dimension_bound
  intro B
  obtain ⟨w,hw⟩ := unbounded B
  exact ⟨w.length,lt_worstCase_iff.mpr ⟨w,rfl,hw⟩⟩

/-- Necessity in the budget dichotomy. This formulation does not need an
exact peak function or any premise relating the different truncations. -/
theorem collapse {s : ℕ → ℕ} (mono : Monotone s) (A B : ℕ)
    (budget : ∀ w : List α, ∀ S ≥ 1, A * s w.length + B ≤ S → M.Safe S w)
    (small : ∀ L : ℕ, 0 < L → ∀ N : ℕ, ∃ n ≥ N, L * s n < Nat.log 2 (Nat.log 2 n)) :
    ∃ S ≥ 1, ∀ w, M.Safe S w := by
  obtain ⟨S,hS,clean⟩ := constant_cap (o := fun _ => M.outcomes) (k := fun _ => M.rank)
    M.cap M.dimension_bound mono A B (fun S h w le t _ => budget w S h le h t) small
  exact ⟨S,hS,fun w _ t => clean w t⟩

end QuantumSpaceGap.WorkMachine
