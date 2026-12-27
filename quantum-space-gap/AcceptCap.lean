module
public import RunSupport
public import CutPacking

/-! Acceptance probabilities of a machine as masses of finite histories, the
instrument that stops at a cap and whose designated exit is acceptance, and
Lemma 4 at a single cut for machines. -/

@[expose] public section
namespace QuantumSpaceGap
open Matrix CappedInstrument Finset ComplexOrder Module
noncomputable section

namespace CappedInstrument
variable {α : Type} {d q o k : ℕ}

/-- The active ensembles depend only on the continuing moves. -/
theorem active_congr (C C' : CappedInstrument α d q o k) (hs : C.start = C'.start)
    (hi : C.initial = C'.initial) (hk : C.kraus = C'.kraus)
    (hr : ∀ s c a m c', C.route s c a = .move m c' ↔ C'.route s c a = .move m c')
    (w : List α) (t : ℕ) : C.active w t = C'.active w t := by
  have hsend (s : Cell α) (m : Motion) : C.send s m = C'.send s m := by
    apply LinearMap.ext
    intro X
    funext c'
    simp only [send, LinearMap.pi_apply, routed, LinearMap.coe_mk, AddHom.coe_mk, branch, hk, hr]
  induction t with
  | zero =>
    have e : C.seed = C'.seed := by unfold seed; rw [hs, hi]
    simp only [active, e]
  | succ t ih =>
    simp only [active, ih]
    funext j
    simp only [step, hsend]

end CappedInstrument

namespace WorkMachine
variable {α : Type} [Fintype α] (M : WorkMachine α)

def Control.accepting {n : ℕ} : Control n → Bool
  | .accept => true
  | .active _ => false
  | .reject => false

/-- As `route`, but acceptance is the designated exit and an overflow or a
rejection ends the branch. -/
def acceptRoute {S : ℕ} (s : Cell α) (z : M.Config S) (a : Fin M.outcomes) : Action (M.d S) :=
  let δ := M.instruction s z a
  let i := advance z.2.1.1.val δ.work
  let j := advance z.2.1.2.val δ.quantum
  if h : i < S ∧ j < S then
    match δ.next with
    | .active c => .move δ.input (M.encode S ((c,a), (⟨i,h.1⟩, ⟨j,h.2⟩),
        Function.update z.2.2 z.2.1.1 δ.write))
    | .accept => .exit
    | .reject => .halt
  else .halt

/-- The machine stopped at cap `S`, with acceptance as the designated exit. -/
def capAccept (S : ℕ) (hS : 1 ≤ S) : CappedInstrument α (M.d S) (M.q S) M.outcomes M.rank :=
  { M.cap S hS with route := fun s c a => M.acceptRoute s ((M.encode S).symm c) a }

theorem capAccept_active (S : ℕ) (hS : 1 ≤ S) (w : List α) (t : ℕ) :
    (M.capAccept S hS).active w t = (M.cap S hS).active w t :=
  active_congr (M.capAccept S hS) (M.cap S hS) rfl rfl rfl (by
    intro s c a m c'
    change M.acceptRoute s ((M.encode S).symm c) a = _ ↔ M.route s ((M.encode S).symm c) a = _
    generalize (M.encode S).symm c = zc
    unfold acceptRoute route
    by_cases h : advance zc.2.1.1.val (M.instruction s zc a).work < S ∧
        advance zc.2.1.2.val (M.instruction s zc a).quantum < S
    · rcases hx : (M.instruction s zc a).next with c1 | _ | _ <;> simp [h, hx]
    · simp [h]) w t

variable (w : List α)

/-- Probability of accepting exactly at step `t` having used at most `S`
work cells: the mass of the accepting histories of length `t` with peak at
most `S`. -/
def acceptMass (S t : ℕ) : ℝ :=
  ∑ h : Fin t → M.Choice,
    if (M.run w t h).control.accepting ∧ (M.run w t h).peak ≤ S then (M.run w t h).mass else 0

/-- Probability of accepting within `T` steps and `S` cells. -/
def acceptWithin (S T : ℕ) : ℝ := ∑ t ∈ range (T+1), M.acceptMass w S t

/-- Probability of accepting exactly at step `t`. -/
def acceptAt (t : ℕ) : ℝ :=
  ∑ h : Fin t → M.Choice, if (M.run w t h).control.accepting then (M.run w t h).mass else 0

/-- Probability of accepting within `T` steps. -/
def acceptBy (T : ℕ) : ℝ := ∑ t ∈ range (T+1), M.acceptAt w t

theorem acceptMass_le (S t : ℕ) : M.acceptMass w S t ≤ M.acceptAt w t := by
  apply sum_le_sum
  intro h _
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact Frame.mass_nonneg _
  · exact le_rfl

theorem acceptMass_zero (S : ℕ) : M.acceptMass w S 0 = 0 := by
  simp [acceptMass, run, initialFrame, Control.accepting]

theorem acceptWithin_eq (S T : ℕ) :
    M.acceptWithin w S T = ∑ t ∈ range T, M.acceptMass w S (t+1) := by
  rw [acceptWithin, sum_range_succ', acceptMass_zero, add_zero]

theorem acceptWithin_le (S T : ℕ) : M.acceptWithin w S T ≤ M.acceptBy w T :=
  sum_le_sum fun t _ => M.acceptMass_le w S t

omit [Fintype α] in
private theorem flux_sum {d q o k : ℕ} (C : CappedInstrument α d q o k) {ι : Type} [Fintype ι]
    (X : ι → Position w → Ensemble d q) : flux C (∑ h, X h) = ∑ h, flux C (X h) := by
  simp only [flux, Finset.sum_apply, map_sum]
  exact sum_comm

private theorem run_cons (t : ℕ) (h : Fin t → M.Choice) (e : M.Choice) :
    M.run w (t+1) (Fin.cons e h) = (M.run w t h).tick e := by
  simp [run]

private theorem flux_deposit_accept (S : ℕ) (hS : 1 ≤ S) (t : ℕ) (h : Fin t → M.Choice) :
    flux (M.capAccept S hS) ((M.run w t h).deposit S) =
      ∑ e : M.Choice, if ((M.run w t h).tick e).control.accepting ∧ ((M.run w t h).tick e).peak ≤ S
        then ((M.run w t h).tick e).mass else 0 := by
  let z := M.run w t h
  change flux (M.capAccept S hS) (z.deposit S) =
    ∑ e : M.Choice, if (z.tick e).control.accepting ∧ (z.tick e).peak ≤ S
      then (z.tick e).mass else 0
  by_cases hp : z.peak ≤ S
  · rw [Frame.deposit, dite_eq_left hp]
    cases hc : z.control with
    | active c =>
      rw [Fintype.sum_prod_type]
      simp only
      erw [flux_atSite]
      refine sum_congr rfl fun a _ => sum_congr rfl fun l _ => ?_
      have wave := z.next_wave c (a, l) hS hp
      have tick : z.tick (a, l) = z.next c (a, l) := by simp [Frame.tick, hc]
      have sup : (z.next c (a, l)).wave.Supported (z.next c (a, l)).peak := by
        have := M.run_supported w (t+1) (Fin.cons (a, l) h)
        rwa [run_cons, tick] at this
      change (if M.acceptRoute (Tape.symbol w z.input.val)
          ((M.encode S).symm (M.encode S (z.pack c hp))) a = .exit then
        (pureState ((M.cap S hS).kraus (Tape.symbol w z.input.val)
          (M.encode S (z.pack c hp)) a l *ᵥ z.wave.restrict S)).trace.re else 0) = _
      rw [wave, tick, Equiv.symm_apply_apply]
      have ctrl : (z.next c (a, l)).control = (z.command c (a, l)).next := rfl
      have inst : M.instruction (Tape.symbol w z.input.val) (z.pack c hp) a = z.command c (a, l) :=
        rfl
      by_cases hn : (z.next c (a, l)).peak ≤ S
      · have fits := (z.next_fits c (a, l) hp).mp hn
        have route : M.acceptRoute (Tape.symbol w z.input.val) (z.pack c hp) a = .exit ↔
            (z.command c (a, l)).next.accepting = true := by
          unfold acceptRoute
          simp only [inst]
          split
          · cases (z.command c (a, l)).next <;> simp [Control.accepting]
          · next hneg => exact absurd fits hneg
        have mass : (pureState ((z.next c (a, l)).wave.restrict S)).trace.re =
            (z.next c (a, l)).mass :=
          (congrArg Complex.re (Wave.trace_restrict_eq sup hn)).symm
        simp only [route, ctrl, hn, and_true]
        split
        · exact mass
        · rfl
      · have route : M.acceptRoute (Tape.symbol w z.input.val) (z.pack c hp) a ≠ .exit := by
          unfold acceptRoute
          simp only [inst]
          split
          · next hf => exact absurd ((z.next_fits c (a, l) hp).mpr hf) hn
          · simp
        simp [route, hn]
    | accept =>
      have zero (e : M.Choice) : (z.tick e).mass = 0 := by
        have r0 (n : ℕ) : (0 : Wave M.register).restrict n = 0 := by
          funext i
          simp [Wave.restrict]
        have w0 : (z.tick e).wave = 0 := by simp [Frame.tick, hc]
        simp [Frame.mass, w0, r0]
      simp [zero, flux]
    | reject =>
      have zero (e : M.Choice) : (z.tick e).mass = 0 := by
        have r0 (n : ℕ) : (0 : Wave M.register).restrict n = 0 := by
          funext i
          simp [Wave.restrict]
        have w0 : (z.tick e).wave = 0 := by simp [Frame.tick, hc]
        simp [Frame.mass, w0, r0]
      simp [zero, flux]
  · have bad (e : M.Choice) : ¬(z.tick e).peak ≤ S := fun hn => hp ((z.peak_le_tick e).trans hn)
    simp [Frame.deposit, hp, bad, flux]

/-- The designated exit of the accept-capped instrument at step `t+1` is
acceptance at that step within the cap. -/
theorem capAccept_exitMass (S : ℕ) (hS : 1 ≤ S) (t : ℕ) :
    (M.capAccept S hS).exitMass w t = M.acceptMass w S (t+1) := by
  change flux (M.capAccept S hS) ((M.capAccept S hS).active w t) = _
  rw [capAccept_active, M.active_histories w S hS, flux_sum]
  simp only [flux_deposit_accept]
  rw [acceptMass, ← (Fin.consEquiv (fun _ : Fin (t+1) => M.Choice)).sum_comp,
    Fintype.sum_prod_type, sum_comm]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, run_cons]

/-- **Lemma 4 for machines** (few cheap diagonal inputs at one cut). If each
diagonal word `p i ++ z i` is accepted within `T` steps and `S` work cells
with probability at least `ε + η`, and no crossed word `p i ++ z j` is
accepted with probability more than `ε` (in any time and space), then the
number of indices is bounded in terms of `T / η` and the boundary dimension
at cap `S` alone. -/
theorem cut_bound {ι : Type*} [Fintype ι] (S : ℕ) (hS : 1 ≤ S) (p z : ι → List α) {T : ℕ}
    (hT : 0 < T) {ε η : ℝ} (hη : 0 < η)
    (diag : ∀ i, ε + η ≤ M.acceptWithin (p i ++ z i) S T)
    (cross : ∀ i j, i ≠ j → ∀ T', M.acceptBy (p i ++ z j) T' ≤ ε) :
    (Fintype.card ι : ℝ) ≤ (1 + 2 * T / η) ^ (finrank ℝ (Boundary (M.d S) (M.q S)) ^ 2) := by
  refine cut_packing (M.capAccept S hS) (ε := ε) (ψ := (Wave.start M.register).restrict S)
    (pure_start M.register S).symm p z hT hη ?_ ?_
  · intro i
    simp only [capAccept_exitMass]
    rw [← acceptWithin_eq]
    exact diag i
  · intro i j ne T'
    simp only [capAccept_exitMass]
    rw [← acceptWithin_eq]
    exact (M.acceptWithin_le _ S T').trans (cross i j ne T')

end WorkMachine
end
end QuantumSpaceGap
