module
public import Events

/-! Absorbing a constant space cap `S ≥ 1` into the finite control and fixed
quantum register of a `WorkMachine`, yielding a 1-cell `WorkMachine` (a 2QCFA):

1. `rejectOnOverflow`: simulates `M` up to `S` work cells and routes any
   attempted overflow directly to `.reject`. It uses at most 1 work cell
   (`rejectOnOverflow_space_one`), accepts with the exact probability that `M`
   accepts within `S` cells (`rejectOnOverflow_accepted_eq`), and has expected
   running time at most that of `M` (`rejectOnOverflow_expectedTime_le`).
2. `absorbCap`: the same construction viewed under `M.Safe S w`, preserving the
   entire infinite outcome law (`absorbCap_outcomeLaw_eq`).
3. `constant_space_is_2qcfa`: combines `constant_of_small_budget` with
   `absorbCap` to turn any machine with sub-`log log` worst-case space budget
   into a 1-cell `WorkMachine` with identical outcome law on every word. -/

@[expose] public section
namespace QuantumSpaceGap
namespace WorkMachine
open Matrix MeasureTheory Process ENNReal Finset ComplexOrder CappedInstrument
open scoped Kronecker
noncomputable section

/-! ## Lifting local operators and waves into `register + S` qubits -/

/-- Split a register of `r + S` qubits into the original `r`-qubit register
and the `S`-qubit work tape. -/
def splitBits (r S : ℕ) : Bits (r + S) ≃ Bits r × Bits S where
  toFun v := (fun i => v (Fin.castAdd S i), fun j => v (Fin.natAdd r j))
  invFun p i := if h : i.val < r then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - r, by omega⟩
  left_inv v := by
    funext i
    by_cases h : i.val < r
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      ext
      simp only [Fin.natAdd]
      omega
  right_inv p := by
    ext i
    · simp [Fin.castAdd, i.isLt]
    · simp [Fin.natAdd, show ¬(r + i.val < r) by omega]

/-- Equivalence between `Bits (r + S) × Bool` and `(Bits r × Bits S) × Bool`,
keeping the dummy work-tape qubit untouched. -/
def splitReg (r S : ℕ) : Bits (r + S) × Bool ≃ (Bits r × Bits S) × Bool :=
  Equiv.prodCongr (splitBits r S) (Equiv.refl Bool)

/-- Numbering of the `r + S` register qubits together with the dummy work qubit. -/
def liftEquiv (r S : ℕ) : Bits (r + S) × Bool ≃ Fin (2 ^ (r + S)) × Bool :=
  (splitReg r S).trans (Equiv.prodCongr (basis r S) (Equiv.refl Bool))

/-- Tensor an operator on `2 ^ (r + S)` with the identity on the dummy work qubit. -/
def liftOp (r S : ℕ) : Density (2 ^ (r + S)) →+ LocalOp (r + S) where
  toFun X := (X ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix (liftEquiv r S) (liftEquiv r S)
  map_zero' := by simp only [zero_kronecker, submatrix_zero, Pi.zero_apply]
  map_add' X Y := by simp only [add_kronecker, submatrix_add, Pi.add_apply]

/-- Lift a local operator at work-tape position `p : Fin S` into `LocalOp (r + S)`. -/
def liftAtHead {r S : ℕ} (p : Fin S) (A : LocalOp r) : LocalOp (r + S) :=
  liftOp r S (atHead p A)

private theorem liftOp_square {r S : ℕ} (X : Density (2 ^ (r + S))) :
    (liftOp r S X)ᴴ * liftOp r S X = liftOp r S (Xᴴ * X) := by
  let I : Matrix Bool Bool ℂ := 1
  let e := liftEquiv r S
  change ((X ⊗ₖ I).submatrix e e)ᴴ * (X ⊗ₖ I).submatrix e e = ((Xᴴ * X) ⊗ₖ I).submatrix e e
  rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
    ← mul_kronecker_mul, show Iᴴ * I = I by simp [I]]

theorem liftAtHead_complete {r S o k : ℕ} (p : Fin S) (K : Fin o → Fin k → LocalOp r)
    (h : ∑ a, ∑ b, (K a b)ᴴ * K a b = 1) :
    ∑ a, ∑ b, (liftAtHead p (K a b))ᴴ * liftAtHead p (K a b) = 1 := by
  simp only [liftAtHead, liftOp_square, ← map_sum, atHead_complete p K h]
  change ((1 : Density (2 ^ (r + S))) ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
    (liftEquiv r S) (liftEquiv r S) = 1
  rw [one_kronecker_one, submatrix_one_equiv]

open Classical in
/-- Embed a wave on `r` register qubits plus an `S`-cell tape into a wave on
`r + S` register qubits with an all-zero dummy tape. -/
def liftWave {r S : ℕ} (ψ : Wave r) : Wave (r + S) := fun v x =>
  if x = (fun _ => false) then
    let p := splitBits r S v
    ψ p.1 (Wave.pad p.2)
  else 0

theorem liftWave_zero (r S : ℕ) : liftWave (r := r) (S := S) 0 = 0 := by
  funext v x
  simp [liftWave]

theorem liftWave_start (r S : ℕ) : liftWave (S := S) (Wave.start r) = Wave.start (r + S) := by
  have pad_iff (y : Bits S) : Wave.pad y = (fun _ => false) ↔ y = (fun _ => false) := by
    constructor
    · intro h
      funext i
      simpa [Wave.pad, i.isLt] using congrFun h i.val
    · rintro rfl
      funext i
      simp [Wave.pad]
  have split_iff (v : Bits (r + S)) :
      (splitBits r S v).1 = (fun _ => false) ∧ (splitBits r S v).2 = (fun _ => false) ↔
        v = (fun _ => false) := by
    constructor
    · rintro ⟨h1, h2⟩
      have eq : splitBits r S v = splitBits r S (fun _ => false) := by
        ext i
        · exact congrFun h1 i
        · exact congrFun h2 i
      exact (splitBits r S).injective eq
    · rintro rfl
      exact ⟨rfl, rfl⟩
  funext v x
  simp only [liftWave, Wave.start, pad_iff, split_iff]
  split_ifs <;> simp_all

theorem liftWave_act {r S : ℕ} (ψ : Wave r) (p : Fin S) (A : LocalOp r) :
    (liftWave (S := S) ψ).act 0 (liftAtHead p A) = liftWave (S := S) (ψ.act p.val A) := by
  funext v x
  rw [Wave.act, Fintype.sum_prod_type]
  have term (w : Bits (r + S)) (b : Bool) :
      liftAtHead p A (v, x 0) (w, b) =
        if x 0 = b then
          atHead p A (basis r S (splitBits r S v)) (basis r S (splitBits r S w))
        else 0 := by
    change atHead p A (basis r S (splitBits r S v)) (basis r S (splitBits r S w)) *
      (1 : Matrix Bool Bool ℂ) (x 0) b = _
    simp [Matrix.one_apply]
  simp only [term, ite_mul, zero_mul]
  have sum_b (w : Bits (r + S)) :
      (∑ b : Bool, if x 0 = b then
        atHead p A (basis r S (splitBits r S v)) (basis r S (splitBits r S w)) *
          liftWave (S := S) ψ w (Function.update x 0 b) else 0) =
      atHead p A (basis r S (splitBits r S v)) (basis r S (splitBits r S w)) *
        liftWave (S := S) ψ w x := by
    rw [sum_eq_single_of_mem (x 0) (mem_univ _)]
    · simp
    · intro b _ ne
      simp [ne.symm]
  simp_rw [sum_b]
  by_cases hx : x = (fun _ => false)
  · simp only [liftWave, hx, ↓reduceIte]
    have hmul :
        (∑ w : Bits (r + S),
          atHead p A (basis r S (splitBits r S v)) (basis r S (splitBits r S w)) *
            ψ (splitBits r S w).1 (Wave.pad (splitBits r S w).2)) =
        (atHead p A *ᵥ ψ.restrict S) (basis r S (splitBits r S v)) := by
      rw [mulVec, dotProduct, ← ((splitBits r S).trans (basis r S)).sum_comp]
      refine sum_congr rfl fun w _ => ?_
      simp [Wave.restrict]
    rw [hmul, ← Wave.restrict_act ψ p A]
    simp [Wave.restrict]
  · simp [liftWave, hx]

theorem trace_liftWave {r S : ℕ} (ψ : Wave r) :
    (vecMulVec ((liftWave (S := S) ψ).restrict 1)
      (star ((liftWave (S := S) ψ).restrict 1))).trace =
    (vecMulVec (ψ.restrict S) (star (ψ.restrict S))).trace := by
  rw [trace_vecMulVec, trace_vecMulVec, dotProduct, dotProduct,
    ← (basis (r + S) 1).sum_comp, Fintype.sum_prod_type]
  simp only [Pi.star_apply]
  have zero_pad (b : Bits 1) : Wave.pad b = (fun _ => false) ↔ b = (fun _ => false) := by
    constructor
    · intro h
      funext i
      rw [Fin.eq_zero i]
      simpa [Wave.pad] using congrFun h 0
    · rintro rfl
      funext i
      simp [Wave.pad]
  have sum_inner (v : Bits (r + S)) :
      (∑ b : Bits 1, (liftWave (S := S) ψ).restrict 1 (basis (r + S) 1 (v, b)) *
        star ((liftWave (S := S) ψ).restrict 1 (basis (r + S) 1 (v, b)))) =
      ψ (splitBits r S v).1 (Wave.pad (splitBits r S v).2) *
        star (ψ (splitBits r S v).1 (Wave.pad (splitBits r S v).2)) := by
    rw [sum_eq_single_of_mem (fun _ => false) (mem_univ _)]
    · simp [Wave.restrict, liftWave, zero_pad]
    · intro b _ ne
      simp [Wave.restrict, liftWave, zero_pad, ne]
  simp_rw [sum_inner]
  rw [← ((splitBits r S).trans (basis r S)).sum_comp]
  refine sum_congr rfl fun v _ => ?_
  dsimp only [Equiv.trans_apply, Wave.restrict]
  rw [Equiv.symm_apply_apply]

/-! ## The constant-cap simulator `rejectOnOverflow` -/

variable {α : Type} [Fintype α] (M : WorkMachine α)

/-- Simulate `M` inside a 1-cell `WorkMachine` (2QCFA) by absorbing `M.Config S`
into the finite control and the `S`-qubit work tape into `M.register + S`. Any
transition attempting to move either work head to cell `≥ S` routes directly to
`.reject`. -/
def rejectOnOverflow (S : ℕ) (hS : 1 ≤ S) : WorkMachine α where
  states := M.d S
  alphabet := 1
  outcomes := M.outcomes
  rank := M.rank
  register := M.register + S
  register_pos := Nat.add_pos_left M.register_pos S
  start := M.encode S ((M.start, M.initialOutcome), (⟨0, hS⟩, ⟨0, hS⟩), fun _ => M.blank)
  blank := ⟨0, Nat.zero_lt_one⟩
  initialOutcome := M.initialOutcome
  kraus c s _ a b :=
    let z := (M.encode S).symm c
    liftAtHead z.2.1.2 (M.kraus z.1.1 s (z.2.2 z.2.1.1) a b)
  complete c s _ := liftAtHead_complete _ _ (M.complete _ s _)
  classical c s _ a :=
    let z := (M.encode S).symm c
    let δ := M.instruction s z a
    let i := advance z.2.1.1.val δ.work
    let j := advance z.2.1.2.val δ.quantum
    if h : i < S ∧ j < S then
      { next := match δ.next with
          | .active c' => .active (M.encode S ((c', a), (⟨i, h.1⟩, ⟨j, h.2⟩),
              Function.update z.2.2 z.2.1.1 δ.write))
          | .accept => .accept
          | .reject => .reject
        write := ⟨0, Nat.zero_lt_one⟩
        input := δ.input
        work := .stay
        quantum := .stay }
    else
      { next := .reject
        write := ⟨0, Nat.zero_lt_one⟩
        input := .stay
        work := .stay
        quantum := .stay }
  leftMarker c _ a := by
    dsimp only
    split_ifs
    · exact M.leftMarker _ _ _
    · intro h; cases h
  rightMarker c _ a := by
    dsimp only
    split_ifs
    · exact M.rightMarker _ _ _
    · intro h; cases h

/-! ## Lockstep simulation of finite histories -/

section Sim
variable (S : ℕ) (hS : 1 ≤ S) (w : List α)

/-- `rejectOnOverflow` never moves either work head off cell 0. -/
theorem rejectOnOverflow_run_peak (t : ℕ) (h : Fin t → M.Choice) :
    ((M.rejectOnOverflow S hS).run w t h).work = 0 ∧
    ((M.rejectOnOverflow S hS).run w t h).quantum = 0 ∧
    ((M.rejectOnOverflow S hS).run w t h).peak = 1 := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hw, hq, hp⟩ := ih (fun i => h i.succ)
    set z' := (M.rejectOnOverflow S hS).run w t (fun i => h i.succ)
    change (z'.tick (h 0)).work = 0 ∧ (z'.tick (h 0)).quantum = 0 ∧ (z'.tick (h 0)).peak = 1
    unfold Frame.tick
    split
    · next c _ =>
      have hwork : (z'.command c (h 0)).work = .stay := by
        dsimp only [Frame.command, rejectOnOverflow]
        split_ifs <;> rfl
      have hquant : (z'.command c (h 0)).quantum = .stay := by
        dsimp only [Frame.command, rejectOnOverflow]
        split_ifs <;> rfl
      simp [Frame.next, hwork, hquant, advance, hw, hq, hp]
    · exact ⟨hw, hq, hp⟩
    · exact ⟨hw, hq, hp⟩

/-- `rejectOnOverflow` is a 1-cell `WorkMachine` (a 2QCFA). -/
theorem rejectOnOverflow_space_one (n : ℕ) :
    (M.rejectOnOverflow S hS).worstCaseSpace n ≤ 1 := by
  simp only [worstCaseSpace, essSup_space]
  refine iSup_le fun w => iSup_le fun _ => iSup_le fun k => iSup_le fun hk => ?_
  obtain ⟨t, h, _, rfl⟩ := hk
  rw [(M.rejectOnOverflow_run_peak S hS w t h).2.2]
  exact le_rfl

/-- Exact lockstep relation between a frame of `M` and a frame of `M.rejectOnOverflow S hS`. -/
private def SimRel (z : M.Frame w) (z' : (M.rejectOnOverflow S hS).Frame w) : Prop :=
  if hle : z.peak ≤ S then
    z'.input = z.input ∧
    z'.wave = liftWave (S := S) z.wave ∧
    match z.control with
    | .active c => z'.control = .active (M.encode S (z.pack c hle))
    | .accept => z'.control = .accept
    | .reject => z'.control = .reject
  else
    z'.control = .reject

private theorem rejectOnOverflow_simRel (t : ℕ) (h : Fin t → M.Choice) :
    M.SimRel S hS w (M.run w t h) ((M.rejectOnOverflow S hS).run w t h) := by
  induction t with
  | zero =>
    unfold SimRel
    change if hle : 1 ≤ S then _ else _
    rw [dite_eq_left hS]
    refine ⟨rfl, (liftWave_start M.register S).symm, ?_⟩
    rfl
  | succ t ih =>
    let h' : Fin t → M.Choice := fun i => h i.succ
    let e : M.Choice := h 0
    let z := M.run w t h'
    let z' := (M.rejectOnOverflow S hS).run w t h'
    have hsim : M.SimRel S hS w z z' := ih h'
    have hq0 : z'.quantum = 0 := (M.rejectOnOverflow_run_peak S hS w t h').2.1
    change M.SimRel S hS w (z.tick e) (z'.tick e)
    by_cases hle : z.peak ≤ S
    · unfold SimRel at hsim
      rw [dite_eq_left hle] at hsim
      obtain ⟨hin, hwave, hctrl⟩ := hsim
      cases hc : z.control with
      | active c =>
        rw [hc] at hctrl
        have htick : z.tick e = z.next c e := by simp [Frame.tick, hc]
        have htick' : z'.tick e = z'.next (M.encode S (z.pack c hle)) e := by
          simp [Frame.tick, hctrl]
        rw [htick, htick']
        have hop : z'.operator (M.encode S (z.pack c hle)) e =
            liftAtHead ⟨z.quantum, z.quantum_lt.trans_le hle⟩ (z.operator c e) := by
          simp [Frame.operator, rejectOnOverflow, Frame.pack, hin]
        have hwave_next : (z'.next (M.encode S (z.pack c hle)) e).wave =
            liftWave (S := S) (z.next c e).wave := by
          simp only [Frame.next, hq0, hop, hwave]
          exact liftWave_act z.wave ⟨z.quantum, z.quantum_lt.trans_le hle⟩ (z.operator c e)
        have hcmd : z'.command (M.encode S (z.pack c hle)) e =
            let δ := z.command c e
            let i := advance z.work δ.work
            let j := advance z.quantum δ.quantum
            if hh : i < S ∧ j < S then
              { next := match δ.next with
                  | .active c' => .active (M.encode S ((c', e.1), (⟨i, hh.1⟩, ⟨j, hh.2⟩),
                      Function.update (z.pack c hle).2.2 (z.pack c hle).2.1.1 δ.write))
                  | .accept => .accept
                  | .reject => .reject
                write := ⟨0, Nat.zero_lt_one⟩
                input := δ.input
                work := .stay
                quantum := .stay }
            else
              { next := .reject
                write := ⟨0, Nat.zero_lt_one⟩
                input := .stay
                work := .stay
                quantum := .stay } := by
          simp only [Frame.command, rejectOnOverflow, Equiv.symm_apply_apply, hin]
          rfl
        unfold SimRel
        by_cases hn : (z.next c e).peak ≤ S
        · rw [dite_eq_left hn]
          have hfits : advance z.work (z.command c e).work < S ∧
              advance z.quantum (z.command c e).quantum < S :=
            (z.next_fits c e hle).mp hn
          have hcmd_in : (z'.command (M.encode S (z.pack c hle)) e).input =
              (z.command c e).input := by
            rw [hcmd, dite_eq_left hfits]
          refine ⟨?_, hwave_next, ?_⟩
          · ext
            simp only [Frame.next, hcmd_in, hin]
          · change match (z.command c e).next with
              | .active d => (z'.command (M.encode S (z.pack c hle)) e).next =
                  .active (M.encode S ((z.next c e).pack d hn))
              | .accept => (z'.command (M.encode S (z.pack c hle)) e).next = .accept
              | .reject => (z'.command (M.encode S (z.pack c hle)) e).next = .reject
            rw [hcmd, dite_eq_left hfits]
            cases hnext : (z.command c e).next with
            | active d =>
              dsimp only
              congr 2
              have tape_eq :
                  Function.update (z.pack c hle).2.2 (z.pack c hle).2.1.1 (z.command c e).write =
                    fun i : Fin S => (z.next c e).tape i.val := by
                funext i
                simp [Frame.pack, Frame.next, Function.update_apply, Fin.ext_iff]
              rw [tape_eq]
              rfl
            | accept => rfl
            | reject => rfl
        · rw [dite_eq_right hn]
          have hnot : ¬(advance z.work (z.command c e).work < S ∧
              advance z.quantum (z.command c e).quantum < S) :=
            mt (z.next_fits c e hle).mpr hn
          change (z'.command (M.encode S (z.pack c hle)) e).next = .reject
          rw [hcmd, dite_eq_right hnot]
      | accept =>
        rw [hc] at hctrl
        dsimp only at hctrl
        unfold SimRel
        have hpeak : (z.tick e).peak = z.peak := by simp [Frame.tick, hc]
        rw [dite_eq_left (hpeak.le.trans hle)]
        refine ⟨by simp [Frame.tick, hc, hctrl, hin], ?_, ?_⟩
        · simp [Frame.tick, hc, hctrl, liftWave_zero]; rfl
        · simp [Frame.tick, hc, hctrl]
      | reject =>
        rw [hc] at hctrl
        dsimp only at hctrl
        unfold SimRel
        have hpeak : (z.tick e).peak = z.peak := by simp [Frame.tick, hc]
        rw [dite_eq_left (hpeak.le.trans hle)]
        refine ⟨by simp [Frame.tick, hc, hctrl, hin], ?_, ?_⟩
        · simp [Frame.tick, hc, hctrl, liftWave_zero]; rfl
        · simp [Frame.tick, hc, hctrl]
    · unfold SimRel at hsim ⊢
      rw [dite_eq_right hle] at hsim
      have hbad : ¬(z.tick e).peak ≤ S := fun hn => hle ((z.peak_le_tick e).trans hn)
      rw [dite_eq_right hbad]
      simp [Frame.tick, hsim]

/-- On any history that stays within `S` work cells, the frame masses match. -/
private theorem rejectOnOverflow_mass_eq (t : ℕ) (h : Fin t → M.Choice)
    (hle : (M.run w t h).peak ≤ S) :
    ((M.rejectOnOverflow S hS).run w t h).mass = (M.run w t h).mass := by
  have hsim := M.rejectOnOverflow_simRel S hS w t h
  unfold SimRel at hsim
  rw [dite_eq_left hle] at hsim
  have hp1 := (M.rejectOnOverflow_run_peak S hS w t h).2.2
  unfold Frame.mass
  rw [hp1, hsim.2.1]
  have htr1 := trace_liftWave (S := S) (M.run w t h).wave
  have htr2 := Wave.trace_restrict_eq (M.run_supported w t h) hle
  exact congrArg Complex.re (htr1.trans htr2.symm)

/-! ## Acceptance probability and expected running time -/

private theorem outcomeLaw_acceptedWith_eq (M' : WorkMachine α) (w : List α)
    {Q : M'.Frame w → Prop} (inv : M'.ShapeInvariant w Q) :
    M'.outcomeLaw w (M'.acceptedWith w Q) =
      ⨆ T, ENNReal.ofReal (∑ t ∈ range T, M'.acceptMassWith w Q t) :=
  le_antisymm (acceptedWith_le inv) (iSup_le fun T => sum_le_acceptedWith Q T)

/-- `rejectOnOverflow` accepts with the exact probability that `M` accepts
within `S` work cells. -/
theorem rejectOnOverflow_accepted_eq :
    (M.rejectOnOverflow S hS).outcomeLaw w ((M.rejectOnOverflow S hS).accepted w) =
      M.outcomeLaw w (M.acceptedWithin w S) := by
  unfold accepted acceptedWithin
  rw [outcomeLaw_acceptedWith_eq _ w (true_invariant _ w),
    outcomeLaw_acceptedWith_eq _ w (peak_invariant _ w S)]
  refine iSup_congr fun T => congrArg ENNReal.ofReal (sum_congr rfl fun t _ => ?_)
  unfold acceptMassWith
  refine sum_congr rfl fun h _ => ?_
  have hsim := M.rejectOnOverflow_simRel S hS w t h
  unfold SimRel at hsim
  by_cases hle : (M.run w t h).peak ≤ S
  · rw [dite_eq_left hle] at hsim
    have hmass := M.rejectOnOverflow_mass_eq S hS w t h hle
    cases hc : (M.run w t h).control with
    | active c =>
      rw [hc] at hsim
      simp [hsim.2.2, Control.accepting]
    | accept =>
      rw [hc] at hsim
      simp [hsim.2.2, Control.accepting, hle, hmass]
    | reject =>
      rw [hc] at hsim
      simp [hsim.2.2, Control.accepting]
  · rw [dite_eq_right hle] at hsim
    simp [hsim, Control.accepting, hle]

/-- `rejectOnOverflow` never increases the expected running time. -/
theorem rejectOnOverflow_expectedTime_le :
    (M.rejectOnOverflow S hS).expectedTime w ≤ M.expectedTime w := by
  rw [expectedTime_eq, expectedTime_eq]
  refine tsum_le_tsum fun t => ENNReal.ofReal_le_ofReal ?_
  unfold aliveMass
  refine sum_le_sum fun h _ => ?_
  have hsim := M.rejectOnOverflow_simRel S hS w t h
  unfold SimRel at hsim
  by_cases hle : (M.run w t h).peak ≤ S
  · rw [dite_eq_left hle] at hsim
    have hmass := M.rejectOnOverflow_mass_eq S hS w t h hle
    cases hc : (M.run w t h).control with
    | active c =>
      rw [hc] at hsim
      simp [hsim.2.2, Control.running, hmass]
    | accept =>
      rw [hc] at hsim
      simp [hsim.2.2, Control.running]
    | reject =>
      rw [hc] at hsim
      simp [hsim.2.2, Control.running]
  · rw [dite_eq_right hle] at hsim
    simp only [hsim, Control.running, Bool.false_eq_true, ↓reduceIte]
    exact ite_nonneg (Frame.mass_nonneg _) le_rfl

end Sim

/-! ## Exact law preservation under `Safe` and `constant_space_is_2qcfa` -/

/-- Absorb a constant space cap `S ≥ 1` into the finite control and fixed
register. Alias of `rejectOnOverflow`; when `M.Safe S w`, the full infinite
outcome law is preserved (`absorbCap_outcomeLaw_eq`). -/
def absorbCap (S : ℕ) (hS : 1 ≤ S) : WorkMachine α :=
  M.rejectOnOverflow S hS

private theorem wave_zero_of_overflow (S : ℕ) (hS : 1 ≤ S) (w : List α)
    (safe : M.Safe S w) (t : ℕ) (h : Fin t → M.Choice) (hgt : S < (M.run w t h).peak) :
    ((M.rejectOnOverflow S hS).run w t h).wave = 0 := by
  cases t with
  | zero =>
    have : (M.run w 0 h).peak = 1 := rfl
    omega
  | succ t =>
    let h' : Fin t → M.Choice := fun i => h i.succ
    let e : M.Choice := h 0
    have hsim := M.rejectOnOverflow_simRel S hS w t h'
    have hq0 : ((M.rejectOnOverflow S hS).run w t h').quantum = 0 :=
      (M.rejectOnOverflow_run_peak S hS w t h').2.1
    set z := M.run w t h'
    set z' := (M.rejectOnOverflow S hS).run w t h'
    have hz_zero : (M.run w (t + 1) h).wave = 0 := by
      by_contra nz
      exact hgt.not_ge ((M.safe_iff_histories w hS).mp safe (t + 1) h nz)
    change (z'.tick e).wave = 0
    by_cases hle : z.peak ≤ S
    · unfold SimRel at hsim
      rw [dite_eq_left hle] at hsim
      obtain ⟨hin, hwave, hctrl⟩ := hsim
      cases hc : z.control with
      | active c =>
        rw [hc] at hctrl
        dsimp only at hctrl
        have hop : z'.operator (M.encode S (z.pack c hle)) e =
            liftAtHead ⟨z.quantum, z.quantum_lt.trans_le hle⟩ (z.operator c e) := by
          simp [Frame.operator, rejectOnOverflow, Frame.pack, hin]
        have hwave_tick : (z'.tick e).wave = liftWave (S := S) (z.tick e).wave := by
          simp only [Frame.tick, hc, hctrl, Frame.next, hq0, hop, hwave]
          exact liftWave_act z.wave ⟨z.quantum, z.quantum_lt.trans_le hle⟩ (z.operator c e)
        have htick_zero : (z.tick e).wave = 0 := hz_zero
        rw [hwave_tick, htick_zero, liftWave_zero]
        rfl
      | accept =>
        rw [hc] at hctrl
        dsimp only at hctrl
        simp [Frame.tick, hctrl]
      | reject =>
        rw [hc] at hctrl
        dsimp only at hctrl
        simp [Frame.tick, hctrl]
    · unfold SimRel at hsim
      rw [dite_eq_right hle] at hsim
      simp [Frame.tick, hsim]

private theorem mass_eq_zero_of_wave_zero {M' : WorkMachine α} {w : List α}
    (z : M'.Frame w) (hz : z.wave = 0) : z.mass = 0 := by
  simp [Frame.mass, hz, Wave.restrict, vecMulVec, Matrix.trace]

private theorem stepWeight_absorbCap_eq (S : ℕ) (hS : 1 ≤ S) (w : List α)
    (safe : M.Safe S w) (l : List (Option M.Choice)) (x : Option M.Choice) :
    (M.absorbCap S hS).stepWeight w l x = M.stepWeight w l x := by
  have classify :
      (∃ (t : ℕ) (h : Fin t → M.Choice), l = List.ofFn fun i => some (h i)) ∨
        (M.listRun w l = none ∧ (M.absorbCap S hS).listRun w l = none) := by
    induction l with
    | nil => exact Or.inl ⟨0, Fin.elim0, rfl⟩
    | cons y l' ih =>
      cases y with
      | none => exact Or.inr ⟨rfl, rfl⟩
      | some e =>
        rcases ih with ⟨t, h, rfl⟩ | ⟨h1, h2⟩
        · refine Or.inl ⟨t + 1, Fin.cons e h, ?_⟩
          rw [List.ofFn_succ]
          rfl
        · exact Or.inr ⟨by simp [listRun, h1], by simp [listRun, h2]⟩
  rcases classify with ⟨t, h, rfl⟩ | ⟨h1, h2⟩
  · unfold stepWeight
    rw [listRun_ofFn]
    erw [listRun_ofFn]
    set z := M.run w t h
    set z' := (M.absorbCap S hS).run w t h
    by_cases hle : z.peak ≤ S
    · have hmass : z'.mass = z.mass := M.rejectOnOverflow_mass_eq S hS w t h hle
      have hsim := M.rejectOnOverflow_simRel S hS w t h
      unfold SimRel at hsim
      rw [dite_eq_left hle] at hsim
      have hhalt : z'.haltMass = z.haltMass := by
        have hctrl : match z.control with
            | .active c => z'.control = .active (M.encode S (z.pack c hle))
            | .accept => z'.control = .accept
            | .reject => z'.control = .reject := hsim.2.2
        unfold Frame.haltMass
        cases hc : z.control with
        | active c =>
          rw [hc] at hctrl
          dsimp only at hctrl
          simp [hctrl]
        | accept =>
          rw [hc] at hctrl
          dsimp only at hctrl
          simp [hctrl, hmass]
        | reject =>
          rw [hc] at hctrl
          dsimp only at hctrl
          simp [hctrl, hmass]
      cases x with
      | none => simp only [hmass, hhalt]
      | some e =>
        have hweight : z'.weight e = z.weight e := by
          rw [← z'.tick_mass ((M.absorbCap S hS).run_supported w t h) e,
            ← z.tick_mass (M.run_supported w t h) e]
          have hrun : z.tick e = M.run w (t + 1) (Fin.cons e h) := by
            simp [run, z]
          have hrun' : z'.tick e = (M.absorbCap S hS).run w (t + 1) (Fin.cons e h) := by
            let f : Fin (t + 1) → M.Choice := Fin.cons e h
            have h0 : f 0 = e := by simp [f]
            have hs : (fun i : Fin t => f i.succ) = h := by funext i; simp [f]
            change z'.tick e = ((M.absorbCap S hS).run w t fun i => f i.succ).tick (f 0)
            rw [h0, hs]
          rw [hrun, hrun']
          by_cases hn : (M.run w (t + 1) (Fin.cons e h)).peak ≤ S
          · exact M.rejectOnOverflow_mass_eq S hS w (t + 1) (Fin.cons e h) hn
          · have hgt : S < (M.run w (t + 1) (Fin.cons e h)).peak := lt_of_not_ge hn
            have hz0 : (M.run w (t + 1) (Fin.cons e h)).wave = 0 := by
              by_contra nz
              exact hgt.not_ge ((M.safe_iff_histories w hS).mp safe (t + 1) (Fin.cons e h) nz)
            have hz0' : ((M.absorbCap S hS).run w (t + 1) (Fin.cons e h)).wave = 0 :=
              M.wave_zero_of_overflow S hS w safe (t + 1) (Fin.cons e h) hgt
            rw [mass_eq_zero_of_wave_zero _ hz0, mass_eq_zero_of_wave_zero _ hz0']
        simp only [hmass, hweight]
    · have hgt : S < z.peak := lt_of_not_ge hle
      have hz0 : z.wave = 0 := by
        by_contra nz
        exact hgt.not_ge ((M.safe_iff_histories w hS).mp safe t h nz)
      have hz0' : z'.wave = 0 := M.wave_zero_of_overflow S hS w safe t h hgt
      have hm0 : z.mass = 0 := mass_eq_zero_of_wave_zero z hz0
      have hm0' : z'.mass = 0 := mass_eq_zero_of_wave_zero z' hz0'
      cases x <;> simp only [hm0, hm0', ↓reduceIte]
  · unfold stepWeight
    rw [h1, h2]
    cases x <;> rfl

/-- Exact distribution equality: when `M.Safe S w`, `M.absorbCap S hS` has the
exact same infinite outcome law on `w` as `M`. -/
theorem absorbCap_outcomeLaw_eq (S : ℕ) (hS : 1 ≤ S) (w : List α) (safe : M.Safe S w) :
    (M.absorbCap S hS).outcomeLaw w = M.outcomeLaw w := by
  have hstep : (M.absorbCap S hS).stepLaw w = M.stepLaw w := by
    funext l
    ext x
    change ENNReal.ofReal ((M.absorbCap S hS).stepWeight w l x) =
      ENNReal.ofReal (M.stepWeight w l x)
    rw [M.stepWeight_absorbCap_eq S hS w safe l x]
  change (Process.law ((M.absorbCap S hS).stepLaw w) none).map M.forget =
    (Process.law (M.stepLaw w) none).map M.forget
  rw [hstep]
  rfl

/-- **Constant space = 2QCFA:** any `WorkMachine` whose worst-case space is
bounded by a nondecreasing budget `s` that is not `Ω(log log n)` is simulated
with identical infinite outcome law on every word by a 1-cell `WorkMachine`
(`worstCaseSpace n ≤ 1`). -/
theorem constant_space_is_2qcfa {s : ℕ → ℕ} (mono : Monotone s) (A B : ℕ)
    (budget : ∀ n, M.worstCaseSpace n ≤ (A * s n + B : ℕ))
    (small : ∀ L : ℕ, 0 < L → ∀ N : ℕ, ∃ n ≥ N, L * s n < Nat.log 2 (Nat.log 2 n)) :
    ∃ (S : ℕ) (hS : 1 ≤ S),
      (∀ n, (M.absorbCap S hS).worstCaseSpace n ≤ 1) ∧
      ∀ w, (M.absorbCap S hS).outcomeLaw w = M.outcomeLaw w := by
  have safe_of_le (w : List α) (S : ℕ) (hS : 1 ≤ S) (le : M.worstCaseSpace w.length ≤ S) :
      M.Safe S w := by
    rw [M.safe_iff_histories w hS]
    intro t h nz
    have hk : (M.run w t h).peak ∈ M.historyPeaks w := ⟨t, h, nz, rfl⟩
    have hpk : ((M.run w t h).peak : ℕ∞) ≤ M.worstCaseSpace w.length := by
      simp only [worstCaseSpace, essSup_space]
      exact le_iSup_of_le w (le_iSup_of_le rfl (le_iSup₂_of_le _ hk le_rfl))
    exact Nat.cast_le.mp (hpk.trans le)
  obtain ⟨S, hS, hsafe⟩ := M.collapse mono A B (fun w S hS le =>
    safe_of_le w S hS ((budget w.length).trans (Nat.cast_le.mpr le))) small
  exact ⟨S, hS, fun n => M.rejectOnOverflow_space_one S hS n,
    fun w => M.absorbCap_outcomeLaw_eq S hS w (hsafe w)⟩

end
end WorkMachine
end QuantumSpaceGap
