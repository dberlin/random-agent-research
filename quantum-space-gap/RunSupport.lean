module
public import WorkGap

/-! Finite histories on semi-infinite tapes. We refine each measured outcome
by its Kraus index, so that one history carries an unnormalized vector. Only
the measured outcome is visible to the classical control. -/

@[expose] public section
namespace QuantumSpaceGap.WorkMachine
open Matrix CappedInstrument Finset ComplexOrder
noncomputable section

/-- Amplitudes in the computational basis of the register and the whole tape. -/
abbrev Wave (r : ℕ) := Bits r → (ℕ → Bool) → ℂ

namespace Wave
variable {r S : ℕ}

open Classical in
def start (r : ℕ) : Wave r := fun u x =>
  if u = (fun _ => false) ∧ x = (fun _ => false) then 1 else 0

/-- Only the scanned bit and register vary in this sum. -/
def act (ψ : Wave r) (p : ℕ) (A : LocalOp r) : Wave r := fun u x =>
  ∑ v : Bits r × Bool, A (u, x p) v * ψ v.1 (Function.update x p v.2)

def Supported (ψ : Wave r) (S : ℕ) : Prop := ∀ u x, ψ u x ≠ 0 → ∀ i ≥ S, x i = false

theorem start_supported (r : ℕ) : (start r).Supported 1 := by
  intro u x h i _
  unfold start at h
  split at h
  · next e => rw [e.2]
  · contradiction

theorem Supported.act {ψ : Wave r} (h : ψ.Supported S) {p : ℕ} (hp : p < S)
    (A : LocalOp r) {T : ℕ} (le : S ≤ T) : (ψ.act p A).Supported T := by
  intro u x hx i hi
  by_contra ne
  apply hx
  apply sum_eq_zero
  intro v _
  have z : ψ v.1 (Function.update x p v.2) = 0 := by
    by_contra nz
    exact ne (by simpa [Function.update_of_ne (show i ≠ p by omega)] using h _ _ nz i (by omega))
  rw [z, mul_zero]

def pad (x : Bits S) (i : ℕ) : Bool := if h : i < S then x ⟨i,h⟩ else false

private theorem pad_update (x : Bits S) (p : Fin S) (b : Bool) :
    pad (Function.update x p b) = Function.update (pad x) p.val b := by
  funext i
  by_cases hi : i < S
  · simp [pad, hi, Function.update_apply, Fin.ext_iff]
  · simp [pad, hi, Function.update_of_ne (show i ≠ p.val by omega)]

/-- Read off the vector in the all-zero tail sector. -/
def restrict (ψ : Wave r) (S : ℕ) (i : Fin (2 ^ (r + S))) : ℂ :=
  let z := (basis r S).symm i
  ψ z.1 (pad z.2)

theorem restrict_ne_zero {ψ : Wave r} (h : ψ.Supported S) : ψ.restrict S ≠ 0 ↔ ψ ≠ 0 := by
  constructor
  · rintro ne rfl; exact ne rfl
  · intro ne z
    apply ne
    funext u x
    by_contra nz
    have hx : pad (fun i : Fin S => x i.val) = x := by
      funext i
      unfold pad
      split
      · rfl
      · exact (h u x nz i (by omega)).symm
    have e := congrFun z (basis r S (u, fun i => x i.val))
    exact nz (by simpa only [restrict, Equiv.symm_apply_apply, hx, Pi.zero_apply] using e)

private theorem unfocus (p : Fin S) (x : Bits S) (v : Bits r × Bool) :
    (focus r p).symm (v, fun i => x i.val) =
      basis r S (v.1, Function.update x p v.2) := by
  apply (focus r p).injective
  rw [Equiv.apply_symm_apply]
  simp [focus]
  funext i
  exact (Function.update_of_ne i.property _ _).symm

/-- Intertwining with the actual tensor-product operator, even for an
entangled input. No assumption about compatibility of two caps is needed. -/
theorem restrict_act (ψ : Wave r) (p : Fin S) (A : LocalOp r) :
    (ψ.act p.val A).restrict S = atHead p A *ᵥ ψ.restrict S := by
  funext i
  obtain ⟨⟨u,x⟩,rfl⟩ := (basis r S).surjective i
  rw [mulVec, dotProduct, ← (focus r p).symm.sum_comp, Fintype.sum_prod_type]
  simp only [restrict, Equiv.symm_apply_apply, act]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single_of_mem (fun i : {i // i ≠ p} => x i.val) (mem_univ _)]
  · rw [unfocus, atHead_apply, Equiv.symm_apply_apply, pad_update]
    have off : (fun i : {i // i ≠ p} => Function.update x p v.2 i.val) = fun i => x i.val :=
      funext fun i => Function.update_of_ne i.property _ _
    simp [pad, p.isLt, off]
  · intro y _ ne
    change (_ * (1 : Matrix (Rest p) (Rest p) ℂ) (focus r p (basis r S (u,x))).2
      (focus r p ((focus r p).symm (v,y))).2) * _ = 0
    simp [focus, Ne.symm ne]

/-- Changing the extent of the explicitly stored, zero-filled tail does
not change the squared norm. -/
theorem trace_restrict_eq {ψ : Wave r} (hs : ψ.Supported S) {T : ℕ} (le : S ≤ T) :
    (vecMulVec (ψ.restrict S) (star (ψ.restrict S))).trace =
    (vecMulVec (ψ.restrict T) (star (ψ.restrict T))).trace := by
  let extend (x : Bits S) : Bits T := fun i => pad x i.val
  have ext_pad (x : Bits S) : pad (extend x) = pad x := by
    funext i
    by_cases hi : i < T
    · exact dite_eq_left hi
    · simp [pad, hi, show ¬i < S by omega]
  have inj : Function.Injective extend := by
    intro x y eq
    funext i
    simpa [extend, pad, i.isLt] using congrFun eq (⟨i.val,i.isLt.trans_le le⟩ : Fin T)
  let emb := (basis r T) ∘ Prod.map (id : Bits r → Bits r) extend ∘ (basis r S).symm
  have embed : Function.Injective emb :=
    (basis r T).injective.comp ((Function.injective_id.prodMap inj).comp (basis r S).symm.injective)
  rw [trace_vecMulVec, trace_vecMulVec, dotProduct, dotProduct]
  apply Fintype.sum_of_injective emb embed
  · intro i out
    obtain ⟨⟨u,x⟩,rfl⟩ := (basis r T).surjective i
    have hz : ψ u (pad x) = 0 := by
      by_contra nz
      apply out
      let y : Bits S := fun j => x ⟨j.val,j.isLt.trans_le le⟩
      have eq : extend y = x := by
        funext j
        by_cases hj : j.val < S
        · simp [extend, pad, hj, y]
        · simpa [extend, pad, j.isLt, hj] using (hs u (pad x) nz j.val (by omega)).symm
      exact ⟨basis r S (u,y), by simp [emb, eq]⟩
    simp [restrict, hz]
  · intro i
    simp [emb, restrict, ext_pad]

end Wave

variable {α : Type} [Fintype α] (M : WorkMachine α) (w : List α)

/-- The peak includes the initial cells and the destination of a halting move. -/
structure Frame where
  control : Control M.states
  last : Fin M.outcomes
  input : Position w
  work : ℕ
  quantum : ℕ
  tape : ℕ → Fin M.alphabet
  wave : Wave M.register
  peak : ℕ
  work_lt : work < peak
  quantum_lt : quantum < peak

def initialFrame : M.Frame w where
  control := .active M.start
  last := M.initialOutcome
  input := 0
  work := 0
  quantum := 0
  tape _ := M.blank
  wave := Wave.start M.register
  peak := 1
  work_lt := Nat.zero_lt_one
  quantum_lt := Nat.zero_lt_one

abbrev Choice := Fin M.outcomes × Fin M.rank

namespace Frame
variable {M w} (z : M.Frame w) (c : Fin M.states) (e : M.Choice)

def command := M.classical c (Tape.symbol w z.input.val) (z.tape z.work) e.1

def operator := M.kraus c (Tape.symbol w z.input.val) (z.tape z.work) e.1 e.2

theorem input_lt : advance z.input.val (z.command c e).input < w.length + 2 := by
  cases h : (z.command c e).input with
  | left => simp only [advance]; omega
  | stay => exact z.input.isLt
  | right =>
    simp only [advance]
    by_contra bad
    have hi : z.input.val = w.length + 1 := by omega
    unfold command at h
    rw [hi, Tape.symbol, List.getElem?_eq_none (by omega)] at h
    exact M.rightMarker _ _ _ h

def next : M.Frame w :=
  let δ := z.command c e
  let i := advance z.work δ.work
  let j := advance z.quantum δ.quantum
  { control := δ.next
    last := e.1
    input := ⟨_, z.input_lt c e⟩
    work := i
    quantum := j
    tape := Function.update z.tape z.work δ.write
    wave := z.wave.act z.quantum (z.operator c e)
    peak := max z.peak (max (i+1) (j+1))
    work_lt := by omega
    quantum_lt := by omega }

/-- A halting move is counted, but any strict extension has zero amplitude. -/
def tick : M.Frame w :=
  match z.control with
  | .active d => z.next d e
  | .accept | .reject => { z with wave := 0 }

theorem peak_le_tick : z.peak ≤ (z.tick e).peak := by
  unfold tick
  split
  · exact le_max_left _ _
  · exact le_rfl
  · exact le_rfl

theorem wave_ne_of_tick (h : (z.tick e).wave ≠ 0) : z.wave ≠ 0 := by
  intro hz
  apply h
  unfold tick
  split
  · funext u x
    simp [next, Wave.act, hz]
  · rfl
  · rfl

end Frame

/-- The latest pair is at index zero. This convention makes deletion of
one step literal restriction to the successor indices. -/
def run : (t : ℕ) → (Fin t → M.Choice) → M.Frame w
  | 0, _ => M.initialFrame w
  | t+1, h => (run t (fun i => h i.succ)).tick (h 0)

theorem run_supported (t : ℕ) (h : Fin t → M.Choice) :
    (M.run w t h).wave.Supported (M.run w t h).peak := by
  induction t with
  | zero => exact Wave.start_supported _
  | succ t ih =>
    let z := M.run w t (fun i => h i.succ)
    have hs : z.wave.Supported z.peak := ih _
    rw [run]
    change (z.tick _).wave.Supported (z.tick _).peak
    unfold Frame.tick
    split
    · exact hs.act z.quantum_lt _ (le_max_left _ _)
    · exact fun _ _ ne => (ne rfl).elim
    · exact fun _ _ ne => (ne rfl).elim

/-! ## Splitting the finite dynamics into individual histories -/

private def pureState {q : ℕ} (v : Fin q → ℂ) : Density q := vecMulVec v (star v)

private theorem pure_act {q : ℕ} (A : Density q) (v : Fin q → ℂ) :
    A * pureState v * Aᴴ = pureState (A *ᵥ v) := by
  rw [pureState, pureState, mul_vecMulVec, vecMulVec_mul, star_mulVec]

private theorem pure_start (r S : ℕ) :
    pureState ((Wave.start r).restrict S) = zeroState r S := by
  have pad_iff (x : Bits S) : Wave.pad x = (fun _ => false) ↔ x = (fun _ => false) := by
    constructor
    · intro h
      funext i
      simpa [Wave.pad, i.isLt] using congrFun h i.val
    · rintro rfl
      funext i
      simp [Wave.pad]
  have start_eq (i : Fin (2 ^ (r+S))) : (Wave.start r).restrict S i =
      if i = basis r S (fun _ => false, fun _ => false) then 1 else 0 := by
    obtain ⟨⟨u,x⟩,rfl⟩ := (basis r S).surjective i
    simp [Wave.restrict, Wave.start, pad_iff]
  ext i j
  simp only [pureState, vecMulVec_apply, Pi.star_apply, start_eq, zeroState, diagonal_apply]
  split_ifs <;> simp_all

section Split
omit [Fintype α]
variable {d q o k : ℕ} {w : List α} (C : CappedInstrument α d q o k)

private def atSite (i : Position w) (c : Fin d) (X : Density q) :
    Position w → Ensemble d q := fun j b => if j = i then if b = c then X else 0 else 0

private def arrives (i j : Position w) (b : Fin d) (r : Action d) : Prop :=
  match r with
  | .move .left c => j.val + 1 = i.val ∧ b = c
  | .move .stay c => j.val = i.val ∧ b = c
  | .move .right c => j.val = i.val + 1 ∧ b = c
  | .exit | .halt => False

private theorem split_routed (s : Cell α) (r : Action d) (c : Fin d) (v : Fin q → ℂ) :
    C.routed s r (fun b => if b = c then pureState v else 0) =
      ∑ a, ∑ l, if C.route s c a = r then pureState (C.kraus s c a l *ᵥ v) else 0 := by
  change (∑ b, ∑ a, if C.route s b a = r then
    C.branch s b a (if b = c then pureState v else 0) else 0) = _
  rw [sum_eq_single_of_mem c (mem_univ _)]
  · simp only [ite_true, branch, LinearMap.coe_mk, AddHom.coe_mk, pure_act,
      sum_ite_irrel, sum_const_zero]
  · intro b _ ne
    simp [ne]

private theorem atSite_self (i : Position w) (c : Fin d) (X : Density q) :
    atSite i c X i = fun b => if b = c then X else 0 := by funext b; simp [atSite]

private theorem ite_sum {ι A : Type} [Fintype ι] [AddCommMonoid A] (p : Prop) [Decidable p]
    (f : ι → A) : (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  simp only [sum_ite_irrel, sum_const_zero]

open Classical in
private theorem step_atSite (i j : Position w) (c b : Fin d) (v : Fin q → ℂ) :
    C.step w (atSite i c (pureState v)) j b =
      ∑ a, ∑ l, if arrives i j b (C.route (Tape.symbol w i.val) c a) then
        pureState (C.kraus (Tape.symbol w i.val) c a l *ᵥ v) else 0 := by
  rw [step, Finset.sum_apply, sum_eq_single_of_mem i (mem_univ _)]
  · simp only [Pi.add_apply, ite_apply, Pi.zero_apply, atSite_self, send,
      LinearMap.pi_apply, split_routed, ite_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro l _
    cases C.route (Tape.symbol w i.val) c a with
    | move m c =>
      cases m <;> simp [arrives, eq_comm (a := c) (b := b), ← ite_and] <;> congr 1
    | exit | halt => simp [arrives]
  · intro p _ ne
    have z : atSite i c (pureState v) p = 0 := by funext x; simp [atSite, ne]
    simp [z]

private def flux (X : Position w → Ensemble d q) : ℝ :=
  ∑ i, C.exitTrace (Tape.symbol w i.val) (X i)

private theorem flux_atSite (i : Position w) (c : Fin d) (v : Fin q → ℂ) :
    flux C (atSite i c (pureState v)) =
      ∑ a, ∑ l, if C.route (Tape.symbol w i.val) c a = .exit then
        (pureState (C.kraus (Tape.symbol w i.val) c a l *ᵥ v)).trace.re else 0 := by
  rw [flux, sum_eq_single_of_mem i (mem_univ _)]
  · change (C.routed _ .exit (atSite i c (pureState v) i)).trace.re = _
    simp only [atSite_self, split_routed, trace_sum, Complex.re_sum,
      apply_ite Matrix.trace, trace_zero, apply_ite Complex.re, Complex.zero_re]
  · intro p _ ne
    have z : atSite i c (pureState v) p = 0 := by funext x; simp [atSite, ne]
    rw [z, map_zero]

private theorem step_sum {ι : Type} [Fintype ι] (X : ι → Position w → Ensemble d q) :
    C.step w (∑ i, X i) = ∑ i, C.step w (X i) := by
  funext j
  simp only [step, Finset.sum_apply, map_sum]
  rw [sum_comm (γ := ι)]
  apply sum_congr rfl
  intro i _
  simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero]

private theorem step_zero : C.step w 0 = 0 := by funext j; simp [step]

end Split

namespace Frame
variable {M w} (z : M.Frame w) {S : ℕ} (c : Fin M.states) (e : M.Choice)

private def pack (h : z.peak ≤ S) : M.Config S :=
  ((c,z.last), (⟨z.work,z.work_lt.trans_le h⟩, ⟨z.quantum,z.quantum_lt.trans_le h⟩),
    fun i => z.tape i.val)

private def deposit (S : ℕ) : Position w → Ensemble (M.d S) (M.q S) :=
  if h : z.peak ≤ S then
    match z.control with
    | .active d => atSite z.input (M.encode S (z.pack d h)) (pureState (z.wave.restrict S))
    | .accept | .reject => 0
  else 0

private theorem next_fits (h : z.peak ≤ S) :
    (z.next c e).peak ≤ S ↔ advance z.work (z.command c e).work < S ∧
      advance z.quantum (z.command c e).quantum < S := by
  simp only [next, max_le_iff, h, true_and, Nat.succ_le_iff]

private theorem next_wave (hS : 1 ≤ S) (h : z.peak ≤ S) :
    (M.cap S hS).kraus (Tape.symbol w z.input.val) (M.encode S (z.pack c h)) e.1 e.2 *ᵥ
      z.wave.restrict S = (z.next c e).wave.restrict S := by
  unfold pack
  rw [M.cap_kraus]
  exact (z.wave.restrict_act ⟨z.quantum, z.quantum_lt.trans_le h⟩ (z.operator c e)).symm

private theorem route_eq (hS : 1 ≤ S) (h : z.peak ≤ S) :
    (M.cap S hS).route (Tape.symbol w z.input.val) (M.encode S (z.pack c h)) e.1 =
      if hn : (z.next c e).peak ≤ S then
        match (z.command c e).next with
        | .active d => .move (z.command c e).input (M.encode S ((z.next c e).pack d hn))
        | .accept | .reject => .halt
      else .exit := by
  have eq : M.instruction (Tape.symbol w z.input.val) (z.pack c h) e.1 = z.command c e := rfl
  simp only [cap, Equiv.symm_apply_apply, route, eq, show (z.pack c h).2.1.1.val = z.work from rfl,
    show (z.pack c h).2.1.2.val = z.quantum from rfl]
  by_cases hn : (z.next c e).peak ≤ S
  · rw [dite_eq_left hn, dite_eq_left ((z.next_fits c e h).mp hn)]
    cases (z.command c e).next with
    | active d =>
      have tape_eq : Function.update (z.pack c h).2.2 (z.pack c h).2.1.1 (z.command c e).write =
          fun i : Fin S => (z.next c e).tape i.val := by
        funext i
        simp [pack, next, Function.update_apply, Fin.ext_iff]
      rw [tape_eq]
      rfl
    | accept | reject => rfl
  · rw [dite_eq_right hn, dite_eq_right (mt (z.next_fits c e h).mpr hn)]

private theorem moves (j : Position w) (b b' : Fin (M.d S)) :
    arrives z.input j b (.move (z.command c e).input b') ↔ j = (z.next c e).input ∧ b = b' := by
  have left : (z.command c e).input = .left → z.input.val ≠ 0 := by
    intro hl hz
    unfold command at hl
    rw [hz, Tape.symbol] at hl
    exact M.leftMarker _ _ _ hl
  rw [Fin.ext_iff]
  change _ ↔ j.val = advance z.input.val (z.command c e).input ∧ _
  cases hm : (z.command c e).input <;> simp only [arrives, advance]
  have := left hm
  omega

open Classical in
private theorem deposit_next (hS : 1 ≤ S) (h : z.peak ≤ S) (j : Position w) (b : Fin (M.d S)) :
    (if arrives z.input j b
        ((M.cap S hS).route (Tape.symbol w z.input.val) (M.encode S (z.pack c h)) e.1) then
      pureState ((M.cap S hS).kraus (Tape.symbol w z.input.val)
        (M.encode S (z.pack c h)) e.1 e.2 *ᵥ z.wave.restrict S) else 0) =
      (z.next c e).deposit S j b := by
  rw [z.next_wave c e hS h, z.route_eq c e hS h, deposit]
  by_cases hn : (z.next c e).peak ≤ S
  · rw [dite_eq_left hn, dite_eq_left hn]
    have ctrl : (z.next c e).control = (z.command c e).next := rfl
    rw [ctrl]
    cases (z.command c e).next with
    | active d => simp only [z.moves, atSite, ite_and]
    | accept | reject => simp [arrives]
  · simp [hn, arrives]

private theorem step_deposit (hS : 1 ≤ S) :
    (M.cap S hS).step w (z.deposit S) = ∑ e : M.Choice, (z.tick e).deposit S := by
  by_cases h : z.peak ≤ S
  · rw [deposit, dite_eq_left h]
    cases hc : z.control with
    | active d =>
      funext j b
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_apply, tick, hc]
      erw [step_atSite]
      exact sum_congr rfl fun a _ => sum_congr rfl fun l _ =>
        z.deposit_next d (a,l) hS h j b
    | accept | reject => simp [tick, hc, deposit, h, step_zero]
  · have bad (e : M.Choice) : ¬(z.tick e).peak ≤ S := fun hn => h ((z.peak_le_tick e).trans hn)
    simp [deposit, h, bad, step_zero]

/-- The squared norm after the step. Freshly reached qubits have not yet
been acted on, so the old peak contains the entire new vector. -/
def weight : ℝ :=
  let v := (z.tick e).wave.restrict z.peak
  (vecMulVec v (star v)).trace.re

theorem weight_nonneg : 0 ≤ z.weight e :=
  (Complex.nonneg_iff.mp (posSemidef_vecMulVec_self_star
    ((z.tick e).wave.restrict z.peak)).trace_nonneg).1

theorem tick_supported (hs : z.wave.Supported z.peak) :
    (z.tick e).wave.Supported z.peak := by
  unfold tick
  split
  · exact hs.act z.quantum_lt _ le_rfl
  · exact fun _ _ ne => (ne rfl).elim
  · exact fun _ _ ne => (ne rfl).elim

theorem weight_pos (hs : z.wave.Supported z.peak) :
    0 < z.weight e ↔ (z.tick e).wave ≠ 0 := by
  have ht := z.tick_supported e hs
  let v := (z.tick e).wave.restrict z.peak
  have nn := (posSemidef_vecMulVec_self_star v).trace_nonneg
  change 0 < (vecMulVec v (star v)).trace.re ↔ _
  have pos : 0 < (vecMulVec v (star v)).trace ↔ 0 < (vecMulVec v (star v)).trace.re :=
    Complex.pos_iff.trans (and_iff_left (Complex.nonneg_iff.mp nn).2)
  rw [← Wave.restrict_ne_zero ht, ← pos, lt_iff_le_and_ne, and_iff_right nn, ne_comm, Ne,
    trace_vecMulVec, dotProduct_comm, dotProduct_star_self_eq_zero]

private theorem peak_eq (h : z.peak ≤ S) (hn : S < (z.next c e).peak) : z.peak = S := by
  have step_le (i : ℕ) (m : Motion) : advance i m ≤ i + 1 := by
    cases m <;> simp [advance]
    omega
  have a := step_le z.work (z.command c e).work
  have b := step_le z.quantum (z.command c e).quantum
  have := z.work_lt
  have := z.quantum_lt
  simp only [next] at hn
  omega

private theorem flux_deposit (hS : 1 ≤ S) :
    flux (M.cap S hS) (z.deposit S) =
      ∑ e : M.Choice, if z.peak ≤ S ∧ S < (z.tick e).peak then z.weight e else 0 := by
  by_cases h : z.peak ≤ S
  · rw [deposit, dite_eq_left h]
    cases hc : z.control with
    | active d =>
      rw [Fintype.sum_prod_type]
      erw [flux_atSite]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro l _
      rw [z.next_wave d (a,l) hS h, z.route_eq d (a,l) hS h]
      by_cases hn : (z.next d (a,l)).peak ≤ S
      · rw [dite_eq_left hn]
        cases (z.command d (a,l)).next <;> simp [tick, hc, hn.not_gt]
      · rw [dite_eq_right hn]
        have eq := z.peak_eq d (a,l) h (lt_of_not_ge hn)
        simp only [ite_true, weight, tick, hc, h, lt_of_not_ge hn, and_self]
        rw [eq]
        rfl
    | accept | reject => simp [flux, tick, hc, h.not_gt]
  · simp [flux, deposit, h]

end Frame

private theorem active_histories (S : ℕ) (hS : 1 ≤ S) (t : ℕ) :
    (M.cap S hS).active w t = ∑ h : Fin t → M.Choice, (M.run w t h).deposit S := by
  induction t with
  | zero =>
    funext i c
    simp [active, ite_apply, seed, run, Frame.deposit, initialFrame, hS, atSite, Frame.pack, cap]
    erw [pure_start]
  | succ t ih =>
    rw [active, ih, step_sum, ← (Fin.consEquiv (fun _ : Fin (t+1) => M.Choice)).sum_comp,
      Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro h _
    simp [run, Frame.step_deposit, Fin.consEquiv]

/-- Exact first-exit probability as a sum of cap-independent path weights.
The cap appears on the right only in the test of the two consecutive peaks. -/
theorem exitMass_histories (S : ℕ) (hS : 1 ≤ S) (t : ℕ) :
    (M.cap S hS).exitMass w t =
      ∑ h : Fin t → M.Choice, ∑ e : M.Choice,
        let z := M.run w t h
        if z.peak ≤ S ∧ S < (z.tick e).peak then z.weight e else 0 := by
  rw [exitMass, M.active_histories w S hS]
  simp only [Finset.sum_apply, map_sum]
  rw [sum_comm]
  exact sum_congr rfl fun h _ => (M.run w t h).flux_deposit hS

theorem exitMass_pos_iff (S : ℕ) (hS : 1 ≤ S) (t : ℕ) :
    0 < (M.cap S hS).exitMass w t ↔
      ∃ (h : Fin t → M.Choice) (e : M.Choice),
        let z := M.run w t h
        z.peak ≤ S ∧ S < (z.tick e).peak ∧ (z.tick e).wave ≠ 0 := by
  rw [M.exitMass_histories w S hS, sum_pos_iff_of_nonneg]
  · simp only [mem_univ, true_and]
    apply exists_congr
    intro h
    rw [sum_pos_iff_of_nonneg]
    · simp only [mem_univ, true_and]
      apply exists_congr
      intro e
      split
      · next he => simp [he.1, he.2, Frame.weight_pos _ e (M.run_supported w t h)]
      · next he => simp only [lt_self_iff_false, false_iff, ← and_assoc]; exact fun h => he h.1
    · intro e _
      exact ite_nonneg (Frame.weight_nonneg _ _) le_rfl
  · intro h _
    exact sum_nonneg fun e _ => ite_nonneg (Frame.weight_nonneg _ _) le_rfl

/-- Safety is exactly a bound on all nonzero finite histories of the
original program, without any cap in the execution semantics. -/
theorem safe_iff_histories {S : ℕ} (hS : 1 ≤ S) :
    M.Safe S w ↔ ∀ t (h : Fin t → M.Choice),
      (M.run w t h).wave ≠ 0 → (M.run w t h).peak ≤ S := by
  constructor
  · intro safe t
    induction t with
    | zero => exact fun _ _ => hS
    | succ t ih =>
      intro h
      rw [run]
      intro nz
      by_contra bad
      let z := M.run w t (fun i => h i.succ)
      have le := ih (fun i => h i.succ) (z.wave_ne_of_tick (h 0) nz)
      exact ((M.exitMass_pos_iff w S hS t).mpr
        ⟨fun i => h i.succ, h 0, le, lt_of_not_ge bad, nz⟩).ne' (safe hS t)
  · intro bound _ t
    apply le_antisymm _ ((M.cap S hS).exitMass_nonneg w t)
    by_contra! pos
    obtain ⟨h,e,_,lt,nz⟩ := (M.exitMass_pos_iff w S hS t).mp pos
    have u := bound (t+1) (Fin.cons e h)
    simp only [run, Fin.cons_zero, Fin.cons_succ] at u
    exact lt.not_ge (u nz)

theorem Safe.mono {M : WorkMachine α} {w : List α} {S T : ℕ}
    (safe : M.Safe S w) (hS : 1 ≤ S) (le : S ≤ T) : M.Safe T w :=
  (M.safe_iff_histories w (hS.trans le)).mpr fun t h nz =>
    ((M.safe_iff_histories w hS).mp safe t h nz).trans le

/-- All attainable peaks, including time zero. -/
def historyPeaks : Set ℕ :=
  {n | ∃ (t : ℕ) (h : Fin t → M.Choice), (M.run w t h).wave ≠ 0 ∧ (M.run w t h).peak = n}

theorem one_mem_historyPeaks : 1 ∈ M.historyPeaks w := by
  refine ⟨0, Fin.elim0, ?_, rfl⟩
  intro eq
  have hz := congrFun (congrFun eq (fun _ => false)) (fun _ => false)
  simp [run, initialFrame, Wave.start] at hz

theorem historyPeaks_bdd_iff :
    BddAbove (M.historyPeaks w) ↔ ∃ S ≥ 1, M.Safe S w := by
  constructor
  · rintro ⟨S,hs⟩
    have hS := hs (M.one_mem_historyPeaks w)
    exact ⟨S,hS,(M.safe_iff_histories w hS).mpr fun t h nz => hs ⟨t,h,nz,rfl⟩⟩
  · rintro ⟨S,hS,safe⟩
    refine ⟨S,?_⟩
    rintro _ ⟨t,h,nz,rfl⟩
    exact (M.safe_iff_histories w hS).mp safe t h nz

/-- Under pointwise boundedness the supremum is attained by a finite
history, even when the machine can loop. -/
def historyPeak := sSup (M.historyPeaks w)

theorem historyPeak_mem (bound : BddAbove (M.historyPeaks w)) :
    M.historyPeak w ∈ M.historyPeaks w := Nat.sSup_mem ⟨1,M.one_mem_historyPeaks w⟩ bound

theorem historyPeak_isPeak (bound : ∀ x, BddAbove (M.historyPeaks x)) :
    M.IsPeak M.historyPeak := by
  intro x
  refine ⟨le_csSup (bound x) (M.one_mem_historyPeaks x), fun S hS => ?_⟩
  rw [M.safe_iff_histories x hS]
  constructor
  · intro le t h nz
    exact (le_csSup (bound x) (show (M.run x t h).peak ∈ M.historyPeaks x from
      ⟨t,h,nz,rfl⟩)).trans le
  · intro fits
    obtain ⟨t,h,nz,eq⟩ := M.historyPeak_mem x (bound x)
    exact eq ▸ fits t h nz

/-- The window gap with both hypotheses and the conclusion phrased entirely
in terms of possible finite runs. -/
theorem windows_of_histories (bound : ∀ x, BddAbove (M.historyPeaks x))
    (unbounded : ∀ B, ∃ x n, n ∈ M.historyPeaks x ∧ B < n) :
    ∃ K : ℕ, 0 < K ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ m : ℕ,
      ∃ x n, m ≤ x.length ∧ x.length < m + L ∧ n ∈ M.historyPeaks x ∧
        Nat.log 2 (Nat.log 2 L) ≤ K * n := by
  have large (B : ℕ) : ∃ x, B < M.historyPeak x := by
    obtain ⟨x,n,hn,lt⟩ := unbounded B
    exact ⟨x,lt.trans_le (le_csSup (bound x) hn)⟩
  obtain ⟨K,hK,L₀,window⟩ := M.windows (M.historyPeak_isPeak bound) large
  refine ⟨K,hK,max L₀ 4,?_⟩
  intro L hL m
  obtain ⟨n,hm,hn,low⟩ := window L ((le_max_left ..).trans hL) m
  have pos : 0 < Nat.log 2 (Nat.log 2 L) :=
    Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide)
      (show 2 ^ (2 ^ 1) ≤ L from (le_max_right ..).trans hL))
  have hw : 0 < worstCase M.historyPeak n := Nat.pos_of_mul_pos_left (pos.trans_le low)
  obtain ⟨x,hx,lt⟩ := lt_worstCase_iff.mp (Nat.sub_lt hw Nat.zero_lt_one)
  refine ⟨x,M.historyPeak x,hx.symm ▸ hm,hx.symm ▸ hn,M.historyPeak_mem x (bound x),?_⟩
  exact low.trans (Nat.mul_le_mul_left _ (by omega))

/-! ## Quantitative consistency at every finite horizon -/

namespace Frame
variable {M w} (z : M.Frame w)

/-- Probability mass of the refined history ending here. -/
def mass : ℝ :=
  let v := z.wave.restrict z.peak
  (vecMulVec v (star v)).trace.re

def haltMass : ℝ :=
  match z.control with
  | .active _ => 0
  | .accept | .reject => z.mass

theorem mass_nonneg : 0 ≤ z.mass :=
  (Complex.nonneg_iff.mp (posSemidef_vecMulVec_self_star (z.wave.restrict z.peak)).trace_nonneg).1

theorem haltMass_nonneg : 0 ≤ z.haltMass := by
  unfold haltMass
  split <;> first | exact z.mass_nonneg | exact le_rfl

theorem tick_mass (hs : z.wave.Supported z.peak) (e : M.Choice) :
    (z.tick e).mass = z.weight e :=
  congrArg Complex.re (Wave.trace_restrict_eq (z.tick_supported e hs) (z.peak_le_tick e)).symm

/-- Conservation at every node: terminal nodes retain their mass rather
than spawning further positive histories. -/
theorem conservation : (∑ e : M.Choice, z.weight e) + z.haltMass = z.mass := by
  cases hc : z.control with
  | active d =>
    have hp : 1 ≤ z.peak := Nat.zero_lt_of_lt z.work_lt
    have complete := (M.cap z.peak hp).branch_trace (Tape.symbol w z.input.val)
      (M.encode z.peak (z.pack d le_rfl)) (pureState (z.wave.restrict z.peak))
    have h := congrArg Complex.re complete
    simp only [branch, LinearMap.coe_mk, AddHom.coe_mk, trace_sum, Complex.re_sum] at h
    have halt : z.haltMass = 0 := by simp only [haltMass, hc]
    rw [halt, Fintype.sum_prod_type, add_zero]
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro l _
    erw [pure_act]
    rw [z.next_wave d (a,l) hp le_rfl]
    simp only [weight, tick, hc, pureState]
    rfl
  | accept | reject => simp [weight, tick, hc, haltMass, Wave.restrict, vecMulVec, Matrix.trace]

private theorem crossing (hs : z.wave.Supported z.peak) (S : ℕ) :
    (∑ e : M.Choice, if S < (z.tick e).peak then (z.tick e).mass else 0) +
      (if S < z.peak then z.haltMass else 0) =
      (if S < z.peak then z.mass else 0) +
        ∑ e : M.Choice, if z.peak ≤ S ∧ S < (z.tick e).peak then z.weight e else 0 := by
  by_cases le : z.peak ≤ S
  · simp [le, le.not_gt, z.tick_mass hs]
  · have hi := lt_of_not_ge le
    have high (e : M.Choice) := hi.trans_le (z.peak_le_tick e)
    simp [le, hi, high, z.tick_mass hs, z.conservation]

end Frame

/-- Total probability of exceeding `S` by time `t`. Count each earlier
halt exactly once, and every prefix (including new halts) at the horizon. -/
def overflow (S t : ℕ) : ℝ :=
  (∑ h : Fin t → M.Choice, let z := M.run w t h; if S < z.peak then z.mass else 0) +
    ∑ n ∈ range t, ∑ h : Fin n → M.Choice,
      let z := M.run w n h
      if S < z.peak then z.haltMass else 0

private theorem overflow_succ (S t : ℕ) :
    M.overflow w S (t+1) = M.overflow w S t +
      ∑ h : Fin t → M.Choice, ∑ e : M.Choice,
        let z := M.run w t h
        if z.peak ≤ S ∧ S < (z.tick e).peak then z.weight e else 0 := by
  unfold overflow
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => M.Choice)).sum_comp, Fintype.sum_prod_type,
    sum_comm, sum_range_succ]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, run, Fin.cons_zero, Fin.cons_succ]
  rw [add_left_comm, add_comm (a := ∑ _ ∈ range t, _), ← sum_add_distrib]
  simp only [Frame.crossing _ (M.run_supported w t _), sum_add_distrib]
  abel

/-- The finite history distribution is normalized, also for looping machines. -/
theorem overflow_zero (t : ℕ) : M.overflow w 0 t = 1 := by
  induction t with
  | zero =>
    simp [overflow, run, initialFrame, Frame.mass]
    exact congrArg Complex.re ((congrArg Matrix.trace (pure_start M.register 1)).trans
      (M.cap 1 le_rfl).normalized)
  | succ t ih =>
    rw [overflow_succ, ih, sum_eq_zero, add_zero]
    intro h _
    have pos : 0 < (M.run w t h).peak := Nat.zero_lt_of_lt (M.run w t h).work_lt
    simp [pos.not_ge]

theorem overflow_antitone (t : ℕ) : Antitone (fun S => M.overflow w S t) := by
  intro S T le
  have cmp (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
      (if T < n then r else 0) ≤ if S < n then r else 0 := by
    split_ifs <;> first | exact le_rfl | exact hr | omega
  exact add_le_add (sum_le_sum fun _ _ => cmp _ _ (Frame.mass_nonneg _))
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => cmp _ _ (Frame.haltMass_nonneg _))

theorem cumulative_exitMass (S : ℕ) (hS : 1 ≤ S) (t : ℕ) :
    ∑ n ∈ range t, (M.cap S hS).exitMass w n = M.overflow w S t := by
  induction t with
  | zero => simp [overflow, run, initialFrame, hS.not_gt]
  | succ t ih => rw [sum_range_succ, ih, overflow_succ, exitMass_histories]

theorem cumulative_exitMass_antitone {S T : ℕ} (hS : 1 ≤ S) (le : S ≤ T) (t : ℕ) :
    (∑ n ∈ range t, (M.cap T (hS.trans le)).exitMass w n) ≤
      ∑ n ∈ range t, (M.cap S hS).exitMass w n := by
  rw [M.cumulative_exitMass, M.cumulative_exitMass]
  exact M.overflow_antitone w t le

private theorem overflow_bounded (S : ℕ) : BddAbove (Set.range (M.overflow w S)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨t,rfl⟩
  exact (M.overflow_antitone w t (Nat.zero_le S)).trans_eq (M.overflow_zero w t)

/-- The increasing finite-horizon probabilities have a limit even if the
program never halts. Its value is the sum of the capped first-exit masses. -/
theorem hasSum_exitMass (S : ℕ) (hS : 1 ≤ S) :
    HasSum ((M.cap S hS).exitMass w) (⨆ t, M.overflow w S t) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg ((M.cap S hS).exitMass_nonneg w)]
  simp only [M.cumulative_exitMass w S hS]
  apply tendsto_atTop_ciSup _ (M.overflow_bounded w S)
  apply monotone_nat_of_le_succ
  intro t
  rw [← M.cumulative_exitMass w S hS, ← M.cumulative_exitMass w S hS, sum_range_succ]
  exact le_add_of_nonneg_right ((M.cap S hS).exitMass_nonneg w t)

theorem overflowSup_antitone : Antitone (fun S => ⨆ t, M.overflow w S t) :=
  fun S _ le => ciSup_mono (M.overflow_bounded w S) fun t => M.overflow_antitone w t le

theorem safe_iff_overflowSup_zero {S : ℕ} (hS : 1 ≤ S) :
    M.Safe S w ↔ (⨆ t, M.overflow w S t) = 0 := by
  have total := M.hasSum_exitMass w S hS
  constructor
  · intro safe
    rw [show (M.cap S hS).exitMass w = fun _ => 0 from funext (safe hS)] at total
    exact total.unique hasSum_zero
  · intro hz _ t
    exact le_antisymm ((le_hasSum total t fun n _ => (M.cap S hS).exitMass_nonneg w n).trans_eq hz)
      ((M.cap S hS).exitMass_nonneg w t)

end
end QuantumSpaceGap.WorkMachine
