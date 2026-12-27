module
public import DensityTape
public import Renewal
public import KrausNorm

/-! Heisenberg picture of a capped instrument on a word. Observables are
indexed by input position and classical configuration. `P … T` is the value
iteration whose expectation in the initial state is the probability of the
designated exit within `T` steps (`cumulative_exit`). The one-step operator
splits into moves staying on a side of a cut and moves crossing it. -/

@[expose] public section
namespace QuantumSpaceGap
open Matrix Finset ComplexOrder
noncomputable section
namespace CappedInstrument
variable {α : Type} {d q o k : ℕ} (C : CappedInstrument α d q o k)

/-- Observables at each input position (a natural number) and configuration. -/
abbrev Obs (d q : ℕ) := ℕ → Fin d → Density q

/-- Heisenberg picture of one measurement: `val` assigns an observable to
the routed action of each outcome. -/
def pull (s : Cell α) (c : Fin d) (val : Action d → Density q) : Density q :=
  ∑ a, ∑ b, (C.kraus s c a b)ᴴ * val (C.route s c a) * C.kraus s c a b

theorem pull_add (s : Cell α) (c : Fin d) (v v' : Action d → Density q) :
    C.pull s c (v + v') = C.pull s c v + C.pull s c v' := by
  simp only [pull, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, sum_add_distrib]

theorem pull_zero (s : Cell α) (c : Fin d) : C.pull s c 0 = 0 := by
  simp [pull]

theorem pull_smul (s : Cell α) (c : Fin d) (z : ℂ) (v : Action d → Density q) :
    C.pull s c (z • v) = z • C.pull s c v := by
  simp only [pull, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sum]

theorem pull_pos (s : Cell α) (c : Fin d) {v : Action d → Density q}
    (h : ∀ r, (v r).PosSemidef) : (C.pull s c v).PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ => (h _).conjTranspose_mul_mul_same _

open scoped Matrix.Norms.L2Operator in
theorem pull_norm_le (s : Cell α) (c : Fin d) {v : Action d → Density q} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r, ‖v r‖ ≤ M) : ‖C.pull s c v‖ ≤ M := by
  have main := kraus_norm_le (ι := Fin o × Fin k) (fun i => C.kraus s c i.1 i.2)
    (fun i => v (C.route s c i.1)) hM
    (by rw [Fintype.sum_prod_type]; exact C.complete s c) (fun i => h _)
  rwa [Fintype.sum_prod_type] at main

/-- Duality between the Schrödinger and Heisenberg pictures of one cell. -/
theorem pull_trace (s : Cell α) (c : Fin d) (v : Action d → Density q) (X : Density q) :
    ∑ a, (C.branch s c a X * v (C.route s c a)).trace = (X * C.pull s c v).trace := by
  simp only [branch, LinearMap.coe_mk, AddHom.coe_mk, pull, Matrix.sum_mul, Matrix.mul_sum,
    trace_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [show C.kraus s c a b * X * (C.kraus s c a b)ᴴ * v (C.route s c a) =
      C.kraus s c a b * (X * ((C.kraus s c a b)ᴴ * v (C.route s c a))) by
    simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc]

/-! ## Moves on the input tape -/

/-- Destination of a head move; there is none to the left of position zero. -/
def target (i : ℕ) : Motion → Option ℕ
  | .left => if i = 0 then none else some (i-1)
  | .stay => some i
  | .right => some (i+1)

theorem target_left {i j : ℕ} : target i .left = some j ↔ j + 1 = i := by
  change (if i = 0 then none else some (i-1)) = some j ↔ _
  split_ifs with h
  · simp only [false_iff]; omega
  · simp only [Option.some.injEq]; omega

theorem target_stay {i j : ℕ} : target i .stay = some j ↔ j = i := by
  simp [target, eq_comm]

theorem target_right {i j : ℕ} : target i .right = some j ↔ j = i + 1 := by
  simp [target, eq_comm]

theorem target_near {i t : ℕ} {m : Motion} (h : target i m = some t) : t ≤ i + 1 ∧ i ≤ t + 1 := by
  cases m
  · have := target_left.mp h; omega
  · have := target_stay.mp h; omega
  · have := target_right.mp h; omega

/-- Values of the continuing actions, read from `Z` at the allowed targets. -/
def moveVal (ok : ℕ → ℕ → Prop) [DecidableRel ok] (Z : Obs d q) (i : ℕ) : Action d → Density q
  | .move m c' => (target i m).elim 0 fun t => if ok i t then Z t c' else 0
  | .exit => 0
  | .halt => 0

/-- Value `e` of the designated exit. -/
def exitVal (e : Density q) : Action d → Density q
  | .exit => e
  | .move _ _ => 0
  | .halt => 0

theorem moveVal_zero (ok : ℕ → ℕ → Prop) [DecidableRel ok] (i : ℕ) :
    moveVal (d := d) (q := q) ok 0 i = 0 := by
  funext r
  cases r with
  | move m c' => cases h : target i m <;> simp [moveVal, h]
  | exit => rfl
  | halt => rfl

theorem moveVal_add (ok : ℕ → ℕ → Prop) [DecidableRel ok] (Z Z' : Obs d q) (i : ℕ) :
    moveVal ok (Z + Z') i = moveVal ok Z i + moveVal ok Z' i := by
  funext r
  cases r with
  | move m c' =>
    cases h : target i m with
    | none => simp [moveVal, h]
    | some t =>
      simp only [moveVal, h, Option.elim_some, Pi.add_apply]
      split <;> simp
  | exit => simp [moveVal]
  | halt => simp [moveVal]

/-- Heisenberg evolution of the moves allowed by `ok`. -/
def moveOp (u : List α) (ok : ℕ → ℕ → Prop) [DecidableRel ok] : Obs d q →+ Obs d q where
  toFun Z := fun i c => C.pull (Tape.symbol u i) c (moveVal ok Z i)
  map_zero' := by
    funext i c
    simp [moveVal_zero, pull_zero]
  map_add' Z Z' := by
    funext i c
    simp [moveVal_add, pull_add]

/-- One-step value of the designated exit. -/
def exitObs (u : List α) : Obs d q := fun i c => C.pull (Tape.symbol u i) c (exitVal 1)

/-- Pointwise positive semidefinite observables. -/
def psd (d q : ℕ) : AddSubmonoid (Obs d q) where
  carrier := {Z | ∀ i c, (Z i c).PosSemidef}
  zero_mem' := fun _ _ => PosSemidef.zero
  add_mem' := fun h h' i c => (h i c).add (h' i c)

theorem moveOp_mem (u : List α) (ok : ℕ → ℕ → Prop) [DecidableRel ok] {Z : Obs d q}
    (hZ : Z ∈ psd d q) : C.moveOp u ok Z ∈ psd d q := by
  intro i c
  refine C.pull_pos _ _ fun r => ?_
  cases r with
  | move m c' =>
    cases h : target i m with
    | none => simpa [moveVal, h] using PosSemidef.zero
    | some t =>
      simp only [moveVal, h, Option.elim_some]
      split
      · exact hZ t c'
      · exact PosSemidef.zero
  | exit => exact PosSemidef.zero
  | halt => exact PosSemidef.zero

theorem exitObs_mem (u : List α) : C.exitObs u ∈ psd d q := by
  intro i c
  refine C.pull_pos _ _ fun r => ?_
  cases r with
  | move m c' => exact PosSemidef.zero
  | exit => exact PosSemidef.one
  | halt => exact PosSemidef.zero

/-! ## The cut -/

/-- Moves inside the marked word. -/
def okAll (n : ℕ) (i t : ℕ) : Prop := i < n ∧ t < n

/-- Moves that stay on their side of the cut after position `a`. -/
def okStay (a n : ℕ) (i t : ℕ) : Prop := i < n ∧ t < n ∧ (i ≤ a ↔ t ≤ a)

/-- Moves that cross the cut. -/
def okCross (a n : ℕ) (i t : ℕ) : Prop := i < n ∧ t < n ∧ ¬(i ≤ a ↔ t ≤ a)

instance (n : ℕ) : DecidableRel (okAll n) := fun _ _ => by unfold okAll; infer_instance
instance (a n : ℕ) : DecidableRel (okStay a n) := fun _ _ => by unfold okStay; infer_instance
instance (a n : ℕ) : DecidableRel (okCross a n) := fun _ _ => by unfold okCross; infer_instance

theorem moveOp_split (u : List α) (a n : ℕ) (Z : Obs d q) :
    C.moveOp u (okAll n) Z = C.moveOp u (okStay a n) Z + C.moveOp u (okCross a n) Z := by
  funext i c
  change C.pull _ _ _ = C.pull _ _ _ + C.pull _ _ _
  rw [← pull_add]
  congr 1
  funext r
  cases r with
  | move m c' =>
    cases h : target i m with
    | none => simp [moveVal, h]
    | some t =>
      simp only [moveVal, h, Option.elim_some, Pi.add_apply, okAll, okStay, okCross]
      by_cases h1 : i < n ∧ t < n
      · by_cases h2 : (i ≤ a ↔ t ≤ a) <;> simp [h1, h2]
      · have n1 : ¬(i < n ∧ t < n ∧ (i ≤ a ↔ t ≤ a)) := fun h => h1 ⟨h.1, h.2.1⟩
        have n2 : ¬(i < n ∧ t < n ∧ ¬(i ≤ a ↔ t ≤ a)) := fun h => h1 ⟨h.1, h.2.1⟩
        simp [h1, n1, n2]
  | exit => simp [moveVal]
  | halt => simp [moveVal]

/-! ## Link with the Schrödinger picture -/

variable (u : List α)

/-- Expectation of an observable in an unnormalized ensemble on the word. -/
def pair (X : Position u → Ensemble d q) (Z : Obs d q) : ℝ :=
  ∑ i : Position u, ∑ c, (X i c * Z i.val c).trace.re

theorem pair_add (X : Position u → Ensemble d q) (Z Z' : Obs d q) :
    pair u X (Z + Z') = pair u X Z + pair u X Z' := by
  simp only [pair, Pi.add_apply, Matrix.mul_add, trace_add, Complex.add_re, sum_add_distrib]

/-- A move arrives at position `j` in configuration `b`. -/
def arrives (i j : ℕ) (b : Fin d) : Action d → Prop
  | .move m c => target i m = some j ∧ c = b
  | .exit => False
  | .halt => False

open Classical in
theorem step_apply (X : Position u → Ensemble d q) (j : Position u) (b : Fin d) :
    C.step u X j b = ∑ i : Position u, ∑ c, ∑ a,
      if arrives i.val j.val b (C.route (Tape.symbol u i.val) c a) then
        C.branch (Tape.symbol u i.val) c a (X i c) else 0 := by
  have ite_sum {ι A : Type} [Fintype ι] [AddCommMonoid A] (p : Prop) [Decidable p]
      (f : ι → A) : (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
    split <;> simp
  simp only [step, Finset.sum_apply, Pi.add_apply, ite_apply, Pi.zero_apply, send,
    LinearMap.pi_apply, routed, LinearMap.coe_mk, AddHom.coe_mk, ite_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_
  cases C.route (Tape.symbol u i.val) c a with
  | move m c₀ =>
    cases m <;>
      simp [arrives, target_left, target_stay, target_right, ← ite_and]
  | exit => simp [arrives]
  | halt => simp [arrives]

private theorem sum_target {n : ℕ} (o' : Option ℕ) (g : ℕ → ℝ) :
    (∑ j : Fin n, if o' = some j.val then g j.val else 0) =
      o'.elim 0 fun t => if t < n then g t else 0 := by
  cases o' with
  | none => simp
  | some t =>
    simp only [Option.some.injEq, Option.elim_some]
    by_cases h : t < n
    · rw [sum_eq_single_of_mem (⟨t, h⟩ : Fin n) (mem_univ _)]
      · simp [h]
      · intro j _ ne
        have : t ≠ j.val := fun eq => ne (Fin.ext eq.symm)
        simp [this]
    · have : ∀ j : Fin n, t ≠ j.val := fun j eq => h (eq ▸ j.isLt)
      simp [h, this]

theorem arrives_move {i j : ℕ} {b c : Fin d} {m : Motion} :
    arrives i j b (.move m c) ↔ (target i m = some j ∧ c = b) := Iff.rfl

open Classical in
/-- The Heisenberg step is the adjoint of the Schrödinger step. -/
theorem pair_step (X : Position u → Ensemble d q) (Z : Obs d q) :
    pair u (C.step u X) Z = pair u X (C.moveOp u (okAll (u.length + 2)) Z) := by
  have swap (f : Position u → Fin d → Position u → Fin d → Fin o → ℝ) :
      ∑ j, ∑ b, ∑ i, ∑ c, ∑ a, f j b i c a = ∑ i, ∑ c, ∑ a, ∑ j, ∑ b, f j b i c a := by
    calc ∑ j, ∑ b, ∑ i, ∑ c, ∑ a, f j b i c a
        = ∑ j, ∑ i, ∑ b, ∑ c, ∑ a, f j b i c a := sum_congr rfl fun j _ => sum_comm
      _ = ∑ i, ∑ j, ∑ b, ∑ c, ∑ a, f j b i c a := sum_comm
      _ = ∑ i, ∑ j, ∑ c, ∑ b, ∑ a, f j b i c a :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm
      _ = ∑ i, ∑ c, ∑ j, ∑ b, ∑ a, f j b i c a := sum_congr rfl fun i _ => sum_comm
      _ = ∑ i, ∑ c, ∑ j, ∑ a, ∑ b, f j b i c a :=
          sum_congr rfl fun i _ => sum_congr rfl fun c _ => sum_congr rfl fun j _ => sum_comm
      _ = ∑ i, ∑ c, ∑ a, ∑ j, ∑ b, f j b i c a :=
          sum_congr rfl fun i _ => sum_congr rfl fun c _ => sum_comm
  simp only [pair, step_apply, Matrix.sum_mul, trace_sum, Complex.re_sum]
  rw [swap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
  change _ = (X i c * C.pull _ _ _).trace.re
  rw [← pull_trace, Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  cases C.route (Tape.symbol u i.val) c a with
  | move m c₀ =>
    have term (j : Position u) (b : Fin d) :
        ((if arrives i.val j.val b (.move m c₀) then
            C.branch (Tape.symbol u i.val) c a (X i c) else 0) * Z j.val b).trace.re =
          if arrives i.val j.val b (.move m c₀) then
            (C.branch (Tape.symbol u i.val) c a (X i c) * Z j.val b).trace.re else 0 := by
      split <;> simp
    have inner (j : Position u) :
        (∑ b, ((if arrives i.val j.val b (.move m c₀) then
            C.branch (Tape.symbol u i.val) c a (X i c) else 0) * Z j.val b).trace.re) =
          if target i.val m = some j.val then
            (C.branch (Tape.symbol u i.val) c a (X i c) * Z j.val c₀).trace.re else 0 := by
      simp only [term]
      by_cases h : target i.val m = some j.val
      · rw [sum_eq_single_of_mem c₀ (mem_univ _)]
        · simp [arrives_move, h]
        · intro b _ ne
          simp [arrives_move, ne.symm]
      · simp [arrives_move, h]
    refine (sum_congr rfl fun j _ => inner j).trans ((sum_target (target i.val m)
      (fun t => (C.branch (Tape.symbol u i.val) c a (X i c) * Z t c₀).trace.re)).trans ?_)
    cases h : target i.val m with
    | none => simp [moveVal, h]
    | some t =>
      simp only [moveVal, h, Option.elim_some]
      by_cases ht : t < u.length + 2
      · simp [okAll, ht, i.isLt]
      · simp [okAll, ht]
  | exit => simp [arrives, moveVal]
  | halt => simp [arrives, moveVal]

/-- First-exit mass as an expectation of the one-step exit observable. -/
theorem flux_eq_pair (X : Position u → Ensemble d q) :
    ∑ i : Position u, C.exitTrace (Tape.symbol u i.val) (X i) = pair u X (C.exitObs u) := by
  refine sum_congr rfl fun i _ => ?_
  change (C.routed _ .exit (X i)).trace.re = _
  simp only [routed, LinearMap.coe_mk, AddHom.coe_mk, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun c _ => ?_
  change _ = (X i c * C.pull _ _ _).trace.re
  rw [← pull_trace, Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  cases C.route (Tape.symbol u i.val) c a <;> simp [exitVal]

variable (a : ℕ)

/-- Value of exiting within `T` steps, as an observable at every position. -/
abbrev value (T : ℕ) : Obs d q :=
  Renewal.P (C.moveOp u (okStay a (u.length + 2))) (C.moveOp u (okCross a (u.length + 2)))
    (C.exitObs u) T

theorem pair_value (X : Position u → Ensemble d q) (T : ℕ) :
    ∑ t ∈ range T, ∑ i : Position u,
        C.exitTrace (Tape.symbol u i.val) ((C.step u)^[t] X i) =
      pair u X (C.value u a T) := by
  induction T generalizing X with
  | zero => simp [value, Renewal.P, pair]
  | succ T ih =>
    rw [sum_range_succ', Function.iterate_zero, id_eq, flux_eq_pair]
    simp only [Function.iterate_succ_apply]
    rw [ih (C.step u X), pair_step, moveOp_split C u a]
    change _ = pair u X (C.exitObs u + _ + _)
    rw [pair_add, pair_add, pair_add]
    ring

/-- The probability of the designated exit within `T` steps is the
expectation of the value observable in the initial state. -/
theorem cumulative_exit (T : ℕ) :
    ∑ t ∈ range T, C.exitMass u t = (C.initial * C.value u a T 0 C.start).trace.re := by
  have act (t : ℕ) : C.active u t = (C.step u)^[t] (C.active u 0) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  have total := C.pair_value u a (C.active u 0) T
  simp only [← act] at total
  rw [show (∑ t ∈ range T, C.exitMass u t) = ∑ t ∈ range T, ∑ i : Position u,
      C.exitTrace (Tape.symbol u i.val) (C.active u t i) from rfl, total, pair]
  rw [sum_eq_single_of_mem (0 : Position u) (mem_univ _)]
  · rw [sum_eq_single_of_mem C.start (mem_univ _)]
    · simp [active, seed]
    · intro c _ ne
      simp [active, seed, ne]
  · intro i _ ne
    have : i.val ≠ 0 := fun h => ne (Fin.ext h)
    simp [active, this]

end CappedInstrument
end
end QuantumSpaceGap
