module
public import WordPencil
public import Mathlib.Analysis.Matrix.PosDef

/-! A finite classical-head instrument at a fixed work cap. The dynamics below
operate on unnormalized complex matrices. Their real tape representation uses
only `d * q^2` coordinates per position, including at the two endmarkers. -/

@[expose] public section
namespace QuantumSpaceGap
open Matrix Finset ComplexOrder
noncomputable section

namespace CappedInstrument

abbrev Density (q : ℕ) := Matrix (Fin q) (Fin q) ℂ
abbrev Ensemble (d q : ℕ) := Fin d → Density q

inductive Motion where
  | left | stay | right
  deriving DecidableEq

/-- A move continues in a specified classical state. Both terminal actions
remove the branch; only `exit` contributes to the designated event. -/
inductive Action (d : ℕ) where
  | move (m : Motion) (dest : Fin d)
  | exit
  | halt
  deriving DecidableEq

end CappedInstrument

open CappedInstrument in
/-- `d` active classical configurations, `q` quantum dimensions, `o` measured
outcomes and `k` Kraus operators per outcome (pad by zero if needed). Only the
measured outcome, not the Kraus index, controls classical routing. -/
structure CappedInstrument (α : Type) (d q o k : ℕ) where
  start : Fin d
  initial : Density q
  positive : initial.PosSemidef
  normalized : initial.trace = 1
  kraus : Cell α → Fin d → Fin o → Fin k → Density q
  complete : ∀ s c, ∑ a, ∑ b, (kraus s c a b)ᴴ * kraus s c a b = 1
  route : Cell α → Fin d → Fin o → Action d

namespace CappedInstrument
variable {α : Type} {d q o k : ℕ} (M : CappedInstrument α d q o k)

/-- Unnormalized posterior of one measured outcome. -/
def branch (s : Cell α) (c : Fin d) (a : Fin o) : Density q →ₗ[ℝ] Density q where
  toFun X := ∑ b, M.kraus s c a b * X * (M.kraus s c a b)ᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, sum_add_distrib]
  map_smul' r X := by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sum, RingHom.id_apply]

theorem branch_pos (s : Cell α) (c : Fin d) (a : Fin o) {X : Density q}
    (h : X.PosSemidef) : (M.branch s c a X).PosSemidef :=
  posSemidef_sum _ fun _ _ => h.mul_mul_conjTranspose_same _

/-- Completeness conserves total trace before any outcomes are discarded. -/
theorem branch_trace (s : Cell α) (c : Fin d) (X : Density q) :
    ∑ a, (M.branch s c a X).trace = X.trace := by
  change ∑ a, (∑ b, M.kraus s c a b * X * (M.kraus s c a b)ᴴ).trace = _
  simp only [trace_sum]
  conv_lhs => enter [2, a, 2, b]; rw [trace_mul_cycle]
  simp only [← trace_sum, ← Matrix.sum_mul, M.complete, Matrix.one_mul]

/-- Merge unnormalized matrices of all classical histories routed to `r`. -/
def routed (s : Cell α) (r : Action d) : Ensemble d q →ₗ[ℝ] Density q where
  toFun X := ∑ c, ∑ a, if M.route s c a = r then M.branch s c a (X c) else 0
  map_add' X Y := by
    simp only [Pi.add_apply, map_add, ← sum_add_distrib, ite_add_ite, add_zero]
  map_smul' t X := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sum, smul_ite, smul_zero]

theorem routed_pos (s : Cell α) (r : Action d) {X : Ensemble d q}
    (h : ∀ c, (X c).PosSemidef) : (M.routed s r X).PosSemidef := by
  apply posSemidef_sum
  intro c _
  apply posSemidef_sum
  intro a _
  split
  · exact M.branch_pos s c a (h c)
  · exact PosSemidef.zero

/-- The three continuing parts of a source cell's instrument. -/
def send (s : Cell α) (m : Motion) : Ensemble d q →ₗ[ℝ] Ensemble d q :=
  LinearMap.pi fun c => M.routed s (.move m c)

def exitTrace (s : Cell α) : Ensemble d q →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((traceLinearMap (Fin q) ℝ ℂ).comp (M.routed s .exit))

def seed : Ensemble d q := fun c => if c = M.start then M.initial else 0

abbrev Position (w : List α) := Fin (w.length + 2)

variable (w : List α)

/-- Accumulate contributions from all source positions. A move off the
endmarked word has no target and is discarded, as in `Tape.transition`. -/
def step (X : Position w → Ensemble d q) (j : Position w) : Ensemble d q :=
  ∑ i : Position w,
    let s := Tape.symbol w i.val
    (if j.val + 1 = i.val then M.send s .left (X i) else 0) +
    (if j.val = i.val then M.send s .stay (X i) else 0) +
    (if j.val = i.val + 1 then M.send s .right (X i) else 0)

/-- Active ensemble after `t` continuing steps, before the next measurement. -/
def active : ℕ → Position w → Ensemble d q
  | 0 => fun i => if i.val = 0 then M.seed else 0
  | t+1 => M.step w (active t)

/-- First-exit mass at step `t+1`; no terminal outcome re-enters `active`. -/
def exitMass (t : ℕ) : ℝ :=
  ∑ i : Position w, M.exitTrace (Tape.symbol w i.val) (M.active w t i)

theorem active_pos (t : ℕ) (j : Position w) (c : Fin d) :
    (M.active w t j c).PosSemidef := by
  induction t generalizing j c with
  | zero =>
    simp only [active, seed, ite_apply, Pi.zero_apply]
    split_ifs <;> first | exact M.positive | exact PosSemidef.zero
  | succ t ih =>
    simp only [active, step, Finset.sum_apply, Pi.add_apply, ite_apply, Pi.zero_apply]
    apply posSemidef_sum
    intro i _
    refine PosSemidef.add (PosSemidef.add ?_ ?_) ?_ <;> split
    all_goals first | exact PosSemidef.zero | exact M.routed_pos _ _ (ih i)

theorem exitMass_nonneg (t : ℕ) : 0 ≤ M.exitMass w t := by
  apply sum_nonneg
  intro i _
  exact (Complex.nonneg_iff.mp
    (M.routed_pos (Tape.symbol w i.val) .exit (M.active_pos w t i)).trace_nonneg).1

/-! ## Real coordinates

For a Hermitian matrix the two transposed coordinates are `re + im` and
`re - im`. Taking half their sum and difference recovers both parts. -/

def slot (d q : ℕ) : Fin (d * q^2) ≃ Fin d × Fin q × Fin q :=
  (Fintype.equivFinOfCardEq (by simp [pow_two])).symm

def coord (u : Fin (d * q^2)) : Ensemble d q →ₗ[ℝ] ℝ where
  toFun X :=
    let z := X (slot d q u).1 (slot d q u).2.1 (slot d q u).2.2
    z.re + z.im
  map_add' X Y := by
    simp only [Pi.add_apply, Matrix.add_apply, Complex.add_re, Complex.add_im]
    abel
  map_smul' t X := by
    simp only [Pi.smul_apply, Matrix.smul_apply, Complex.smul_re, Complex.smul_im,
      RingHom.id_apply, smul_add]

def atom (u : Fin (d * q^2)) : Ensemble d q := fun c => Matrix.of fun i j =>
  (if u = (slot d q).symm (c,i,j) then (⟨1/2, 1/2⟩ : ℂ) else 0) +
  (if u = (slot d q).symm (c,j,i) then (⟨1/2, -1/2⟩ : ℂ) else 0)

theorem reconstruct {X : Ensemble d q} (h : ∀ c, (X c).IsHermitian) :
    ∑ u, coord u X • atom u = X := by
  funext c
  apply Matrix.ext
  intro i j
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, atom,
    Matrix.of_apply, smul_add, smul_ite, smul_zero, sum_add_distrib, sum_ite_eq', mem_univ,
    ite_true]
  change ((X _ _ _).re + (X _ _ _).im) • _ + ((X _ _ _).re + (X _ _ _).im) • _ = _
  simp only [Equiv.apply_symm_apply, ← (h c).apply j i, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul] <;> ring

private theorem expand {X : Ensemble d q} (h : ∀ c, (X c).PosSemidef)
    (f : Ensemble d q →ₗ[ℝ] ℝ) : f X = ∑ u, coord u X * f (atom u) := by
  have eq := congrArg f (reconstruct fun c => (h c).isHermitian)
  simpa only [map_sum, map_smul, smul_eq_mul] using eq.symm

/-- A single word-independent real tape with one block per input position. -/
def tape : Tape α (d * q^2) where
  start u := coord u M.seed
  out s u := M.exitTrace s (atom u)
  left s u v := coord v (M.send s .left (atom u))
  stay s u v := coord v (M.send s .stay (atom u))
  right s u v := coord v (M.send s .right (atom u))

def row (t : ℕ) (i : Tape.Index w (d * q^2)) : ℝ := coord i.2 (M.active w t i.1)

theorem row_succ (t : ℕ) : M.row w (t+1) = M.row w t ᵥ* M.tape.transition w := by
  funext j
  simp only [row, active, step, map_sum, map_add, apply_ite (coord j.2), map_zero,
    vecMul, dotProduct, Fintype.sum_prod_type, Tape.transition, Matrix.of_apply, tape,
    Nat.add_left_inj, mul_add, mul_ite, mul_zero,
    sum_add_distrib, sum_ite_irrel, sum_const_zero]
  have move (i : Position w) (m : Motion) :
      coord j.2 (M.send (Tape.symbol w i.val) m (M.active w t i)) =
        ∑ u, coord u (M.active w t i) * coord j.2 (M.send (Tape.symbol w i.val) m (atom u)) :=
    expand (M.active_pos w t i) ((coord j.2).comp (M.send (Tape.symbol w i.val) m))
  simp only [move]

theorem row_eq (t : ℕ) : M.row w t = M.tape.initial w ᵥ* (M.tape.transition w ^ t) := by
  induction t with
  | zero =>
    funext i
    simp only [pow_zero, vecMul_one, Tape.initial, tape, row, active,
      apply_ite (coord i.2), map_zero, Nat.add_eq_right]
  | succ t ih => rw [M.row_succ, ih, vecMul_vecMul, pow_succ (M.tape.transition w)]

/-- The coefficient at time `t` is the actual first-exit mass at step `t+1`. -/
theorem exitMass_eq (t : ℕ) : M.exitMass w t =
    M.tape.initial w ⬝ᵥ ((M.tape.transition w ^ t) *ᵥ M.tape.exit w) := by
  rw [dotProduct_mulVec, ← M.row_eq, dotProduct, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => expand (M.active_pos w t i) (M.exitTrace (Tape.symbol w i.val))

theorem detected_of_exitMass_ne_zero {t : ℕ} (h : M.exitMass w t ≠ 0) :
    M.tape.detected w := ⟨t, (M.exitMass_eq w t) ▸ h⟩

theorem detected_iff : M.tape.detected w ↔ ∃ t, 0 < M.exitMass w t := by
  constructor
  · rintro ⟨t, ht⟩
    rw [← M.exitMass_eq] at ht
    exact ⟨t, lt_of_le_of_ne (M.exitMass_nonneg w t) (Ne.symm ht)⟩
  · rintro ⟨t, ht⟩
    exact M.detected_of_exitMass_ne_zero w ht.ne'

end CappedInstrument
end
end QuantumSpaceGap
