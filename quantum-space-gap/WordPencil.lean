module
public import ExitSeries
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A classical head with finite-dimensional linear evolution at each cell.
There are two endmarkers. Coordinates are numbered starting at one in the
local equations so that zero is available as the left exterior value. -/

@[expose] public section
namespace QuantumSpaceGap
open Matrix PowerSeries Finset
noncomputable section

abbrev Scalar := FractionRing (PowerSeries ℝ)
abbrev Block (D : ℕ) := Fin D → Scalar
abbrev Cell (α : Type) := Option (Option α)

/-- The data in one source row, with separate transfers for each movement.
Missing destinations at the endmarkers are discarded. No stochasticity is
needed for the nonvanishing criterion. -/
structure Tape (α : Type) (D : ℕ) where
  start : Fin D → ℝ
  out : Cell α → Fin D → ℝ
  left : Cell α → Fin D → Fin D → ℝ
  stay : Cell α → Fin D → Fin D → ℝ
  right : Cell α → Fin D → Fin D → ℝ

namespace Tape
variable {α : Type} {D : ℕ} (T : Tape α D) (w : List α)

abbrev Index (w : List α) (D : ℕ) := Fin (w.length + 2) × Fin D

def symbol (w : List α) : ℕ → Cell α
  | 0 => none
  | i+1 => some w[i]?

def transition : Matrix (Index w D) (Index w D) ℝ := of fun i j =>
  let s := symbol w i.1.val
  (if j.1.val + 1 = i.1.val then T.left s i.2 j.2 else 0) +
  (if j.1.val + 1 = i.1.val + 1 then T.stay s i.2 j.2 else 0) +
  (if j.1.val + 1 = i.1.val + 2 then T.right s i.2 j.2 else 0)

def initial (i : Index w D) := if i.1.val + 1 = 1 then T.start i.2 else 0

def exit (i : Index w D) := T.out (symbol w i.1.val) i.2

def detected : Prop := ∃ j : ℕ, T.initial w ⬝ᵥ ((T.transition w ^ j) *ᵥ T.exit w) ≠ 0

abbrev embed : PowerSeries ℝ →+* Scalar := algebraMap _ _
abbrev coeffR : ℝ →+* Scalar := embed.comp C

def transfer (v : Fin D → ℝ) (z : Block D) : Scalar := ∑ j, coeffR (v j) * z j

def localRow (s : Cell α) (b : Scalar) (l c r : Block D) : Block D := fun i =>
  coeffR (T.out s i) * b + (c i - embed X *
    (transfer (T.left s i) l + transfer (T.stay s i) c + transfer (T.right s i) r))

def padded (v : Option (Index w D) → Scalar) (p : ℕ) : Block D := fun i =>
  if h : 0 < p ∧ p ≤ w.length + 2 then v (some (⟨p-1, by omega⟩, i)) else 0

@[simp] theorem padded_at (v : Option (Index w D) → Scalar) (i : Fin (w.length+2)) (j : Fin D) :
    padded w v (i.val+1) j = v (some (i,j)) := by
  rw [padded, dite_eq_left (by omega)]
  rfl

private theorem sum_cell (v : Option (Index w D) → Scalar) (p : ℕ) (a : Fin D → ℝ) :
    (∑ j : Index w D, coeffR (if j.1.val+1 = p then a j.2 else 0) * v (some j)) =
      transfer a (padded w v p) := by
  rw [Fintype.sum_prod_type]
  by_cases h : 0 < p ∧ p ≤ w.length + 2
  · let i : Fin (w.length+2) := ⟨p-1, by omega⟩
    have ip : i.val + 1 = p := by dsimp [i]; omega
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [transfer, padded, h, ip, i]
    · intro j _ ne
      have nj : j.val + 1 ≠ p := by intro e; exact ne (Fin.ext (by omega))
      simp [nj]
  · rw [sum_eq_zero]
    · simp [transfer, padded, h]
    · intro j _
      have nj : j.val + 1 ≠ p := by omega
      simp [nj]

def pencil := embed.mapMatrix (exitMatrix (T.transition w) (T.initial w) (T.exit w))

theorem start_row (v : Option (Index w D) → Scalar) :
    (T.pencil w *ᵥ v) none = transfer T.start (padded w v 1) := by
  rw [mulVec, dotProduct, Fintype.sum_option]
  change embed 0 * v none + (∑ j : Index w D, coeffR (T.initial w j) * v (some j)) = _
  rw [map_zero, zero_mul, zero_add]
  exact sum_cell w v 1 T.start

theorem cell_row (v : Option (Index w D) → Scalar) (i : Fin (w.length+2)) (k : Fin D) :
    (T.pencil w *ᵥ v) (some (i,k)) = T.localRow (symbol w i.val) (v none)
      (padded w v i.val) (padded w v (i.val+1)) (padded w v (i.val+2)) k := by
  rw [mulVec, dotProduct, Fintype.sum_option]
  have moves : (∑ j : Index w D, coeffR (T.transition w (i,k) j) * v (some j)) =
      transfer (T.left (symbol w i.val) k) (padded w v i.val) +
      transfer (T.stay (symbol w i.val) k) (padded w v (i.val+1)) +
      transfer (T.right (symbol w i.val) k) (padded w v (i.val+2)) := by
    simp only [transition, of_apply, map_add, add_mul, sum_add_distrib]
    rw [sum_cell, sum_cell, sum_cell]
  have ec (a : ℝ) : embed (C a) = coeffR a := rfl
  simp only [pencil, RingHom.mapMatrix_apply, Matrix.map_apply, exitMatrix, of_apply,
    exitPencil, Matrix.sub_apply, map_sub, map_mul, ec, sub_mul, mul_assoc, sum_sub_distrib,
    ← mul_sum, Matrix.one_apply, apply_ite embed, map_one, map_zero, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, localRow, padded_at, exit, moves]

/-- A nonzero coefficient at some finite time is equivalent to uniqueness of
zero for the homogeneous, nearest-neighbor equations over the fraction field. -/
theorem detected_iff : T.detected w ↔
    ∀ v : Option (Index w D) → Scalar, transfer T.start (padded w v 1) = 0 →
      (∀ i : Fin (w.length+2), T.localRow (symbol w i.val) (v none)
        (padded w v i.val) (padded w v (i.val+1)) (padded w v (i.val+2)) = 0) → v = 0 := by
  have det : T.detected w ↔ Function.Injective (T.pencil w).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      pencil, ← RingHom.map_det, map_ne_zero_iff _ (IsFractionRing.injective _ _),
      exitMatrix_det_ne_zero_iff]
    rfl
  rw [det]
  constructor
  · intro inj v hstart hrow
    apply inj
    rw [mulVec_zero]
    funext j
    rcases j with _ | ⟨i,k⟩
    · exact (T.start_row w v).trans hstart
    · exact (T.cell_row w v i k).trans (congrFun (hrow i) k)
  · intro uniq u v eq
    apply sub_eq_zero.mp
    have z : T.pencil w *ᵥ (u - v) = 0 := by rw [mulVec_sub, eq, sub_self]
    apply uniq
    · rw [← start_row, z]; rfl
    · intro i
      funext k
      rw [← cell_row, z]; rfl

end Tape
end
end QuantumSpaceGap
