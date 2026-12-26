module

public import RankProduct

@[expose] public section

namespace VectorScores.Circuit

variable {X Y J I D B : Type*}

def binaryWeights (P : B → Circuit X Y J I D) (i : I) (b : B) : ZMod 2 :=
  (P b).parityWeight i

variable (N : Circuit X Y J I D)

def gateDifference (j l : J) (i : I) : Matrix X Y (ZMod 2) :=
  Matrix.of fun x y => (if N.test i ((N.raw i).eval j x y) then 1 else 0) -
    (if N.test i ((N.raw i).eval l x y) then 1 else 0)

variable [Fintype Y]

/-- Translation preserves the sum of the three rows, so their differences need only two rows. -/
theorem gateDifference_rank (j l : J) (i : I) : (N.gateDifference j l i).rank ≤ 2 := by
  let f : ZMod 3 → ZMod 2 := fun z => if N.test i z then 1 else 0
  let a (y : Y) (k : J) := (N.raw i).col y + (N.raw i).mode k
  let d (y : Y) (z : ZMod 3) := f (z + a y j) - f (z + a y l)
  have hd (y : Y) : d y 0 + d y 1 + d y 2 = 0 := by
    rw [← show (∑ z : ZMod 3, d y z) = d y 0 + d y 1 + d y 2 from Fin.sum_univ_three (d y)]
    unfold d
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((Equiv.sum_comp (Equiv.addRight (a y j)) f).trans
      (Equiv.sum_comp (Equiv.addRight (a y l)) f).symm)
  let L : Matrix X Bool (ZMod 2) := Matrix.of fun x t =>
    if (N.raw i).row x = (if t then 1 else 0) then 0 else 1
  let R : Matrix Bool Y (ZMod 2) := Matrix.of fun t y => d y (if t then 0 else 1)
  have h : N.gateDifference j l i = L * R := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_bool]
    have he : N.gateDifference j l i x y = d y ((N.raw i).row x) := by
      simp only [gateDifference, Matrix.of_apply, Split.eval, add_assoc, d, f, a]
    rw [he]
    rcases (show ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 by decide) ((N.raw i).row x) with e | e | e
    · simp [L, R, e]
    · simp [L, R, e]
    · have h2 : d y 2 = d y 0 + d y 1 :=
        (eq_neg_of_add_eq_zero_right (hd y)).trans ((show ∀ z : ZMod 2, -z = z by decide) _)
      simp [L, R, e, h2, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans ((Matrix.rank_le_card_width L).trans (by simp))

variable [Fintype I]

theorem sharedTerms (P : B → Circuit X Y J I D) (hraw : ∀ b, (P b).raw = N.raw)
    (htest : ∀ b, (P b).test = N.test) (j l : J) :
    ∃ (c : B → ZMod 2) (A : I → Matrix X Y (ZMod 2)), (∀ i, (A i).rank ≤ 2) ∧
      ∀ x y, ((fun b => (P b).parity j x y) = (fun b => (P b).parity l x y) ↔
        ∑ i, (A i x y) • (binaryWeights P i) = c) := by
  refine ⟨fun b => (P b).paritySkip.mode l - (P b).paritySkip.mode j,
    N.gateDifference j l, N.gateDifference_rank j l, ?_⟩
  intro x y
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro b
  rw [Finset.sum_apply]
  have ht (i : I) : (N.gateDifference j l i x y • binaryWeights P i) b =
      (P b).parityTerm i (((P b).raw i).eval j x y) -
      (P b).parityTerm i (((P b).raw i).eval l x y) := by
    simp only [Pi.smul_apply, smul_eq_mul, binaryWeights, parityTerm, hraw, htest,
      gateDifference, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib, parity, parity, Split.eval, Split.eval]
  constructor <;> intro h <;> linear_combination h

end VectorScores.Circuit
