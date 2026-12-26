module

public import VectorRank

@[expose] public section

namespace VectorScores

variable {X Y J I D B : Type*}

section Hadamard

variable {K : Type*} [Field K] [Fintype Y]

private theorem rank_factor (A : Matrix X Y K) :
    ∃ (L : Matrix X (Fin A.rank) K) (R : Matrix (Fin A.rank) Y K), A = L * R := by
  rw [Matrix.rank_eq_finrank_span_cols]
  let V := Submodule.span K (Set.range A.col)
  let : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range A.col)
  let b := Module.finBasis K V
  let v : Y → V := fun y => ⟨A.col y, Submodule.subset_span (Set.mem_range_self y)⟩
  refine ⟨Matrix.of fun x i => (b i).val x, Matrix.of fun i y => b.repr (v y) i, ?_⟩
  ext x y
  have h := congrArg (fun w : V => w.val x) (b.sum_repr (v y))
  simpa only [Matrix.mul_apply, Matrix.of_apply, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm, v, Matrix.col_apply]
    using h.symm

/-- Pair the coordinates in rank factorizations of the two matrices. -/
theorem hadamard_rank_le (A C : Matrix X Y K) :
    (A.hadamard C).rank ≤ A.rank * C.rank := by
  obtain ⟨L, R, hA⟩ := rank_factor A
  obtain ⟨P, Q, hC⟩ := rank_factor C
  let U : Matrix X (Fin A.rank × Fin C.rank) K := Matrix.of fun x i => L x i.1 * P x i.2
  let V : Matrix (Fin A.rank × Fin C.rank) Y K := Matrix.of fun i y => R i.1 y * Q i.2 y
  have h : A.hadamard C = U * V := by
    ext x y
    rw [Matrix.hadamard_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    conv_lhs => rw [hA, hC, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [U, V, Matrix.of_apply]
    ring
  rw [h]
  exact (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans (by simp))

end Hadamard

namespace Circuit

variable [Fintype I] (N : Circuit X Y J I D)

/-- The designated ternary circuit is independent of the binary family, which may be empty. -/
def jointColor (P : B → Circuit X Y J I D) (j : J) (x : X) (y : Y) :
    (B → ZMod 2) × (D → ZMod 3) :=
  (fun i => (P i).parity j x y, N.score j x y)

variable [Fintype Y]

/-- Add a mode bit to the skip so equality costs no extra rank beyond the difference. -/
theorem parity_equality_rank (j l : J) :
    (Matrix.of fun x y => if N.parity j x y = N.parity l x y then (1 : ZMod 2) else 0).rank ≤
      2 * N.odd.card + 1 := by
  let M : Circuit X Y (J × ZMod 2) I D := {
    raw := fun i => ⟨(N.raw i).row, (N.raw i).col, fun k => (N.raw i).mode k.1⟩
    test := N.test
    parityWeight := N.parityWeight
    scoreWeight := N.scoreWeight
    paritySkip := ⟨N.paritySkip.row, N.paritySkip.col, fun k => N.paritySkip.mode k.1 + k.2⟩
    scoreSkip := ⟨N.scoreSkip.row, N.scoreSkip.col, fun k => N.scoreSkip.mode k.1⟩ }
  have shift (k : J) (t : ZMod 2) (x : X) (y : Y) :
      M.parity (k, t) x y = N.parity k x y + t := by
    simp only [M, parity, Split.eval, parityTerm]
    ac_rfl
  have eq (x : X) (y : Y) : (if N.parity j x y = N.parity l x y then (1 : ZMod 2) else 0) =
      M.parity (j, 1) x y - M.parity (l, 0) x y := by
    rw [shift, shift, add_zero]
    exact (show ∀ a b : ZMod 2, (if a = b then 1 else 0) = a + 1 - b by decide) _ _
  simp_rw [eq]
  exact M.parity_difference_rank (j, 1) (l, 0) id id

variable [Fintype D]

/-- Equality is a union of disjoint rectangles indexed by the common label. -/
theorem score_equality_rank (j l : J) :
    (Matrix.of fun x y => if N.score j x y = N.score l x y then (1 : ZMod 2) else 0).rank ≤
      3 ^ Fintype.card D := by
  classical
  obtain ⟨a, b, h⟩ := N.score_difference j l
  let E : Matrix (D → ZMod 3) (D → ZMod 3) (ZMod 2) := 1
  have eq : (Matrix.of fun x y => if N.score j x y = N.score l x y then (1 : ZMod 2) else 0) =
      E.submatrix a (fun y => -b y) := by
    ext x y
    have iff : N.score j x y = N.score l x y ↔ a x = -b y := by
      rw [← sub_eq_zero, h, add_eq_zero_iff_eq_neg]
    simp only [Matrix.of_apply, Matrix.submatrix_apply, E, Matrix.one_apply, iff]
  rw [eq]
  apply (Matrix.rank_submatrix_le E _ _).trans
  apply (Matrix.rank_le_card_width E).trans
  simp [ZMod.card]

/-- Binary rank of joint equality for any ordered pair of modes. -/
theorem joint_equality_rank [Fintype B] (P : B → Circuit X Y J I D) (j l : J) :
    (Matrix.of fun x y => if N.jointColor P j x y = N.jointColor P l x y
      then (1 : ZMod 2) else 0).rank ≤
      3 ^ Fintype.card D * ∏ i, (2 * (P i).odd.card + 1) := by
  classical
  let M (s : Finset B) : Matrix X Y (ZMod 2) := Matrix.of fun x y =>
    if (∀ i ∈ s, (P i).parity j x y = (P i).parity l x y) ∧ N.score j x y = N.score l x y
    then 1 else 0
  have bound (s : Finset B) : (M s).rank ≤
      3 ^ Fintype.card D * ∏ i ∈ s, (2 * (P i).odd.card + 1) := by
    induction s using Finset.induction_on with
    | empty => simpa [M] using N.score_equality_rank j l
    | @insert i s hi ih =>
      let A : Matrix X Y (ZMod 2) := Matrix.of fun x y =>
        if (P i).parity j x y = (P i).parity l x y then 1 else 0
      have eq : M (insert i s) = A.hadamard (M s) := by
        ext x y
        by_cases h : (P i).parity j x y = (P i).parity l x y <;>
          simp [M, A, Matrix.hadamard_apply, h]
      rw [eq, Finset.prod_insert hi, mul_left_comm]
      exact (hadamard_rank_le A (M s)).trans (Nat.mul_le_mul ((P i).parity_equality_rank j l) ih)
  simpa [M, jointColor, funext_iff] using bound Finset.univ

end Circuit

end VectorScores
