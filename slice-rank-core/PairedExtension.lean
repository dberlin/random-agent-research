module

public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
namespace SliceCore.Block.Paired
open Classical Module

variable {X Y I J F K : Type} [Field F] [Field K] [Fintype I] [Fintype J]

/-- Transfer a maximal minor by first selecting independent columns,
    then independent rows on those columns. -/
private theorem rank_le_of_minors (A : Matrix I J F) (B : Matrix I J K)
    (keep : ∀ (L : Type) [Fintype L] [DecidableEq L] (u : L → I) (v : L → J),
      (A.submatrix u v).det ≠ 0 → (B.submatrix u v).det ≠ 0) : A.rank ≤ B.rank := by
  obtain ⟨L, v, hv, sv, lv⟩ := exists_linearIndependent' F A.col
  let _ := Fintype.ofInjective v hv
  let C := A.submatrix id v
  have cols : A.rank = C.rank := by
    rw [A.rank_eq_finrank_span_cols, C.rank_eq_finrank_span_cols, ← sv]
    rfl
  have width : C.rank = Fintype.card L := by
    rw [C.rank_eq_finrank_span_cols]
    exact finrank_span_eq_card lv
  obtain ⟨R, u, hu, su, lu⟩ := exists_linearIndependent' F C.row
  let _ := Fintype.ofInjective u hu
  have height : C.rank = Fintype.card R := by
    rw [C.rank_eq_finrank_span_row, ← su, finrank_span_eq_card lu]
  let e := Fintype.equivOfCardEq (width.symm.trans height)
  have minor : (A.submatrix (u ∘ e) v).det ≠ 0 := by
    rw [← Matrix.nonsingular_iff_det_ne_zero]
    exact Matrix.Nonsingular.of_linearIndependent_row (lu.comp e e.injective)
  rw [cols, width, ← Matrix.rank_of_det_ne_zero (keep L _ _ minor)]
  exact Matrix.rank_submatrix_le _ _ _

/-- Scalar extension preserves the rank of every rectangular matrix. -/
theorem rank_extension (e : F →+* K) (A : Matrix I J F) : (A.map e).rank = A.rank := by
  apply le_antisymm
  · apply rank_le_of_minors
    intro L _ _ u v h
    rw [← e.map_det_submatrix] at h
    exact fun hz => h (by rw [hz, map_zero])
  · apply rank_le_of_minors
    intro L _ _ u v h
    rw [← e.map_det_submatrix]
    exact (map_ne_zero e).mpr h

private theorem span_rank (M : I → J → X → Y → F) :
    finrank F (Submodule.span F (Set.range fun p : I × J => M p.1 p.2)) =
      (Matrix.of fun t : X × Y => fun p : I × J => M p.1 p.2 t.1 t.2).rank := by
  rw [← (LinearEquiv.curry F F X Y).symm.finrank_map_eq, Submodule.map_span,
    ← Set.range_comp, Matrix.rank_eq_finrank_span_cols]
  rfl

variable [Fintype X] [Fintype Y]

/-- The weighted observation and the space of tables retain their ranks
    under the same scalar extension, including for an empty grid. -/
theorem paired_extension (e : F →+* K) (M : I → J → X → Y → F) (f : X → Y → F) :
    (Matrix.of fun i j => ∑ x, ∑ y, e (f x y) * e (M i j x y)).rank =
      (Matrix.of fun i j => ∑ x, ∑ y, f x y * M i j x y).rank ∧
    finrank K (Submodule.span K (Set.range fun p : I × J => fun x y => e (M p.1 p.2 x y))) =
      finrank F (Submodule.span F (Set.range fun p : I × J => M p.1 p.2)) := by
  constructor
  · rw [← rank_extension e (Matrix.of fun i j => ∑ x, ∑ y, f x y * M i j x y)]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul]
  · rw [span_rank (fun i j x y => e (M i j x y)), span_rank M]
    exact rank_extension e _

/-- It suffices to prove a rank bound after passing to infinite fields.
    The function `bound` may use the exact dimension, without monotonicity. -/
theorem paired_descent (M : I → J → X → Y → F) (f : X → Y → F) (bound : ℕ → ℕ)
    (over : ∀ (E : Type) [Field E] [Infinite E] (e : F →+* E),
      (Matrix.of fun i j => ∑ x, ∑ y, e (f x y) * e (M i j x y)).rank ≤
        bound (finrank E (Submodule.span E
          (Set.range fun p : I × J => fun x y => e (M p.1 p.2 x y))))) :
    (Matrix.of fun i j => ∑ x, ∑ y, f x y * M i j x y).rank ≤
      bound (finrank F (Submodule.span F (Set.range fun p : I × J => M p.1 p.2))) := by
  let e := algebraMap F (AlgebraicClosure F)
  obtain ⟨obs, dim⟩ := paired_extension e M f
  rw [← obs, ← dim]
  exact over _ e

#check rank_extension
#print axioms rank_extension
#check paired_extension
#print axioms paired_extension
#check paired_descent
#print axioms paired_descent
end SliceCore.Block.Paired
