module

public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace SliceCore.Block.Joint
open Module Submodule

variable {F X Y Z I J : Type*} [Field F]

/-- A coordinate restriction common to all rows takes a spanning family to a
spanning family. It suffices to test membership on the chosen rows. -/
private theorem restrict_rows (A : Matrix Y J F) (u : I → Y)
    (hu : span F (Set.range (A.row ∘ u)) = span F (Set.range A.row))
    (c : X → J) (W : Submodule F (X → F))
    (h : ∀ i, (fun x => A (u i) (c x)) ∈ W) (y : Y) :
    (fun x => A y (c x)) ∈ W := by
  have le : span F (Set.range A.row) ≤ W.comap (LinearMap.funLeft F F c) := by
    rw [← hu]
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  exact le (subset_span (Set.mem_range_self y))

/-- Selecting spanning rows in the two complementary flattenings preserves
the entire joint `X`-rank on the resulting coordinate rectangle. -/
theorem rank_project [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
    (T : X → Y → Z → F) (u : I → Y) (v : J → Z)
    (hu : span F (Set.range fun i (p : X × Z) => T p.1 (u i) p.2) =
      span F (Set.range fun y (p : X × Z) => T p.1 y p.2))
    (hv : span F (Set.range fun j (p : X × Y) => T p.1 p.2 (v j)) =
      span F (Set.range fun z (p : X × Y) => T p.1 p.2 z)) :
    (Matrix.of fun x (p : Y × Z) => T x p.1 p.2).rank =
      (Matrix.of fun x (p : I × J) => T x (u p.1) (v p.2)).rank := by
  let A := Matrix.of fun x (p : Y × Z) => T x p.1 p.2
  let B := A.submatrix id (Prod.map u v)
  refine le_antisymm ?_ (A.rank_submatrix_le id (Prod.map u v))
  change A.rank ≤ B.rank
  rw [A.rank_eq_finrank_span_cols, B.rank_eq_finrank_span_cols]
  have := Module.Finite.span_of_finite F (Set.finite_range B.col)
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨⟨y, z⟩, rfl⟩
  refine restrict_rows (Matrix.of fun y (p : X × Z) => T p.1 y p.2) u hu
    (fun x => (x, z)) _ ?_ y
  intro i
  refine restrict_rows (Matrix.of fun z (p : X × Y) => T p.1 p.2 z) v hv
    (fun x => (x, u i)) _ ?_ z
  intro j
  exact subset_span (Set.mem_range_self (f := B.col) (i, j))

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Theorem 23, high slices: the joint `X`-rank costs at most the joint
`Y`-rank times the dimension of the family of `X × Y` slices indexed by `Z`. -/
theorem rank_le_mul_rank (T : X → Y → Z → F) :
    (Matrix.of fun x (p : Y × Z) => T x p.1 p.2).rank ≤
      (Matrix.of fun y (p : X × Z) => T p.1 y p.2).rank *
      (Matrix.of fun z (p : X × Y) => T p.1 p.2 z).rank := by
  let A := Matrix.of fun y (p : X × Z) => T p.1 y p.2
  let B := Matrix.of fun z (p : X × Y) => T p.1 p.2 z
  obtain ⟨I, u, iu, hu, lu⟩ := exists_linearIndependent' F A.row
  obtain ⟨J, v, iv, hv, lv⟩ := exists_linearIndependent' F B.row
  let _ := Fintype.ofInjective u iu
  let _ := Fintype.ofInjective v iv
  rw [rank_project T u v hu hv, A.rank_eq_finrank_span_row, B.rank_eq_finrank_span_row,
    ← hu, ← hv, finrank_span_eq_card lu, finrank_span_eq_card lv, ← Fintype.card_prod]
  exact Matrix.rank_le_card_width _

/-- Moving `Y` from the column index into the row index costs at most its
cardinality. All the other column axes remain grouped in `Z`. -/
theorem rank_move (T : X → Y → Z → F) :
    (Matrix.of fun (p : X × Y) z => T p.1 p.2 z).rank ≤
      (Matrix.of fun x (p : Y × Z) => T x p.1 p.2).rank * Fintype.card Y := by
  rw [← Matrix.rank_transpose]
  refine (rank_le_mul_rank (fun z x y => T x y z)).trans (Nat.mul_le_mul ?_ ?_)
  · exact (Matrix.of fun x (p : Y × Z) => T x p.1 p.2).rank_submatrix_le id Prod.swap
  · exact Matrix.rank_le_card_height _

#check rank_project
#print axioms rank_project
#check rank_le_mul_rank
#print axioms rank_le_mul_rank
#check rank_move
#print axioms rank_move

end SliceCore.Block.Joint
