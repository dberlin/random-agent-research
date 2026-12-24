module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Lattice.Nat

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical MvPolynomial Module

variable {F σ J : Type*} [Field F]

/-- A finite list of nonzero polynomials over `F` simultaneously avoids zero on
    the grid over any prescribed infinite subfield. -/
theorem avoid_grid_zeros [Finite J] (B : Subfield F) [Infinite B]
    (p : J → MvPolynomial σ F) (hp : ∀ j, p j ≠ 0) :
    ∃ x : σ → B, ∀ j, eval (fun i => (x i : F)) (p j) ≠ 0 := by
  let _ := Fintype.ofFinite J
  have ne : ∏ j, p j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hp j
  have inf : (B : Set F).Infinite := Set.infinite_coe_iff.mp (inferInstance : Infinite B)
  by_contra h
  apply ne
  apply MvPolynomial.funext_set (fun _ => (B : Set F)) (fun _ => inf)
  intro y hy
  rw [map_zero, map_prod]
  by_contra hn
  exact h ⟨fun i => ⟨y i, hy i (Set.mem_univ i)⟩,
    fun j => Finset.prod_ne_zero_iff.mp hn j (Finset.mem_univ j)⟩

/-- Pick independent columns and then independent rows of a maximal-rank
    specialization. The resulting minor certifies maximal rank wherever nonzero. -/
private theorem rank_certificate {R C : Type*} [Finite R] [Fintype C]
    (M : Matrix R C (MvPolynomial σ F)) :
    ∃ p : MvPolynomial σ F, p ≠ 0 ∧ ∀ x : σ → F, eval x p ≠ 0 → ∀ y : σ → F,
      (M.map (eval y)).rank ≤ (M.map (eval x)).rank := by
  let f (y : σ → F) := (M.map (eval y)).rank
  have bound : BddAbove (Set.range f) := by
    refine ⟨Fintype.card C, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact Matrix.rank_le_card_width _
  obtain ⟨z, hz⟩ := Nat.sSup_mem (Set.range_nonempty f) bound
  let A := M.map (eval z)
  obtain ⟨K, c, hc, sc, lc⟩ := exists_linearIndependent' F A.col
  let _ := Fintype.ofInjective c hc
  let D := A.submatrix id c
  have cols : A.rank = D.rank := by
    rw [A.rank_eq_finrank_span_cols, D.rank_eq_finrank_span_cols, ← sc]
    rfl
  have width : D.rank = Fintype.card K := by
    rw [D.rank_eq_finrank_span_cols]
    exact finrank_span_eq_card lc
  obtain ⟨L, r, hr, sr, lr⟩ := exists_linearIndependent' F D.row
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofInjective r hr
  have height : D.rank = Fintype.card L := by
    rw [D.rank_eq_finrank_span_row, ← sr, finrank_span_eq_card lr]
  let e := Fintype.equivOfCardEq (width.symm.trans height)
  let p := (M.submatrix (r ∘ e) c).det
  have good : eval z p ≠ 0 := by
    unfold p
    rw [RingHom.map_det_submatrix, ← Matrix.nonsingular_iff_det_ne_zero]
    exact Matrix.Nonsingular.of_linearIndependent_row (lr.comp e e.injective)
  refine ⟨p, fun h => good (by rw [h, map_zero]), ?_⟩
  intro x hx y
  unfold p at hx
  rw [RingHom.map_det_submatrix] at hx
  calc
    f y ≤ sSup (Set.range f) := le_csSup bound (Set.mem_range_self y)
    _ = A.rank := hz.symm
    _ = Fintype.card K := cols.trans width
    _ = ((M.map (eval x)).submatrix (r ∘ e) c).rank := (Matrix.rank_of_det_ne_zero hx).symm
    _ ≤ _ := Matrix.rank_submatrix_le _ _ _

/-- One assignment over `B` maximizes every rank simultaneously, even against
    arbitrary `F`-valued assignments and with different shapes for each matrix. -/
theorem generic_grid [Finite J] (B : Subfield F) [Infinite B]
    {R C : J → Type*} [∀ j, Finite (R j)] [∀ j, Fintype (C j)]
    (M : ∀ j, Matrix (R j) (C j) (MvPolynomial σ F)) :
    ∃ x : σ → B, ∀ j (y : σ → F),
      ((M j).map (eval y)).rank ≤ ((M j).map (eval fun i => (x i : F))).rank := by
  choose p hp cert using fun j => rank_certificate (M j)
  obtain ⟨x, hx⟩ := avoid_grid_zeros B p hp
  exact ⟨x, fun j => cert j _ (hx j)⟩

#check avoid_grid_zeros
#print axioms avoid_grid_zeros
#check generic_grid
#print axioms generic_grid
end SliceCore.Block
