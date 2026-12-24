module

public import GenericGrid
public import NormalProbe

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module MvPolynomial

variable {I K F σ : Type} [Fintype I] [LinearOrder I] [Fintype K] [Field F]

/-- Select a set of rows, optionally after relabelling them. The index type
of the result is independent of the relabelling. -/
def rowTest {R : Type} (A : Matrix I K R) (s : Finset I) (r : I → I) : Matrix (↥s) K R :=
  A.submatrix (fun i => r i.val) id

omit [Fintype I] [LinearOrder I] in
private theorem rowTest_zero (A : Matrix I K F) (s : Finset I) (r : I → I) (u : K → F) :
    u ∈ LinearMap.ker (rowTest A s r).mulVecLin ↔ ∀ j ∈ s, A.mulVecLin u (r j) = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h j hj => congrFun h ⟨j,hj⟩, fun h => funext fun j => h j j.property⟩

/-- The rank jump when including the last row detects precisely a leading entry. -/
private theorem rowTest_jump (A : Matrix I K F) (r : I → I) (i : I) :
    (rowTest A (Finset.univ.filter (· < i)) r).rank <
      (rowTest A (Finset.univ.filter (· ≤ i)) r).rank ↔
      ∃ u : K → F, A.mulVecLin u (r i) ≠ 0 ∧ ∀ j < i, A.mulVecLin u (r j) = 0 := by
  let L := (rowTest A (Finset.univ.filter (· < i)) r).mulVecLin
  let R := (rowTest A (Finset.univ.filter (· ≤ i)) r).mulVecLin
  have left (u) : u ∈ L.ker ↔ ∀ j < i, A.mulVecLin u (r j) = 0 := by
    simp only [L, rowTest_zero, Finset.mem_filter, Finset.mem_univ, true_and]
  have right (u) : u ∈ R.ker ↔ ∀ j ≤ i, A.mulVecLin u (r j) = 0 := by
    simp only [R, rowTest_zero, Finset.mem_filter, Finset.mem_univ, true_and]
  have sub : R.ker ≤ L.ker := fun u h => (left u).mpr fun j hj => (right u).mp h j hj.le
  have l := L.finrank_range_add_finrank_ker
  have rnk := R.finrank_range_add_finrank_ker
  change finrank F L.range < finrank F R.range ↔ _
  constructor
  · intro jump
    by_contra! bad
    have rev : L.ker ≤ R.ker := by
      intro u hu
      apply (right u).mpr
      intro j hj
      rcases hj.eq_or_lt with eq | lt
      · subst j
        by_contra ne
        obtain ⟨j,lt,nz⟩ := bad u ne
        exact nz ((left u).mp hu j lt)
      exact (left u).mp hu j lt
    have := Submodule.finrank_mono rev
    omega
  · rintro ⟨u,hit,zero⟩
    have strict : R.ker < L.ker := lt_of_le_not_ge sub fun h =>
      hit ((right u).mp (h ((left u).mpr zero)) i le_rfl)
    have := Submodule.finrank_lt_finrank_of_lt strict
    omega

/-- A row permutation realized by a parameter change cannot alter the ranks
of any row tests at a simultaneous maximum. No rational function field is needed. -/
def MaximalTests (M : Matrix I K (MvPolynomial σ F)) (x : σ → F) : Prop :=
  ∀ (s : Finset I) (r : I → I) (y : σ → F),
    (rowTest (M.map (eval y)) s r).rank ≤ (rowTest (M.map (eval x)) s r).rank

omit [LinearOrder I] in
theorem maximal_tests {J : Type} [Finite J] {D : J → Type} [∀ j, Fintype (D j)]
    (B : Subfield F) [Infinite B] (M : ∀ j, Matrix I (D j) (MvPolynomial σ F)) :
    ∃ x : σ → B, ∀ j, MaximalTests (M j) (fun a => (x a : F)) := by
  let N (p : J × Finset I × (I → I)) := rowTest (M p.1) p.2.1 p.2.2
  obtain ⟨x,hx⟩ := generic_grid B (R := fun p : J × Finset I × (I → I) => ↥p.2.1)
    (C := fun p => D p.1) N
  exact ⟨x, fun j s r y => hx (j,s,r) y⟩

/-- Swap a lower coordinate into a pivot. The earlier rows of the lower
coordinate must move strictly before the old pivot, not necessarily before themselves. -/
theorem MaximalTests.lower {M : Matrix I K (MvPolynomial σ F)} {x : σ → F}
    (h : MaximalTests M x) (τ : I → I) (inv : Function.Involutive τ)
    (y : σ → F) (changeRows : M.map (eval y) = (M.map (eval x)).submatrix τ id)
    {i : I} (early : ∀ j < i, τ j < τ i)
    (pivot : τ i ∈ probePivots (fun j => LinearMap.proj j) (M.map (eval x)).mulVecLin.range) :
    i ∈ probePivots (fun j => LinearMap.proj j) (M.map (eval x)).mulVecLin.range := by
  let A := M.map (eval x)
  have eq (s : Finset I) : (rowTest A s τ).rank = (rowTest A s id).rank := by
    have f := h s id y
    have g := h s τ y
    rw [changeRows] at f g
    have undo : rowTest (A.submatrix τ id) s τ = rowTest A s id := by
      ext j k
      change A (τ (τ j.val)) k = A j.val k
      rw [inv j.val]
    change (rowTest (A.submatrix τ id) s τ).rank ≤ _ at g
    rw [undo] at g
    exact le_antisymm f g
  obtain ⟨⟨_,u,rfl⟩,hit,zero⟩ := mem_probePivots.mp pivot
  have jump := (rowTest_jump A τ i).mpr ⟨u,hit,fun j hj => zero _ (early j hj)⟩
  rw [eq,eq] at jump
  obtain ⟨w,nz,empty⟩ := (rowTest_jump A id i).mp jump
  exact mem_probePivots.mpr ⟨⟨_,w,rfl⟩,nz,empty⟩

#check maximal_tests
#print axioms maximal_tests
#check MaximalTests.lower
#print axioms MaximalTests.lower
end SliceCore.Block
