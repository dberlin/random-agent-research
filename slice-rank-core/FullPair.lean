module

public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace SliceCore.Block.FullPair
open Classical Module

variable {X Y Z F : Type} [Field F] {k : ℕ}

/-- Pivot rows and columns retained for the hyperplane construction. The remaining
rows vanish; the remaining columns need not vanish. -/
structure Frame (X Y F : Type) [Field F] (k : ℕ) where
  matrix : Matrix X Y F
  row : Fin k ↪ X
  col : Fin k ↪ Y
  minor : matrix.submatrix row col = 1
  off : ∀ x, x ∉ Set.range row → ∀ y, matrix x y = 0

theorem Frame.rank [Fintype Y] (P : Frame X Y F k) : P.matrix.rank = k := by
  apply le_antisymm
  · have ub := P.matrix.rank_le_card_of_support_subset (Finset.univ.image P.row)
    rw [Finset.card_image_of_injective _ P.row.injective, Finset.card_univ,
      Fintype.card_fin] at ub
    apply ub
    rw [Function.support_subset_iff']
    intro x hx
    exact funext (P.off x (by simpa using hx))
  · have lb := P.matrix.rank_submatrix_le P.row P.col
    rwa [P.minor, Matrix.rank_one, Fintype.card_fin] at lb

variable [Fintype X] [Fintype Y]

/-- Adding the requested entry to an occupied row in a spare column does not
change the pivot minor. This also works in characteristic two. -/
theorem unit_difference [DecidableEq X] [DecidableEq Y] (hk : 0 < k)
    (hx : k ≤ Fintype.card X) (hy : k + 1 ≤ Fintype.card Y) (x : X) (y : Y) :
    ∃ A B : Frame X Y F k, A.matrix - B.matrix = Matrix.single x y 1 := by
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card X by simpa using hx)
  let r := u.trans (Equiv.swap (u ⟨0, hk⟩) x).toEmbedding
  have hr : x ∈ Set.range r := ⟨⟨0, hk⟩, Equiv.swap_apply_left _ _⟩
  have size : Fintype.card (Fin k) ≤ Fintype.card {v : Y // v ≠ y} := by
    rw [Fintype.card_subtype_compl (· = y), Fintype.card_fin]
    simpa using Nat.le_sub_one_of_lt hy
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le size
  let c := v.trans (Function.Embedding.subtype (· ≠ y))
  let M : Matrix X Y F := Matrix.of fun a b =>
    if ∃ i, r i = a ∧ c i = b then 1 else 0
  have minor : M.submatrix r c = 1 := by
    ext i j
    simp [M, Matrix.one_apply, r.injective.eq_iff, c.injective.eq_iff]
  have off (a : X) (ha : a ∉ Set.range r) (b : Y) : M a b = 0 := by
    exact ite_eq_right fun ⟨i, hi, _⟩ => ha ⟨i, hi⟩
  refine ⟨⟨M + Matrix.single x y 1, r, c, ?_, ?_⟩, ⟨M, r, c, minor, off⟩,
    add_sub_cancel_left _ _⟩
  · rw [← minor]
    ext i j
    have h : y ≠ c j := (v j).property.symm
    simp [h]
  · intro a ha b
    have h : x ≠ a := fun e => ha (e ▸ hr)
    simp [off a ha, h]

/-- The matrix contraction, followed by a linear functional on the third axis. -/
def product (M : Matrix X Y F) (α : Dual F (Z → F)) :
    Dual F (X × Y × Z → F) where
  toFun T := α (fun z => ∑ x, ∑ y, M x y * T (x, y, z))
  map_add' T U := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact map_add α (fun z => ∑ x, ∑ y, M x y * T (x, y, z))
      (fun z => ∑ x, ∑ y, M x y * U (x, y, z))
  map_smul' a T := by
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum]
    exact map_smul α a (fun z => ∑ x, ∑ y, M x y * T (x, y, z))

theorem product_apply (M : Matrix X Y F) (α : Dual F (Z → F)) (T : X × Y × Z → F) :
    product M α T = α (fun z => ∑ x, ∑ y, M x y * T (x, y, z)) := rfl

variable [Fintype Z]

/-- Each standard coordinate of the full dual is a difference of two probes. -/
theorem span_products (hk : 0 < k) (hx : k ≤ Fintype.card X)
    (hy : k + 1 ≤ Fintype.card Y) :
    Submodule.span F (Set.range (fun p : Frame X Y F k × Z =>
      product p.1.matrix (LinearMap.proj p.2))) = ⊤ := by
  let b := (Pi.basisFun F (X × Y × Z)).dualBasis
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x, y, z⟩, rfl⟩
  obtain ⟨A, B, diff⟩ := unit_difference (F := F) hk hx hy x y
  have eq : b (x, y, z) = product A.matrix (LinearMap.proj z) -
      product B.matrix (LinearMap.proj z) := by
    apply LinearMap.ext
    intro T
    rw [LinearMap.sub_apply, product_apply, product_apply, LinearMap.proj_apply,
      LinearMap.proj_apply]
    simp only [b, Basis.dualBasis_apply, Pi.basisFun_repr, ← Finset.sum_sub_distrib,
      ← sub_mul, ← Matrix.sub_apply, diff]
    simp [Matrix.single_apply, ite_mul, ite_and]
  rw [eq]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨(A, z), rfl⟩)
    (Submodule.subset_span ⟨(B, z), rfl⟩)

/-- The selected probes are indexed by the original grid, so no cardinality
conversion is needed when using the dual vectors as output rows. -/
theorem exists_pair_basis (hk : 0 < k) (hx : k ≤ Fintype.card X)
    (hy : k + 1 ≤ Fintype.card Y) :
    ∃ (b : Basis (X × Y × Z) F (Dual F (X × Y × Z → F)))
      (P : X × Y × Z → Frame X Y F k) (z : X × Y × Z → Z),
      ∀ i, (P i).matrix.rank = k ∧ (LinearMap.proj (z i) : Dual F (Z → F)) ≠ 0 ∧
        b i = product (P i).matrix (LinearMap.proj (z i)) := by
  let f (p : Frame X Y F k × Z) := product p.1.matrix (LinearMap.proj p.2)
  obtain ⟨ι, a, _, span, li⟩ := exists_linearIndependent' F f
  let b := Basis.mk li (span.trans (span_products hk hx hy)).ge
  let e := b.indexEquiv (Pi.basisFun F (X × Y × Z)).dualBasis
  refine ⟨b.reindex e, fun i => (a (e.symm i)).1, fun i => (a (e.symm i)).2,
    fun i => ⟨Frame.rank _, ?_, ?_⟩⟩
  · intro h
    exact one_ne_zero (congrArg (fun l : Dual F (Z → F) => l (fun _ => 1)) h)
  · rw [Basis.reindex_apply, Basis.mk_apply]
    rfl

#check unit_difference
#print axioms unit_difference
#check Frame.rank
#print axioms Frame.rank
#check product_apply
#check exists_pair_basis
#print axioms exists_pair_basis

end SliceCore.Block.FullPair
