module

public import JointKernel

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F X Y : Type} [Field F]

private def colSpace (U : Submodule F (X → F)) : Submodule F (X → Y → F) :=
  ⨅ j : Y, U.comap (LinearMap.pi fun i : X => (LinearMap.proj j).comp (LinearMap.proj i))

private def rowSpace (V : Submodule F (Y → F)) : Submodule F (X → Y → F) :=
  ⨅ i : X, V.comap (LinearMap.proj i)

private def colEquiv (U : Submodule F (X → F)) : colSpace (Y := Y) U ≃ₗ[F] (Y → U) where
  toFun A j := ⟨fun i => A.val i j, (mem_iInf _).mp A.property j⟩
  invFun a := ⟨fun i j => (a j).val i, (mem_iInf _).mpr fun j => (a j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def rowEquiv (V : Submodule F (Y → F)) : rowSpace (X := X) V ≃ₗ[F] (X → V) where
  toFun A i := ⟨A.val i, (mem_iInf _).mp A.property i⟩
  invFun a := ⟨fun i => (a i).val, (mem_iInf _).mpr fun i => (a i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem transform_rows [Fintype X] {Z : Type} (V : Submodule F (Y → F))
    (A : X → Y → F) (h : ∀ i, A i ∈ V) (T : (X → F) →ₗ[F] (Z → F)) (z : Z) :
    (fun j => T (fun i => A i j) z) ∈ V := by
  have eq : (fun j => T (fun i => A i j) z) =
      ∑ i, T (fun k => if i = k then 1 else 0) z • A i := by
    funext j
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [eq]
  exact V.sum_mem fun i _ => V.smul_mem _ (h i)

variable [Fintype X] [Fintype Y]

/-- In column coordinates for `U`, the intersection consists of independent rows in `V`.
Extend the coordinate map by a projection to see that it preserves the row constraint. -/
private theorem finrank_overlap (U : Submodule F (X → F)) (V : Submodule F (Y → F)) :
    finrank F ↥(colSpace U ⊓ rowSpace V : Submodule F (X → Y → F)) =
      finrank F U * finrank F V := by
  obtain ⟨L, hL⟩ := U.exists_isCompl
  let I := Fin (finrank F U)
  let e : U ≃ₗ[F] (I → F) := (finBasis F U).equivFun
  let S : Submodule F (X → Y → F) := colSpace U ⊓ rowSpace V
  let col (A : S) (j : Y) : U := ⟨fun i => A.val i j, (mem_iInf _).mp A.property.1 j⟩
  have forward (A : S) (k : I) : (fun j => e (col A j) k) ∈ V := by
    have h := transform_rows V A.val (fun i => (mem_iInf _).mp A.property.2 i)
      (e.toLinearMap.comp (U.projectionOnto L hL)) k
    change (fun j => e (U.projectionOnto L hL (col A j).val) k) ∈ V at h
    simpa only [projectionOnto_apply_left] using h
  let vec (a : I → V) (j : Y) := fun k => (a k).val j
  let E : S ≃ₗ[F] (I → V) :=
    { toFun := fun A k => ⟨fun j => e (col A j) k, forward A k⟩
      invFun := fun a => ⟨fun i j => (e.symm (vec a j)).val i,
        (mem_iInf _).mpr (fun j => (e.symm (vec a j)).property),
        (mem_iInf _).mpr (transform_rows V (fun k => (a k).val) (fun k => (a k).property)
          (U.subtype.comp e.symm.toLinearMap))⟩
      left_inv := by
        intro A
        apply Subtype.ext
        funext i j
        exact congrArg (fun u : U => u.val i) (e.symm_apply_apply (col A j))
      right_inv := by
        intro a
        funext k
        apply Subtype.ext
        funext j
        exact congrFun (e.apply_symm_apply (vec a j)) k
      map_add' := by
        intro A B
        funext k
        apply Subtype.ext
        funext j
        exact congrFun (map_add e (col A j) (col B j)) k
      map_smul' := by
        intro c A
        funext k
        apply Subtype.ext
        funext j
        exact congrFun (map_smul e c (col A j)) k }
  rw [E.finrank_eq, finrank_pi_fintype]
  simp [I]

/-- Exact dimension of the sum of the column and row cylinders, including empty axes. -/
theorem finrank_cylinders (U : Submodule F (X → F)) (V : Submodule F (Y → F)) :
    finrank F (cylinders U V) + finrank F U * finrank F V =
      finrank F U * Fintype.card Y + Fintype.card X * finrank F V := by
  have h := finrank_sup_add_finrank_inf_eq (colSpace (Y := Y) U) (rowSpace (X := X) V)
  rw [finrank_overlap, (colEquiv U).finrank_eq, (rowEquiv V).finrank_eq,
    finrank_pi_fintype, finrank_pi_fintype] at h
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card Y)] at h
  exact h

#check finrank_cylinders
#print axioms finrank_cylinders

end SliceCore.Block.JointKernel
