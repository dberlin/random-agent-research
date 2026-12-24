module

public import JointKernel

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

private theorem basis_eval {F X : Type} [Field F] [Fintype X]
    {U : Submodule F (X → F)} (u : U) (x : X) :
    u.val x = ∑ i, (finBasis F U i).val x * (finBasis F U).repr u i := by
  have h := congrArg U.subtype ((finBasis F U).sum_repr u)
  simpa only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]
    using congrFun h.symm x

/-- Expand every fibre with the same two support bases, paying once for
each generator and once for each basis vector on either axis. -/
theorem expand_cylinders {F X Y I Z : Type} [Field F] [Fintype X] [Fintype Y] [Fintype I]
    (g : I → X → Y → F) (U : Submodule F (X → F)) (V : Submodule F (Y → F))
    (row : Z → X → Y → F) (mem : ∀ z, row z ∈ span F (Set.range g) ⊔ cylinders U V) :
    ∃ (c : I → Z → F) (a : Fin (finrank F U) → X → F)
      (b : Fin (finrank F U) → Z → Y → F) (d : Fin (finrank F V) → Y → F)
      (e : Fin (finrank F V) → Z → X → F), ∀ z x y,
      row z x y = (∑ i, g i x y * c i z) + (∑ i, a i x * b i z y) + ∑ i, d i y * e i z x := by
  have decomp (z : Z) : ∃ (c : I → F) (u : Y → U) (v : X → V), ∀ x y,
      row z x y = (∑ i, g i x y * c i) + (u y).val x + (v x).val y := by
    obtain ⟨A, hA, B, hB, h⟩ := mem_sup.mp (mem z)
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun F).mp hA
    obtain ⟨P, hP, Q, hQ, rfl⟩ := mem_sup.mp hB
    refine ⟨c, fun y => ⟨fun x => P x y, (mem_iInf _).mp hP y⟩,
      fun x => ⟨Q x, (mem_iInf _).mp hQ x⟩, fun x y => ?_⟩
    rw [← h]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, add_assoc]
  choose c u v h using decomp
  refine ⟨fun i z => c z i, fun i => (finBasis F U i).val,
    fun i z y => (finBasis F U).repr (u z y) i, fun i => (finBasis F V i).val,
    fun i z x => (finBasis F V).repr (v z x) i, fun z x y => ?_⟩
  rw [h z x y, basis_eval (u z y) x, basis_eval (v z x) y]

#check expand_cylinders
#print axioms expand_cylinders

end SliceCore.Block.JointKernel
