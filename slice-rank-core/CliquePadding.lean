module

public import CliqueGeneric

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Clique
open Module Submodule MvPolynomial
variable {k I J O : Type} [Field k] [Fintype I] [Fintype J] {t e : ℕ}

/-- Each new parameter has its own fresh line, with the same nonzero
linear form on the input. -/
def pad (A : J → Matrix O I k) (d : ℕ) (j : J) : Matrix (O ⊕ Fin d) (I ⊕ Fin d) k :=
  Matrix.fromBlocks (A j) 0 0 1

omit [Fintype J] in
private theorem pad_apply (A : J → Matrix O I k) (d : ℕ) (j : J) (v : I ⊕ Fin d → k) :
    (pad A d j).mulVecLin v = Sum.elim ((A j).mulVecLin (v ∘ Sum.inl)) (v ∘ Sum.inr) := by
  simp only [pad,Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    Matrix.one_mulVec,zero_add,add_zero]

omit [Fintype J] in
theorem pad_joint (A : J → Matrix O I k) (d : ℕ) (j₀ : J)
    (joint : ∀ v, (∀ j, (A j).mulVecLin v = 0) → v = 0)
    (v : I ⊕ Fin d → k) (z : ∀ j, (pad A d j).mulVecLin v = 0) : v = 0 := by
  simp only [pad_apply] at z
  funext i
  cases i with
  | inl i => exact congrFun (joint (v ∘ Sum.inl) fun j => funext fun x => congrFun (z j) (.inl x)) i
  | inr i => exact congrFun (z j₀) (.inr i)

omit [Fintype J] in
theorem pad_price [Fintype O] (A : J → Matrix O I k) (d : ℕ) (j₀ : J)
    (pr : Price (fun j => (A j).mulVecLin) e) : Price (fun j => (pad A d j).mulVecLin) e := by
  intro U B sub
  let L := LinearMap.funLeft k k (Sum.inl : I → I ⊕ Fin d)
  let G := LinearMap.funLeft k k (Sum.inl : O → O ⊕ Fin d)
  have old : finrank k (U.map L) ≤ finrank k (B.map G) + e := by
    apply pr
    rintro j _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨_,sub j ⟨v,hv,rfl⟩,?_⟩
    rw [pad_apply]
    rfl
  let H := U ⊓ L.ker
  let C := B ⊓ G.ker
  let F : H →ₗ[k] C := (((pad A d j₀).mulVecLin).comp H.subtype).codRestrict C (by
    intro v
    refine ⟨sub j₀ ⟨v.val,v.property.1,rfl⟩,?_⟩
    change G ((pad A d j₀).mulVecLin v.val) = 0
    rw [pad_apply]
    change (A j₀).mulVecLin (L v.val) = 0
    rw [LinearMap.mem_ker.mp v.property.2,map_zero])
  have inj : Function.Injective F := by
    intro v w eq
    have h : (pad A d j₀).mulVecLin v.val = (pad A d j₀).mulVecLin w.val := congrArg Subtype.val eq
    rw [pad_apply,pad_apply] at h
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun ((LinearMap.mem_ker.mp v.property.2).trans
        (LinearMap.mem_ker.mp w.property.2).symm) i
    | inr i => exact congrFun h (.inr i)
  have le : finrank k (U ⊓ L.ker : Submodule k _) ≤ finrank k (B ⊓ G.ker : Submodule k _) :=
    LinearMap.finrank_le_finrank_of_injective inj
  rw [← rank_split U L, ← rank_split B G]
  omega

theorem pad_failure (A : J → Matrix O I k) (d : ℕ) (bad : genericFailure A t) :
    genericFailure (pad A d) t := by
  obtain ⟨v,nz,hv⟩ := bad
  refine ⟨Sum.elim v 0, fun h => nz (funext fun i => congrFun h (.inl i)),?_⟩
  funext p
  rcases p with ⟨a,x|x⟩
  · simpa [variableTests,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,pad] using
      congrFun hv (a,x)
  simp [variableTests,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,pad]

#check pad_joint
#print axioms pad_joint
#check pad_price
#print axioms pad_price
#check pad_failure
#print axioms pad_failure
end SliceCore.Block.JointKernel.Clique
