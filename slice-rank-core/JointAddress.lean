module

public import JointRestricted

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

/-- Pack the distinct readings into `q` coordinates, putting those shared with `r` first. -/
theorem prefix_address {F V I : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype I]
    {s q : ℕ} (a : I → Dual F V) (r : Fin s → Dual F V) (size : Fintype.card I ≤ q) :
    ∃ (P : V →ₗ[F] (Fin q → F)) (u : I → Fin q),
      (∀ i, (LinearMap.proj (u i)).comp P = a i) ∧ ∀ i, (∃ j, a i = r j) → (u i).val < s := by
  let p (x : Set.range a) := x.val ∈ Set.range r
  have small : Fintype.card (Subtype p) ≤ s := by
    let f (x : Subtype p) : Set.range r := ⟨x.val.val, x.property⟩
    have inj : Function.Injective f := by
      intro x y h
      have eq := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext eq)
    exact (Fintype.card_le_of_injective f inj).trans (by simpa using Fintype.card_range_le r)
  let e := (Equiv.sumCompl p).symm.trans
    ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finSumFinEquiv)
  have bound : Fintype.card (Subtype p) + Fintype.card {x // ¬p x} ≤ q := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_congr e).symm.le.trans ((Fintype.card_range_le a).trans size)
  let addr := e.toEmbedding.trans (Fin.castLEEmb bound)
  let P := LinearMap.pi (Function.extend addr Subtype.val (fun _ => 0))
  let u (i : I) := addr (Set.rangeFactorization a i)
  refine ⟨P, u, fun i => ?_, fun i h => ?_⟩
  · apply LinearMap.ext
    intro v
    change Function.extend addr Subtype.val (fun _ => 0) (addr (Set.rangeFactorization a i)) v = _
    rw [addr.injective.extend_apply]
    rfl
  · obtain ⟨j, hj⟩ := h
    let x : Subtype p := ⟨Set.rangeFactorization a i, j, hj.symm⟩
    change (e ((Equiv.sumCompl p) (Sum.inl x))).val < s
    unfold e
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact lt_of_lt_of_le ((Fintype.equivFin _ x).isLt) small

#check prefix_address
#print axioms prefix_address

end SliceCore.Block.JointKernel
