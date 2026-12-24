module

public import JointRestricted

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

/-- One column detects the entire space, but no enlargement of the second
output axis can compensate for shrinking the first below the dimension. -/
theorem one_column_sharp (F X : Type) [Field F] [Fintype X] :
    let W := (⊤ : Submodule F (X → Unit → F))
    finrank F W = Fintype.card X ∧
      Detects W (s := 0) (t := 1) Fin.elim0 (fun _ => LinearMap.proj ()) ∧
      ∀ (A B : Type) [Fintype A] (P : (X → F) →ₗ[F] (A → F))
        (Q : (Unit → F) →ₗ[F] (B → F)),
        Set.InjOn (compressPair P Q) W → Fintype.card X ≤ Fintype.card A := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_top, Module.finrank_pi_fintype]
    simp
  · intro M _ _ hc
    funext x u
    exact congrFun (hc 0) x
  · intro A B _ P Q inj
    have hP : Function.Injective P := by
      intro u v h
      have eq : (fun x (_ : Unit) => u x) = (fun x (_ : Unit) => v x) := by
        apply inj Submodule.mem_top Submodule.mem_top
        funext a
        change Q (fun _ => P u a) = Q (fun _ => P v a)
        rw [h]
      exact funext fun x => congrFun (congrFun eq x) ()
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hP

variable {F X Y A B : Type} [Field F] [Fintype X]

/-- Pull the specified tests back through a faithful compression. No
injectivity on their individual output spaces is needed in this direction. -/
theorem detects_of_compressPair [Fintype A] {s t : ℕ} (W : Submodule F (X → Y → F))
    (P : (X → F) →ₗ[F] (A → F)) (Q : (Y → F) →ₗ[F] (B → F))
    (r : Fin s → Dual F (A → F)) (c : Fin t → Dual F (B → F))
    (inj : Set.InjOn (compressPair P Q) W) (det : Detects (W.map (compressPair P Q)) r c) :
    Detects W (fun i => (r i).comp P) (fun j => (c j).comp Q) := by
  intro M hM hr hc
  apply inj hM W.zero_mem
  rw [map_zero]
  apply det _ ⟨M,hM,rfl⟩
  · intro i
    rw [rowOutput_compressPair, hr i, map_zero]
  · intro j
    rw [colOutput_compressPair, hc j, map_zero]

#check one_column_sharp
#print axioms one_column_sharp
#check detects_of_compressPair
#print axioms detects_of_compressPair

end SliceCore.Block.JointKernel
