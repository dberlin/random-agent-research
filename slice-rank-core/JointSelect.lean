module

public import JointRestricted

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

/-- Select independent scalar coordinates of the test outputs on `W`.
Each selected pair retains one of the original row or column tests. -/
theorem select_readings {F X Y : Type} [Field F] [Fintype X] [Fintype Y] {s t q : ℕ}
    (W : Submodule F (X → Y → F)) (r : Fin s → Dual F (X → F))
    (c : Fin t → Dual F (Y → F)) (det : Detects W r c) (dim : finrank F W ≤ q) :
    ∃ (I : Type) (_ : Fintype I) (a : I → Dual F (X → F)) (b : I → Dual F (Y → F)),
      Fintype.card I ≤ q ∧ (∀ i, (∃ j, a i = r j) ∨ (∃ j, b i = c j)) ∧
      ∀ M ∈ W, (∀ i, b i (rowOutput (a i) M) = 0) → M = 0 := by
  let a : (Fin s × Y) ⊕ (Fin t × X) → Dual F (X → F) :=
    Sum.elim (fun p => r p.1) (fun p => LinearMap.proj p.2)
  let b : (Fin s × Y) ⊕ (Fin t × X) → Dual F (Y → F) :=
    Sum.elim (fun p => LinearMap.proj p.2) (fun p => c p.1)
  let v : (Fin s × Y) ⊕ (Fin t × X) → Dual F W :=
    fun k => ((b k).comp (rowOutput (a k))).domRestrict W
  obtain ⟨I,f,hf,hspan,hli⟩ := exists_linearIndependent' F v
  let _ := Fintype.ofInjective f hf
  refine ⟨I,inferInstance,a ∘ f,b ∘ f,?_,?_,?_⟩
  · exact hli.fintype_card_le_finrank.trans (Subspace.dual_finrank_eq.trans_le dim)
  · intro i
    change (∃ j, a (f i) = r j) ∨ (∃ j, b (f i) = c j)
    cases f i with
    | inl p => exact .inl ⟨p.1,rfl⟩
    | inr p => exact .inr ⟨p.1,rfl⟩
  · intro M hM hz
    have le : span F (Set.range v) ≤ LinearMap.ker (Dual.eval F W ⟨M,hM⟩) := by
      rw [← hspan, span_le]
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (hz i)
    have all_zero (k) : v k ⟨M,hM⟩ = 0 :=
      LinearMap.mem_ker.mp (le (subset_span (Set.mem_range_self k)))
    exact det M hM (fun i => funext fun y => all_zero (.inl (i,y)))
      (fun j => funext fun x => all_zero (.inr (j,x)))

#check select_readings
#print axioms select_readings

end SliceCore.Block.JointKernel
