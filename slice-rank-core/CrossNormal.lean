module

public import CrossOrder

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Module Block Block.TensorBasis

variable {K I : Type} [Field K] [Fintype I] [LinearOrder I] {m n p q : ℕ}
  {S U : Submodule K (Grid m n p → K)}

/-- The leading entries of any ordered grid can be prescribed simultaneously. -/
theorem interpolates (U : Submodule K (Grid m n p → K)) (e : Grid m n p ≃ I)
    (D : Finset (Grid m n p)) (mem : ∀ t, t ∈ D ↔ t ∈ Leads e U) :
    ∀ f : Grid m n p → K, ∃ T ∈ U, ∀ t ∈ D, f t = T t := by
  intro f
  obtain ⟨T,eq⟩ := pivotRestriction_surjective (fun j => LinearMap.proj (e.symm j)) U
    (fun j => f (e.symm j.val))
  refine ⟨T.val,T.property,fun t ht => ?_⟩
  have h : T.val (e.symm (e t)) = f (e.symm (e t)) := congrFun eq ⟨e t,(mem t).mp ht⟩
  simpa only [Equiv.symm_apply_apply] using h.symm

/-- Singleton corrections lie in the old space, so the target survives projection.
Separate it there using only leading entries of the projected augmented space. -/
theorem normal (H : Presentation S U q) (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z)
    (e : Grid A.size B.size C.size ≃ I) {T : Grid m n p → K}
    (bad : T ∉ S) (aug : U = S ⊔ Submodule.span K {T}) :
    ∃ L : Grid A.size B.size C.size → K,
      (∀ t, L t ≠ 0 → t ∈ Leads e (U.map (tripleMap A.out B.out C.out))) ∧
      (∀ v ∈ S, (∑ t, L t * tripleMap A.out B.out C.out v t) = 0) ∧
      (∑ t, L t * tripleMap A.out B.out C.out T t) = 1 := by
  let O := tripleMap A.out B.out C.out
  have survives : O T ∉ S.map O := by
    rintro ⟨v,hv,eq⟩
    apply bad
    have err := H.correction A B C (T - v)
    change T - v - tripleMap A.ext B.ext C.ext (O (T - v)) ∈ S at err
    rw [map_sub,eq,sub_self,map_zero,sub_zero] at err
    simpa only [sub_add_cancel] using S.add_mem err hv
  have projected := congrArg (Submodule.map O) aug
  rw [Submodule.map_sup,Submodule.map_span,Set.image_singleton] at projected
  let read : I → Dual K (Grid A.size B.size C.size → K) := fun j => LinearMap.proj (e.symm j)
  have inj : Function.Injective (fun v => fun j => read j v) := by
    intro v w eq
    funext t
    have h : v (e.symm (e t)) = w (e.symm (e t)) := congrFun eq (e t)
    simpa only [Equiv.symm_apply_apply] using h
  obtain ⟨c,supp,kill,unit⟩ := normalProbe read inj (S.map O) (O T) survives
  rw [← projected] at supp
  have reindex (v) : (∑ t, c (e t) * O v t) = ∑ j, c j * read j (O v) := by
    change _ = ∑ j, c j * O v (e.symm j)
    simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun j => c j * O v (e.symm j))
  refine ⟨fun t => c (e t),fun t ht => ?_,fun v hv => (reindex v).trans (kill _ ⟨v,hv,rfl⟩),
    (reindex T).trans unit⟩
  exact not_not.mp fun h => ht (supp (e t) h)

#check interpolates
#print axioms interpolates
#check normal
#print axioms normal
end SliceCore.Corner.Cross
