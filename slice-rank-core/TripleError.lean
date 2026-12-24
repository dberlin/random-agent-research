module

public import ProbeQuotient

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
variable {m n p q : ℕ} {F : Type} [Field F]

section
variable {X : Submodule F (Fin m → F)} {Y : Submodule F (Fin n → F)}
  {Z : Submodule F (Fin p → F)} (A : AxisCut X) (B : AxisCut Y) (C : AxisCut Z)
  (f : Grid A.size B.size C.size → F)

theorem tripleMap_ext_keep (i : Fin A.size) (j : Fin B.size) (k : Fin C.size) :
    tripleMap A.ext B.ext C.ext f (A.keep i, B.keep j, C.keep k) = f (i,j,k) := by
  change A.ext (fun x => B.ext (fun y => C.ext (fun z => f (x,y,z)) (C.keep k))
    (B.keep j)) (A.keep i) = _
  rw [A.at_keep, B.at_keep, C.at_keep]

theorem tripleMap_ext_off (t : Grid m n p)
    (h : ¬ (t.1 ∈ Set.range A.keep ∧ t.2.1 ∈ Set.range B.keep ∧ t.2.2 ∈ Set.range C.keep)) :
    tripleMap A.ext B.ext C.ext f t = 0 := by
  change A.ext (fun x => B.ext (fun y => C.ext (fun z => f (x,y,z)) t.2.2) t.2.1) t.1 = 0
  by_cases hi : t.1 ∈ Set.range A.keep
  · obtain ⟨i, ei⟩ := hi
    rw [← ei, A.at_keep]
    by_cases hj : t.2.1 ∈ Set.range B.keep
    · obtain ⟨j, ej⟩ := hj
      rw [← ej, B.at_keep]
      exact C.off _ _ fun hk => h ⟨⟨i, ei⟩, ⟨j, ej⟩, hk⟩
    · exact B.off _ _ hj
  · exact A.off _ _ hi

/-- Extending one coordinate by zero commutes with a linear map on another. -/
private theorem ext_swap {a : ℕ} (L : (Fin n → F) →ₗ[F] (Fin a → F))
    (u : Fin n → Fin A.size → F) (i : Fin m) (j : Fin a) :
    L (fun y => A.ext (u y) i) j = A.ext (fun x => L (fun y => u y x) j) i := by
  by_cases hi : i ∈ Set.range A.keep
  · obtain ⟨x, rfl⟩ := hi
    simp only [A.at_keep]
  · rw [A.off _ _ hi, show (fun y => A.ext (u y) i) = 0 from funext fun y =>
      A.off _ _ hi, map_zero, Pi.zero_apply]

theorem tripleMap_out_ext :
    tripleMap A.out B.out C.out (tripleMap A.ext B.ext C.ext f) = f := by
  funext t
  change A.out (fun i => B.out (fun j => C.out (fun k =>
    A.ext (fun x => B.ext (fun y => C.ext (fun z => f (x,y,z)) k) j) i) t.2.2)
    t.2.1) t.1 = f t
  simp_rw [ext_swap A C.out, ext_swap B C.out, C.right, ext_swap A B.out, B.right, A.right]
end

/-- The three successive fibre errors lie in the singleton spaces of the presentation. -/
theorem Presentation.correction {S U : Submodule F (Grid m n p → F)}
    (H : Presentation S U q) (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z)
    (T : Grid m n p → F) :
    T - tripleMap A.ext B.ext C.ext (tripleMap A.out B.out C.out T) ∈ S := by
  let V : Grid m n p → F := fun t => C.ext (C.out (fun k => T (t.1,t.2.1,k))) t.2.2
  let W : Grid m n p → F := fun t => B.ext (B.out (fun j => V (t.1,j,t.2.2))) t.2.1
  let D : Grid m n p → F := fun t => A.ext (A.out (fun i => W (i,t.2.1,t.2.2))) t.1
  have hz : T - V ∈ S := H.last _ fun i j => C.err (fun k => T (i,j,k))
  have hy : V - W ∈ S := H.middle _ fun i k => B.err (fun j => V (i,j,k))
  have hx : W - D ∈ S := H.left _ fun j k => A.err (fun i => W (i,j,k))
  have hd : D = tripleMap A.ext B.ext C.ext (tripleMap A.out B.out C.out T) := by
    funext t
    apply congrFun (congrArg A.ext _) t.1
    funext x
    dsimp only [W, V]
    simp_rw [ext_swap B A.out, ext_swap C B.out, ext_swap C A.out]
    rfl
  rw [← hd, ← sub_add_sub_cancel T V D, ← sub_add_sub_cancel V W D]
  exact S.add_mem hz (S.add_mem hy hx)

#check tripleMap_ext_keep
#check tripleMap_ext_off
#check tripleMap_out_ext
#print axioms tripleMap_out_ext
#check Presentation.correction
#print axioms tripleMap_ext_keep
#print axioms tripleMap_ext_off
#print axioms Presentation.correction
end SliceCore.Block.TensorBasis
