module

public import JointTail

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m : ℕ} {X : Fin m → Type} [∀ a, Fintype (X a)] {K : Type} [Field K]
  {I : Finset (Fin m)}

/-- Fill unused coordinates from any one entry to realize the joint matrix
as a submatrix of the physical cut. If there is no entry its rank is zero. -/
theorem Physical.joint_le {Y : Type} {C : Crossing K (Low X I) Y} {S : Finset (Fin m)}
    (phys : Physical C S) (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → K) (H : ℕ) :
    (C.joint (upperMatrix idx f I H)).rank ≤ (fullCut (upperPart idx f I H) S).rank := by
  by_cases h : Nonempty (C.S × C.R × High idx I H)
  · obtain ⟨s₀, r₀, z₀⟩ := h
    let u := fun s => stitch I (C.join (r₀, s)) z₀.val
    let v := fun p : C.R × High idx I H => stitch I (C.join (p.1, s₀)) p.2.val
    have eq : C.joint (upperMatrix idx f I H) =
        (fullCut (upperPart idx f I H) S).submatrix u v := by
      ext s ⟨r, z⟩
      have mix : (fun a => if a ∈ S then u s a else v (r, z) a) =
          stitch I (C.join (r, s)) z.val := by
        funext a
        by_cases ha : a ∈ I
        · simpa [u, v, stitch, ha] using (phys.2 r s r₀ s₀ ⟨a, ha⟩).symm
        · have hs : a ∉ S := fun hs => ha (phys.1 hs)
          simp [hs, u, v, stitch, ha]
      change f (stitch I (C.join (r, s)) z.val) = upperPart idx f I H _
      rw [mix, upperPart, ite_eq_left]
      intro a ha
      simpa [stitch, ha] using z.property ⟨a, ha⟩
    rw [eq]
    exact Matrix.rank_submatrix_le _ _ _
  · have empty : C.joint (upperMatrix idx f I H) = 0 := by
      ext s p
      exact (h ⟨s, p⟩).elim
    rw [empty, Matrix.rank_zero]
    exact Nat.zero_le _

#check Physical.joint_le
#print axioms Physical.joint_le

end SliceCore.Block.Joint
