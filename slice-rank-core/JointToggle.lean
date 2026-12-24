module

public import JointHalf

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F V Z J : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup Z] [Module F Z] [Fintype J]
    (T : J → V →ₗ[F] Z) (p : Option J)

/-- Sum the selected maps, always including the optional pivot exactly once. -/
def binarySum (y : J → Bool) : V →ₗ[F] Z :=
  ∑ j, if p = some j ∨ y j = true then T j else 0

private def flipBit (j : J) (y : J → Bool) : J → Bool :=
  fun i => if i = j then !(y i) else y i

private theorem flipBit_sub (j : J) (hj : p ≠ some j) (y : J → Bool) :
    binarySum T p (flipBit j y) - binarySum T p y = if y j then -T j else T j := by
  unfold binarySum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · cases h : y j <;> simp [flipBit, hj, h]
  · intro i _ hi
    simp [flipBit, hi]
  · simp

/-- Toggling a free bit sends its contribution on the kernel into the new range. -/
theorem toggle_perm (j : J) (hj : p ≠ some j) :
    ∃ σ : Equiv.Perm (J → Bool), ∀ y,
      (LinearMap.ker (binarySum T p y)).map (T j) ≤ LinearMap.range (binarySum T p (σ y)) := by
  have inv : Function.Involutive (flipBit j) := by
    intro y
    funext i
    by_cases hi : i = j <;> simp [flipBit, hi]
  refine ⟨inv.toPerm _, ?_⟩
  rintro y _ ⟨v, hv, rfl⟩
  have e := DFunLike.congr_fun (flipBit_sub T p j hj y) v
  rw [LinearMap.sub_apply, LinearMap.mem_ker.mp hv, sub_zero] at e
  cases h : y j with
  | false => exact ⟨v, by simpa [h] using e⟩
  | true =>
    refine ⟨-v, ?_⟩
    rw [map_neg]
    exact neg_eq_iff_eq_neg.mpr (by simpa [h] using e)

/-- On the kernel the pivot is the negative sum of selected free contributions. -/
theorem binary_pivot (U : Submodule F V) (B : Submodule F Z)
    (free : ∀ j, p ≠ some j → U.map (T j) ≤ B) (j : J) (y : J → Bool) :
    (LinearMap.ker (binarySum T p y) ⊓ U : Submodule F V).map (T j) ≤ B := by
  rintro _ ⟨v, ⟨hv, hu⟩, rfl⟩
  by_cases hj : p = some j
  · change binarySum T p y v = 0 at hv
    rw [binarySum, LinearMap.sum_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_eq_left (Or.inl hj)] at hv
    rw [eq_neg_of_add_eq_zero_left hv]
    apply B.neg_mem
    refine B.sum_mem fun i hi => ?_
    split
    · exact free i (by rw [hj]; exact fun h => (Finset.mem_erase.mp hi).1 (Option.some.inj h).symm)
        ⟨v, hu, rfl⟩
    · exact B.zero_mem
  · exact free j hj ⟨v, hu, rfl⟩

/-- The binary sums have exactly the original family’s joint kernel. -/
theorem binary_joint (v : V) (h : ∀ y, binarySum T p y v = 0) : ∀ j, T j v = 0 := by
  intro j
  by_cases hj : p = some j
  · subst p
    simpa [binarySum] using h (fun _ => false)
  · have e := DFunLike.congr_fun (flipBit_sub T p j hj (fun _ => false)) v
    simpa [LinearMap.sub_apply, h] using e.symm

#check binarySum
#print axioms binarySum
#check toggle_perm
#print axioms toggle_perm
#check binary_pivot
#print axioms binary_pivot
#check binary_joint
#print axioms binary_joint

end SliceCore.Block.JointKernel
end
