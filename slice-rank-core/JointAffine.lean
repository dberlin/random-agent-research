module

public import JointCube

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F V Z J : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [Fintype J]

/-- With positive slack the half bound can be attained away from any prescribed
nonzero vector's annihilator. -/
theorem affine_half (T : J → V →ₗ[F] Z) (e : ℕ) (price : Price T e)
    (joint : ∀ v, (∀ j, T j v = 0) → v = 0) (dim : e < finrank F V)
    (v : V) (nz : v ≠ 0) (pos : 0 < e) :
    ∃ S ∈ span F (Set.range T), S v ≠ 0 ∧
      2 * finrank F (LinearMap.ker S) < finrank F V + e := by
  obtain ⟨p, hp⟩ : ∃ p, T p v ≠ 0 := not_forall.mp (mt (joint v) nz)
  let b := Module.finBasis F Z
  obtain ⟨i, hi⟩ : ∃ i, b.coord i (T p v) ≠ 0 := by
    by_contra! h
    apply hp
    apply b.repr.injective
    rw [map_zero]
    ext i
    exact h i
  let f := (b.coord i (T p v))⁻¹ • b.coord i
  have hf : f (T p v) = 1 := inv_mul_cancel₀ hi
  let c := fun j => if j = p then (0 : F) else f (T j v)
  let A := fun j => T j - c j • T p
  have pivot : A p = T p := by simp [A, c]
  have recover (j : J) (x : V) : T j x = A j x + c j • A p x := by
    rw [pivot]
    simp [A]
  have cost : Price A e := by
    intro U B h
    apply price U B
    intro j
    rintro _ ⟨x, hx, rfl⟩
    rw [recover j x]
    exact B.add_mem (h j ⟨x, hx, rfl⟩) (B.smul_mem _ (h p ⟨x, hx, rfl⟩))
  have sep (x : V) (h : ∀ j, A j x = 0) : x = 0 := by
    apply joint x
    intro j
    rw [recover j x, h j, h p, smul_zero, add_zero]
  obtain ⟨y, hy⟩ := cube_half A (some p) e cost sep (by omega) dim
  refine ⟨binarySum A (some p) y, ?_, ?_, hy⟩
  · let W := span F (Set.range T)
    have mem (j : J) : T j ∈ W := subset_span (Set.mem_range_self j)
    apply W.sum_mem
    intro j _
    split
    · exact W.sub_mem (mem j) (W.smul_mem _ (mem p))
    · exact W.zero_mem
  · have val : f (binarySum A (some p) y v) = 1 := by
      rw [binarySum, LinearMap.sum_apply, map_sum, Finset.sum_eq_single p]
      · simp [pivot, hf]
      · intro j _ hj
        split <;> simp [A, c, hj, hf]
      · simp
    intro h
    rw [h, map_zero] at val
    exact zero_ne_one val

#check affine_half
#print axioms affine_half
end SliceCore.Block.JointKernel
