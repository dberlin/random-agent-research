module

public import Generated
public import Mathlib.Algebra.Field.Subfield.Basic

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical

/-- The output coordinates need not be a product of axis sets. Independence
is required only over the subfield containing the entries. -/
theorem subfield_capacity {D L J Z : Type} [Field L] [Fintype D] [Fintype J] [Fintype Z]
    {b : ℕ} (B : Subfield L) (size : Fintype.card D ≤ b) (R : Z → J → D → L)
    (inside : ∀ z j x, R z j x ∈ B)
    (ind : ∀ a : Z → L, (∀ z, a z ∈ B) → (∀ j, ∑ z, a z • R z j = 0) → ∀ z, a z = 0) :
    Fintype.card Z ≤ Fintype.card J * b := by
  let U (z : Z) (j : J) (x : D) : B := ⟨R z j x, inside z j x⟩
  have independent : LinearIndependent B U := by
    rw [Fintype.linearIndependent_iff]
    intro a ha z
    apply Subtype.ext
    refine ind (fun w => (a w : L)) (fun w => (a w).property) ?_ z
    intro j
    funext x
    have hx := congrArg B.subtype (congrFun (congrFun ha j) x)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, map_sum, map_zero,
      smul_eq_mul, map_mul] at hx ⊢
    exact hx
  refine independent.fintype_card_le_finrank.trans ?_
  rw [Module.finrank_pi_fintype, Module.finrank_pi]
  simpa using Nat.mul_le_mul_left (Fintype.card J) size

#check subfield_capacity
#print axioms subfield_capacity
end SliceCore.Block
