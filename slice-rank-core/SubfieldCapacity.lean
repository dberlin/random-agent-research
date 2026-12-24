module

public import AllPatterns

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical

/-- Independence over the subfield of entries suffices to bound the number of tuples
by the dimension of the supported tables over that same subfield. -/
theorem subfield_capacity {I V L J Z : Type} [Field L] [Fintype I] [Fintype V] [Nonempty V]
    [Fintype J] [Fintype Z] {A : Finset I} {b : ℕ} (B : Subfield L) (S : I → Finset V)
    (size : ∀ i ∈ A, (S i).card ≤ b) (R : Z → J → Table I V L)
    (dep : ∀ z j, On A (R z j)) (fit : ∀ z j, Fits S A (R z j))
    (inside : ∀ z j x, R z j x ∈ B)
    (ind : ∀ a : Z → L, (∀ z, a z ∈ B) → (∀ j, ∑ z, a z • R z j = 0) → ∀ z, a z = 0) :
    Fintype.card Z ≤ Fintype.card J * b ^ A.card := by
  let W : Submodule B (Table I V B) :=
    { carrier := {u | On A u ∧ ∀ x, ∀ i ∈ A, x i ∉ S i → u x = 0}
      zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      add_mem' := by
        rintro u v ⟨hu, fu⟩ ⟨hv, fv⟩
        exact ⟨fun x y h => congrArg₂ (· + ·) (hu x y h) (hv x y h),
          fun x i hi h => by simp [fu x i hi h, fv x i hi h]⟩
      smul_mem' := by
        rintro c u ⟨hu, fu⟩
        exact ⟨fun x y h => congrArg (c • ·) (hu x y h),
          fun x i hi h => by simp [fu x i hi h]⟩ }
  have bound : Module.finrank B W ≤ b ^ A.card :=
    small_finrank W (fun _ h => h.1)
      (fun _ h x hx i hi => by_contra fun m => hx (h.2 x i hi m)) size
  let U (z : Z) (j : J) : W :=
    ⟨fun x => ⟨R z j x, inside z j x⟩,
      fun x y h => Subtype.ext (dep z j x y h),
      fun x i hi h => Subtype.ext (by_contra fun hx => h (fit z j x hx i hi))⟩
  have independent : LinearIndependent B U := by
    rw [Fintype.linearIndependent_iff]
    intro a ha z
    apply Subtype.ext
    refine ind (fun w => (a w : L)) (fun w => (a w).property) ?_ z
    intro j
    funext x
    have hx := congrArg B.subtype (congrFun (congrArg W.subtype (congrFun ha j)) x)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, map_sum, map_zero, map_smul,
      smul_eq_mul, map_mul] at hx ⊢
    exact hx
  refine independent.fintype_card_le_finrank.trans ?_
  rw [Module.finrank_pi_fintype]
  simpa using Nat.mul_le_mul_left (Fintype.card J) bound

#check subfield_capacity
#print axioms subfield_capacity
end SliceCore.Block
