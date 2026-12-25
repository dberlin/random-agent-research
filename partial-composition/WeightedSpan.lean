module
public import WeightedRadical

@[expose] public section
namespace PartialComposition.Weighted
noncomputable section

variable {I : Type}

def budgetSpace (w : I → ℕ) (D : ℕ) : Submodule ℝ ((I → ℝ) → ℝ) where
  carrier := {p | Budget w (fun i (z : I → ℝ) => z i) D p}
  zero_mem' := Budget.constant 0
  add_mem' := fun hp hq => Budget.add hp hq
  smul_mem' := fun c _ hp => Budget.smul c hp

/-- With positive costs, the ordinary degree is bounded by the budget. The constant
one lets us pad shorter products to the same power of the affine span. -/
theorem budget_finite [Fintype I] (w : I → ℕ) (pos : ∀ i, 0 < w i) (D : ℕ) :
    Module.Finite ℝ (budgetSpace w D) := by
  let x : I → (I → ℝ) → ℝ := fun i z => z i
  let V := Submodule.span ℝ (insert 1 (Set.range x))
  have hV : 1 ≤ V := Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))
  have bound : budgetSpace w D ≤ V ^ D := by
    intro p hp
    change Budget w x D p at hp
    induction hp with
    | const c => rw [pow_zero]; exact Submodule.mem_one.mpr ⟨c, rfl⟩
    | var i =>
      have hi : x i ∈ V := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))
      exact (le_self_pow₀ hV (pos i).ne') hi
    | add _ _ ih jh => exact Submodule.add_mem _ ih jh
    | mul _ _ ih jh => rw [pow_add]; exact Submodule.mul_mem_mul ih jh
    | mono _ h ih => exact (pow_le_pow_right' hV h) ih
  have fg : V.FG := Submodule.fg_span ((Set.finite_range x).insert 1)
  let := Module.Finite.of_fg (fg.pow D)
  exact Module.Finite.of_injective (Submodule.inclusion bound) (Submodule.inclusion_injective bound)

#check budgetSpace
#print axioms budgetSpace
#check budget_finite
#print axioms budget_finite
end
end PartialComposition.Weighted
