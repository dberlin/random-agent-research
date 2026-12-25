module
public import WeightedSpan
public import WeightedInterior
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section
namespace PartialComposition.Weighted
noncomputable section

/-- Pointwise bounds on the open cube give compactness even for evaluations outside it. -/
theorem root_compact {I : Type} [Fintype I] (w : I → ℕ) (pos : ∀ i, 0 < w i) (D : ℕ)
    (C : (I → ℝ) → ℝ) :
    IsCompact {p : (I → ℝ) → ℝ | p ∈ budgetSpace w D ∧ ∀ z, (∀ i, |z i| < 1) → |p z| ≤ C z} := by
  let U := {z : I → ℝ // ∀ i, |z i| < 1}
  let ev : budgetSpace w D →ₗ[ℝ] (U → ℝ) :=
    { toFun := fun p z => p.val z.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : ev.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun p hp => Subtype.ext ?_
    exact interior_zero (w := w) (D := D) p.property fun z hz => congrFun hp ⟨z, hz⟩
  let := budget_finite w pos D
  have emb := LinearMap.isClosedEmbedding_of_injective inj
  let box : U → Set ℝ := fun z => Set.Icc (-C z.val) (C z.val)
  have compact : IsCompact (Set.univ.pi box) := isCompact_univ_pi fun _ => isCompact_Icc
  have image := (emb.isCompact_preimage compact).image continuous_subtype_val
  refine Eq.mpr (congrArg IsCompact ?_) image
  apply Set.ext
  intro p
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨⟨p, hp⟩, fun z _ => abs_le.mp (h z.val z.property), rfl⟩
  · rintro ⟨p, h, rfl⟩
    exact ⟨p.property, fun z hz => abs_le.mpr (h ⟨z, hz⟩ (Set.mem_univ _))⟩

#check root_compact
#print axioms root_compact
end
end PartialComposition.Weighted
