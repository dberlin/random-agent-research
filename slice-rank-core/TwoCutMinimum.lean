module

public import JointTwoCuts

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.TwoCuts
open Classical Module Submodule JointKernel
variable {F : Type} [Field F] {X : Fin 3 → Type} [∀ i, Fintype (X i)]

/-- The two-cut optimum is attained, including for dependent or all-zero rows.
The optimizing singleton space can be extracted from an optimal list. -/
theorem rank_minimum (base : ∀ i, X i) (g : X 2 → X 0 → X 1 → F) :
    let W := span F (Set.range g)
    IsLeast (Set.range (fun U : Submodule F (X 0 → F) =>
      finrank F U + finrank F W -
        finrank F (W ⊓ cylinders U ⊥ : Submodule F (X 0 → X 1 → F))))
      (rank available (table (X := X) g)) := by
  intro W
  let m := finrank F W
  let r := rank available (table (X := X) g)
  have cap : r ≤ m := by
    let v (i : Fin m) := (finBasis F W i).val
    have same : span F (Set.range v) = W := by
      change span F (Set.range (W.subtype ∘ finBasis F W)) = W
      rw [Set.range_comp, ← map_span, Basis.span_eq, Submodule.map_top, range_subtype]
    have form (i) : PairForm (X := X) family 0 1 (v i) :=
      .inl ⟨isolate 2, Or.inr rfl, by
        rw [show (fun a b : Fin 3 => propDecidable (a = b)) = instDecidableEqFin 3 from
          Subsingleton.elim _ _, pair_parts]⟩
    have a := admits_fibres (X := X) (by decide : (0 : Fin 3) ≠ 1) v form ⊥ ⊥
      (.inl rfl) (.inl rfl) (fun x => x 2) (fun x y h => h 2 (by decide) (by decide)) g
      (fun z => mem_sup_left (same.symm ▸ (show g z ∈ W from subset_span (Set.mem_range_self z))))
    have h := rank_le available a
    simp only [Fintype.card_fin,finrank_bot,Nat.add_zero] at h
    exact h
  have lower (U : Submodule F (X 0 → F)) : r ≤ finrank F U + m -
      finrank F (W ⊓ cylinders U ⊥ : Submodule F (X 0 → X 1 → F)) := by
    have h := (price_iff base g (m-r)).mp (show m ≤ r + (m-r) by omega) U
    change finrank F (W ⊓ cylinders U ⊥ : Submodule F (X 0 → X 1 → F)) ≤ finrank F U + (m-r) at h
    omega
  refine ⟨?_,?_⟩
  · obtain ⟨d⟩ := admits_iff_supplied.mp (ranked available (table (X := X) g))
    obtain ⟨U,G,cost,cover⟩ := competitor base g d
    let C : Submodule F (X 0 → X 1 → F) := cylinders U ⊥
    have dim := Submodule.finrank_mono (show W ⊔ C ≤ G ⊔ C from sup_le cover le_sup_right)
    have hw := W.finrank_sup_add_finrank_inf_eq C
    have hg := G.finrank_sup_add_finrank_inf_eq C
    refine ⟨U, le_antisymm ?_ (lower U)⟩
    change finrank F U + finrank F W - finrank F (W ⊓ C : Submodule F (X 0 → X 1 → F)) ≤ r
    change finrank F U + finrank F G ≤ r at cost
    omega
  · rintro _ ⟨U,rfl⟩
    exact lower U

#check rank_minimum
#print axioms rank_minimum
end SliceCore.Block.Rectangular.TwoCuts
