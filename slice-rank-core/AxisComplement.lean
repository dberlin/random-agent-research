module

public import ProbeQuotient
public import NormalProbe

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical Module
variable {m : ℕ} {F : Type} [Field F]

/-- Before a retained coordinate there are only pivots and earlier retained coordinates. -/
private theorem keep_bound (P : Finset (Fin m)) {s : ℕ} (keep : Fin s ↪o Fin m)
    (outside : ∀ j, j ∉ Set.range keep ↔ j ∈ P) (i : Fin s) :
    (keep i).val ≤ P.card + i.val := by
  have sub : Finset.Iio (keep i) ⊆ P ∪ (Finset.Iio i).map keep.toEmbedding := by
    intro j hj
    apply Finset.mem_union.mpr
    by_cases h : j ∈ Set.range keep
    · obtain ⟨k, rfl⟩ := h
      exact Or.inr (Finset.mem_map.mpr ⟨k, Finset.mem_Iio.mpr
        (keep.lt_iff_lt.mp (Finset.mem_Iio.mp hj)), rfl⟩)
    · exact Or.inl ((outside j).mp h)
  simpa only [Fin.card_Iio, Finset.card_map] using
    (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

/-- Subtract the unique vector in `W` with the prescribed pivot coordinates,
then retain the nonpivots in their original order. -/
theorem axis_cut (W : Submodule F (Fin m → F)) : Nonempty (AxisCut W) := by
  let e : Fin m → Dual F (Fin m → F) := fun j => LinearMap.proj j
  let P := probePivots e W
  let E : W ≃ₗ[F] (↥P → F) := LinearEquiv.ofBijective _
    (pivotRestriction_bijective e (fun _ _ h => h) W)
  have dim : finrank F W = P.card := by
    rw [E.finrank_eq, finrank_pi, Fintype.card_coe]
  let keep := Pᶜ.orderEmbOfFin rfl
  have outside (j : Fin m) : j ∉ Set.range keep ↔ j ∈ P := by
    rw [show Set.range keep = ↑(Pᶜ) from Finset.range_orderEmbOfFin _ rfl,
      Finset.mem_coe, Finset.mem_compl, not_not]
  let r : (Fin m → F) →ₗ[F] (↥P → F) := LinearMap.pi fun j => e j.val
  let lift := E.symm.toLinearMap.comp r
  have agree (u : Fin m → F) (j : Fin m) (hj : j ∈ P) : (lift u).val j = u j :=
    congrFun (E.apply_symm_apply (r u)) ⟨j, hj⟩
  let out : (Fin m → F) →ₗ[F] (Fin Pᶜ.card → F) :=
    LinearMap.pi fun i => e (keep i) - (e (keep i)).comp (W.subtype.comp lift)
  let coords : Fin Pᶜ.card → Dual F (Fin Pᶜ.card → F) := fun i => LinearMap.proj i
  let ext : (Fin Pᶜ.card → F) →ₗ[F] (Fin m → F) :=
    LinearMap.pi (Function.extend keep coords 0)
  have at_keep (u : Fin Pᶜ.card → F) (i) : ext u (keep i) = u i := by
    change (Function.extend keep coords 0 (keep i)) u = _
    rw [keep.injective.extend_apply]
    rfl
  have off (u : Fin Pᶜ.card → F) (j) (hj : j ∉ Set.range keep) : ext u j = 0 := by
    change (Function.extend keep coords 0 j) u = _
    rw [Function.extend_apply' _ _ _ hj]
    rfl
  refine ⟨⟨Pᶜ.card, keep, fun i => dim.symm ▸ keep_bound P keep outside i,
    out, ext, at_keep, off, ?_, ?_, ?_, ?_⟩⟩
  · intro u
    have eq : u - ext (out u) = (lift u).val := by
      funext j
      rw [Pi.sub_apply]
      by_cases h : j ∈ Set.range keep
      · obtain ⟨i, rfl⟩ := h
        rw [at_keep]
        exact sub_sub_cancel _ _
      · rw [off _ _ h, sub_zero, agree u j ((outside j).mp h)]
    rw [eq]
    exact (lift u).property
  · intro u hu
    have eq : lift u = ⟨u, hu⟩ := E.symm_apply_apply ⟨u, hu⟩
    funext i
    change u (keep i) - (lift u).val (keep i) = 0
    rw [eq, sub_self]
  · intro u
    have z : r (ext u) = 0 := funext fun j => off u j.val ((outside j.val).mpr j.property)
    have hz : lift (ext u) = 0 := by rw [LinearMap.comp_apply, z, map_zero]
    funext i
    change ext u (keep i) - (lift (ext u)).val (keep i) = u i
    rw [hz, Submodule.coe_zero, Pi.zero_apply, sub_zero, at_keep]
  · intro u i hu
    change u (keep i) - (lift u).val (keep i) = 0
    rw [hu _ le_rfl, zero_sub, neg_eq_zero]
    by_contra ne
    let s := Finset.univ.filter fun j => (lift u).val j ≠ 0
    have hi : keep i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩
    have hs : s.Nonempty := ⟨_, hi⟩
    let j := s.min' hs
    have hj := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have pivot : j ∈ P := by
      refine mem_probePivots.mpr ⟨lift u, hj, ?_⟩
      intro k hk
      by_contra hn
      exact hk.not_ge (s.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    exact hj ((agree u j pivot).trans (hu j (s.min'_le _ hi)))

#check axis_cut
#print axioms axis_cut
end SliceCore.Block.TensorBasis
