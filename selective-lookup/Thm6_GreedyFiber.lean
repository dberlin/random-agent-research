module

public import Thm6_Dimension

/-!
# Full-rank affine tests cut out exact fibers

The same chart construction handles a bundle of address equations and a
single table equation. Both charts describe the entire fiber, not a subset.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm6.AffineXor.AndLayer

open Module Thm6S
open scoped Classical

noncomputable section

variable {a z n : ℕ} {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- Independent new tests have every answer and remove their full rank. -/
theorem restrict_chart (D : Vec z →ᵃ[ZMod 2] Vec a) (hi : Function.Injective D)
    (A : Vec a →ᵃ[ZMod 2] W) (hs : Function.Surjective (A.comp D).linear) (b : W)
    (hn : n = z - finrank (ZMod 2) W) :
    finrank (ZMod 2) W ≤ z ∧ ∃ E : Vec n →ᵃ[ZMod 2] Vec a, Function.Injective E ∧
      ∀ x, x ∈ Set.range E ↔ x ∈ Set.range D ∧ A x = b := by
  let F := A.comp D
  have hd := F.linear.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_fin_fun] at hd
  refine ⟨by omega, ?_⟩
  let U := LinearMap.ker F.linear
  let e : Vec n ≃ₗ[ZMod 2] U := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun]
    change n = finrank (ZMod 2) (LinearMap.ker F.linear)
    omega)
  have hF (x v : Vec z) : F (v + x) = F.linear v + F x := F.map_vadd x v
  obtain ⟨p, hp⟩ := hs (b - F 0)
  have hbase : F p = b := by
    have h := hF 0 p
    rw [add_zero, show F.linear p = b - F 0 from hp, sub_add_cancel] at h
    exact h
  let L := U.subtype.comp e.toLinearMap
  let H : Vec n →ᵃ[ZMod 2] Vec z := {
    toFun v := L v + p
    linear := L
    map_vadd' x v := by simp only [vadd_eq_add, map_add, add_assoc]
  }
  refine ⟨D.comp H, hi.comp ?_, fun x => ?_⟩
  · intro u v huv
    exact e.injective (Subtype.ext (add_right_cancel (show L u + p = L v + p from huv)))
  · constructor
    · rintro ⟨v, rfl⟩
      refine ⟨⟨H v, rfl⟩, ?_⟩
      change F (L v + p) = b
      rw [hF, show F.linear (L v) = 0 from (e v).property, zero_add, hbase]
    · rintro ⟨⟨u, rfl⟩, hu⟩
      have hker : u - p ∈ U := by
        have h := hF p (u - p)
        rw [sub_add_cancel, hbase, show F u = b from hu] at h
        exact add_right_cancel (h.symm.trans (zero_add b).symm)
      obtain ⟨v, hv⟩ := e.surjective ⟨u - p, hker⟩
      refine ⟨v, congrArg D ?_⟩
      change L v + p = u
      rw [show L v = u - p from congrArg Subtype.val hv, sub_add_cancel]

/-- The linear part of the table chart parameterizes differences. -/
theorem linear_injective (D : Vec z →ᵃ[ZMod 2] Vec a) (hi : Function.Injective D) :
    Function.Injective D.linear := by
  have h (u : Vec z) : D u = D.linear u + D 0 := by
    simpa only [vadd_eq_add, add_zero] using D.map_vadd 0 u
  intro u v huv
  apply hi
  rw [h u, h v, huv]

#print axioms restrict_chart

end

end SelectiveLookup.Thm6.AffineXor.AndLayer
