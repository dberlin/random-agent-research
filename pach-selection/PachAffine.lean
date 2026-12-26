module

public import Mathlib

/-! # A common positive ray gives a common point of the original rainbow hulls -/

open Matrix

public section

namespace PachSelection

variable {ι κ η τ : Type*}

/-- The `none` coordinate records homogeneous height. -/
@[expose] noncomputable def affineLift (p : κ → ℝ) : Option κ → ℝ
  | none => 1
  | some j => p j

/-- Divide the spatial coordinates by the homogeneous height. -/
@[expose] noncomputable def dehomogenize (v : Option κ → ℝ) : κ → ℝ :=
  (v none)⁻¹ • fun j => v (some j)

variable [Fintype ι] [Nonempty ι]

/-- The height is the total weight, so dehomogenization is the center of mass. -/
theorem dehomogenize_mem_convexHull (p : ι → κ → ℝ) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {v : Option κ → ℝ} (hv : ∑ i, w i • affineLift (p i) = v) :
    0 < v none ∧ dehomogenize v ∈ convexHull ℝ (Set.range p) := by
  have hsum : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hheight : v none = ∑ i, w i := by
    rw [← hv, Finset.sum_apply]
    simp only [Pi.smul_apply, affineLift, smul_eq_mul, mul_one]
  have hspace : (fun j => v (some j)) = ∑ i, w i • p i := by
    funext j
    rw [← hv, Finset.sum_apply, Finset.sum_apply]
    rfl
  rw [dehomogenize, hheight, hspace]
  exact ⟨hsum, Finset.univ.centerMass_mem_convexHull (fun i _ => (hw i).le) hsum
    (fun i _ => Set.mem_range_self (f := p) i)⟩

/-- Pull the fixed ray back through the common change of coordinates. Each row may
have its own positive normalization. Only the proof of positive height needs an
anchor recombination; the point itself is independent of all choices. -/
theorem dehomogenize_commonPositiveRay [Nonempty τ] (p : τ → ι → κ → ℝ)
    (T : (Option κ → ℝ) ≃ₗ[ℝ] (η → ℝ)) {R : τ → Matrix ι η ℝ}
    (hR : ∀ t i, ∃ s : ℝ, 0 < s ∧ R t i = s • T (affineLift (p t i)))
    {z : η → ℝ} (hRay : ∀ t, ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ x ᵥ* R t = z) :
    0 < T.symm z none ∧ ∀ t, dehomogenize (T.symm z) ∈ convexHull ℝ (Set.range (p t)) := by
  have h (t : τ) : 0 < T.symm z none ∧
      dehomogenize (T.symm z) ∈ convexHull ℝ (Set.range (p t)) := by
    obtain ⟨x, hx, heq⟩ := hRay t
    choose s hs hrow using hR t
    refine dehomogenize_mem_convexHull (p t) (w := fun i => x i * s i)
      (fun i => mul_pos (hx i) (hs i)) ?_
    rw [← heq, Matrix.vecMul_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrow, map_smul, map_smul, T.symm_apply_apply, mul_smul]
  obtain ⟨t₀⟩ := ‹Nonempty τ›
  exact ⟨(h t₀).1, fun t => (h t).2⟩

/-- Apply directly to the second conjunct of `commonPositiveRay`, with `z = 1 ᵥ* D`. -/
theorem commonConvexHull_of_commonPositiveRay [Nonempty τ] (p : τ → ι → κ → ℝ)
    (T : (Option κ → ℝ) ≃ₗ[ℝ] (η → ℝ)) {R : τ → Matrix ι η ℝ}
    (hR : ∀ t i, ∃ s : ℝ, 0 < s ∧ R t i = s • T (affineLift (p t i)))
    {z : η → ℝ} (hRay : ∀ t, ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ x ᵥ* R t = z) :
    ∃ q : κ → ℝ, ∀ t, q ∈ convexHull ℝ (Set.range (p t)) :=
  ⟨dehomogenize (T.symm z), (dehomogenize_commonPositiveRay p T hR hRay).2⟩

end PachSelection
