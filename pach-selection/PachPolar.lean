module

public import Mathlib

/-! Height-one sections of generated cones and their positive duals. -/

open scoped RealInnerProductSpace Pointwise
open Set

namespace PachSelection

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine section normal to `z` at height one. -/
def unitSection (z : E) (C : Set E) : Set E := {x ∈ C | ⟪z, x⟫ = 1}

/-- Polarity in the transverse space, not in the ambient space. -/
def transversePolar (z : E) (K : Set E) : Set E :=
  {y | ⟪z, y⟫ = 0 ∧ ∀ x ∈ K, ⟪y, x⟫ ≤ 1}

/-- For generators at height one the height constraint normalizes conic
coefficients to barycentric coordinates. -/
theorem unitSection_hull {z : E} {S : Set E} (hS : ∀ x ∈ S, ⟪z, x⟫ = 1) :
    unitSection z (PointedCone.hull ℝ S) = convexHull ℝ S := by
  refine Subset.antisymm ?_ (convexHull_min (fun x hx => ⟨PointedCone.subset_hull hx, hS x hx⟩)
    ((PointedCone.hull ℝ S).convex.inter (convex_hyperplane (innerₗ E z).isLinear 1)))
  rintro x ⟨hx, hzx⟩
  obtain ⟨c, hc, hc₀, rfl⟩ := PointedCone.mem_hull_set.mp hx
  change ⟪z, ∑ y ∈ c.support, c y • y⟫ = 1 at hzx
  rw [inner_sum] at hzx
  have hsum : ∑ y ∈ c.support, c y = 1 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hzx
    intro y hy
    rw [real_inner_smul_right, hS y (hc hy), mul_one]
  have hm := c.support.centerMass_mem_convexHull (w := c) (z := id)
    (fun y _ => hc₀ y) (hsum.symm ▸ zero_lt_one) (fun _ hy => hc hy)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum] at hm
  exact hm

/-- The positive dual is tested on the entire conic hull. Its height-one
section is `z - K°`, with the minus sign from the positive-dual convention.
No convexity or boundedness hypothesis on the generating set is needed. -/
theorem unitSection_dual_hull {z : E} {K : Set E} (hz : ‖z‖ = 1)
    (hK : ∀ x ∈ K, ⟪z, x⟫ = 0) :
    unitSection z (PointedCone.dual (innerₗ E)
      (PointedCone.hull ℝ ((fun x => z + x) '' K))) =
      (fun y => z - y) '' transversePolar z K := by
  rw [PointedCone.dual_hull]
  have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
  ext u
  constructor
  · rintro ⟨hu, hzu⟩
    refine ⟨z - u, ⟨by rw [inner_sub_right, hzz, hzu, sub_self], ?_⟩, sub_sub_cancel z u⟩
    intro x hx
    have h : 0 ≤ ⟪z + x, u⟫ := hu (mem_image_of_mem _ hx)
    rw [inner_add_left, hzu, real_inner_comm u x] at h
    rw [inner_sub_left, hK x hx]
    linarith
  · rintro ⟨y, ⟨hzy, hy⟩, rfl⟩
    refine ⟨?_, by rw [inner_sub_right, hzz, hzy, sub_zero]⟩
    apply PointedCone.mem_dual.mpr
    rintro _ ⟨x, hx, rfl⟩
    change 0 ≤ ⟪z + x, z - y⟫
    rw [real_inner_comm, inner_add_right, inner_sub_left, inner_sub_left, hzz,
      real_inner_comm z y, hzy, hK x hx]
    linarith [hy x hx]

private theorem hull_rescale {ι : Type*} (v : ι → E) (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    PointedCone.hull ℝ (range (fun i => a i • v i)) = PointedCone.hull ℝ (range v) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i, rfl⟩
    exact PointedCone.smul_mem _ (ha i).le (PointedCone.subset_hull (mem_range_self i))
  · rintro _ ⟨i, rfl⟩
    have h := (PointedCone.hull ℝ (range (fun j => a j • v j))).smul_mem
      (inv_nonneg.mpr (ha i).le) (PointedCone.subset_hull (mem_range_self i))
    rwa [inv_smul_smul₀ (ha i).ne'] at h

/-- The first-order conditions force unit height and give the centered
primal and dual sections of the original cone. Linear independence is only
needed to identify the displayed list of points as simplex vertices. -/
theorem centeredConeSections {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → E) (t : ι → ℝ) (z : E) (ht : ∀ j, 0 < t j)
    (hz : z = ∑ j, t j • v j)
    (hbal : ∀ j, (Fintype.card ι : ℝ) * t j * ⟪z, v j⟫ = 1) :
    let w := fun j => ((Fintype.card ι : ℝ) * t j) • v j - z
    let K := convexHull ℝ (range w)
    let C := PointedCone.hull ℝ (range v)
    ‖z‖ = 1 ∧ Finset.univ.centroid ℝ w = 0 ∧ (∀ x ∈ K, ⟪z, x⟫ = 0) ∧
      unitSection z C = (fun x => z + x) '' K ∧
      unitSection z (PointedCone.dual (innerₗ E) C) = (fun y => z - y) '' transversePolar z K ∧
      (LinearIndependent ℝ v → AffineIndependent ℝ w) := by
  intro w K C
  let k : ℝ := Fintype.card ι
  have hk : 0 < k := by unfold k; positivity
  have hzz : ⟪z, z⟫ = 1 := by
    apply mul_left_cancel₀ hk.ne'
    calc
      k * ⟪z, z⟫ = k * ⟪z, ∑ j, t j • v j⟫ := congrArg (fun x => k * ⟪z, x⟫) hz
      _ = k * 1 := by
        rw [inner_sum, Finset.mul_sum]
        simp only [k, real_inner_smul_right, ← mul_assoc, hbal, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
  have hunit : ‖z‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hzz
    nlinarith [norm_nonneg z]
  have hK : K ⊆ {x | ⟪z, x⟫ = 0} := by
    refine convexHull_min ?_ (convex_hyperplane (innerₗ E z).isLinear 0)
    rintro _ ⟨j, rfl⟩
    change ⟪z, ((Fintype.card ι : ℝ) * t j) • v j - z⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, hbal, hzz, sub_self]
  have hbase : (fun x => z + x) '' K = convexHull ℝ (range fun j => (k * t j) • v j) := by
    change z +ᵥ convexHull ℝ (range w) = _
    rw [← convexHull_vadd]
    congr 1
    change (fun x => z + x) '' range w = _
    rw [← range_comp]
    congr 1
    funext j
    simp [Function.comp, w, k]
  have hC : PointedCone.hull ℝ ((fun x => z + x) '' K) = C := by
    unfold C
    rw [hbase, ← hull_rescale v (fun j => k * t j) (fun j => mul_pos hk (ht j))]
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · exact convexHull_min PointedCone.subset_hull (PointedCone.convex _)
    · exact (subset_convexHull ℝ _).trans PointedCone.subset_hull
  refine ⟨hunit, ?_, fun _ hx => hK hx, ?_, ?_, ?_⟩
  · have hsum : ∑ j, w j = 0 := by
      simp only [w, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ← hz,
        Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul, sub_self]
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty)]
    simp only [Finset.centroidWeights_apply, ← Finset.smul_sum, hsum, smul_zero]
  · rw [← hC, unitSection_hull, hbase, convexHull_eq_self.mpr (convex_convexHull ℝ _)]
    rintro _ ⟨x, hx, rfl⟩
    rw [inner_add_right, hzz, show ⟪z, x⟫ = 0 from hK hx, add_zero]
  · rw [← hC]
    exact unitSection_dual_hull hunit (fun _ hx => hK hx)
  · intro hv
    have hlin : LinearIndependent ℝ (fun j => (k * t j) • v j) :=
      hv.units_smul (fun j => Units.mk0 (k * t j) (mul_pos hk (ht j)).ne')
    have ha := hlin.affineIndependent.vadd (v := -z)
    simpa only [w, k, Pi.vadd_def, vadd_eq_add, sub_eq_add_neg, add_comm] using ha

end

end PachSelection
