module

public import ExteriorConeDivide
import ExteriorC14

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Set Diagonal

variable {n : ℕ} {a x F : ℝ}

/-- The second derivative of the mass is a positive multiple of the `(4,2)` moment. -/
theorem mass_convex (hn : 3 < (n:ℝ)) : ConvexOn ℝ (SignedTangent.band n) (angularM n) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo _ _)
    (f' := fun y => -moment n y 2 1) (f'' := fun y => (1+2/(n:ℝ))*moment n y 4 2)
    (fun _ hy => (M_deriv hn hy).continuousAt.continuousWithinAt)
    (fun _ hy => (M_deriv hn (interior_subset hy)).hasDerivWithinAt) ?_ ?_
  · intro y hy
    refine ((moment_deriv hn (interior_subset hy) (by decide : 1 ≤ 2)).neg.congr_deriv
      ?_).hasDerivWithinAt
    rw [neg_mul,neg_neg,Nat.cast_ofNat]
  · exact fun _ hy => mul_nonneg (by positivity) (C14.moment_nonneg hn (interior_subset hy) 4 2)

/-- On either side of the axis the secant and the derivative are ordered
in the same direction as the displacement. -/
theorem mass_second_nonneg (hn : 3 < (n:ℝ)) (ha : a ∈ SignedTangent.band n)
    (hx : x ∈ SignedTangent.band n) (hne : x ≠ a) :
    0 ≤ diffAt a (diffAt a (angularM n)) x := by
  have hd := (M_deriv hn ha).differentiableAt
  simp only [diffAt,hne,↓reduceIte,← slope_def_field]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [slope_comm]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr ((mass_convex hn).slope_le_deriv hx ha h hd))
      (sub_nonpos.mpr h.le)
  · exact div_nonneg (sub_nonneg.mpr ((mass_convex hn).deriv_le_slope ha hx h hd))
      (sub_nonneg.mpr h.le)

theorem Divide.second_mass_nonneg (hn : 3 < (n:ℝ)) (ha : a ∈ SignedTangent.band n)
    (hx : x ∈ SignedTangent.band n) (hne : x ≠ a) :
    0 ≤ Divide.second n a x 0 0 := by
  simpa only [Divide.second,Diagonal.base] using mass_second_nonneg hn ha hx hne

/-- The upper endpoint for `F` gives a lower bound for its term in `basePrice`. -/
theorem Divide.neg_mul_second_mass_le (hn : 3 < (n:ℝ)) (ha : a ∈ SignedTangent.band n)
    (hx : x ∈ SignedTangent.band n) (hne : x ≠ a) (hF : F ≤ 1.00001) :
    -1.00001 * Divide.second n a x 0 0 ≤ -F * Divide.second n a x 0 0 :=
  mul_le_mul_of_nonneg_right (neg_le_neg hF) (Divide.second_mass_nonneg hn ha hx hne)

end SphericalCovering.AngularLoss.Exterior.C16.Cone
