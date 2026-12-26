module
public import UpperComposition
public import SliceGap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
namespace PartialComposition.FractionalPacking
open Finset Polynomial Real
open scoped Classical
noncomputable section

variable {J : Type} {S : Finset J} {D : ℕ} {x : ℝ}

/-- Copies marked `false` are selected. Only copies touching this coordinate count. -/
def selected (S : Finset J) (z : Cube J) : ℝ := ∑ j ∈ S, (1 - bit j z) / 2

/-- Expected signed bit when the starting value is `x`. -/
def coordinate (S : Finset J) (D : ℕ) (x : ℝ) (z : Cube J) : ℝ :=
  x * (Chebyshev.T ℝ D).eval (1 - selected S z * (1 - cos (π / D)))

theorem coordinate_deg (S : Finset J) (D : ℕ) (x : ℝ) :
    Deg (ordinary J).coord D (coordinate S D x) := by
  have u : Deg (ordinary J).coord 1 (selected S) :=
    Deg.sum S (fun j z => (1 - bit j z) / 2) fun j _ =>
      ((Deg.constant 1).sub (Deg.var j)).div 2
  have h := Deg.eval_poly (Chebyshev.T ℝ D)
    ((Deg.constant 1).sub (u.mul (Deg.const (1 - cos (π / D)))))
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast] at h
  exact h.smul x

private theorem selected_bounds (S : Finset J) (z : Cube J) :
    0 ≤ selected S z ∧ selected S z ≤ S.card := by
  have e (j : J) : 0 ≤ (1 - bit j z) / 2 ∧ (1 - bit j z) / 2 ≤ 1 := by
    unfold bit; cases z j <;> norm_num [sgn]
  refine ⟨sum_nonneg fun j _ => (e j).1, ?_⟩
  calc
    selected S z ≤ ∑ _j ∈ S, (1 : ℝ) := sum_le_sum fun j _ => (e j).2
    _ = S.card := by simp

theorem coordinate_bounded (hD : 0 < D) (hS : (S.card : ℝ) ≤ 4 * (D : ℝ)^2 / π^2)
    (hx : |x| ≤ 1) (z : Cube J) : |coordinate S D x z| ≤ 1 := by
  obtain ⟨hu, hu'⟩ := selected_bounds S z
  have hc := sub_nonneg.mpr (cos_le_one (π / D))
  have h : selected S z * (1 - cos (π / D)) ≤ 2 := by
    calc
      _ ≤ 4 * (D : ℝ)^2 / π^2 * ((π / D)^2 / 2) :=
        mul_le_mul (hu'.trans hS) (by linarith [one_sub_sq_div_two_le_cos (x := π / D)])
          hc (by positivity)
      _ = 2 := by field_simp; ring
  rw [coordinate, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg x) (Chebyshev.abs_eval_T_real_le_one _ ?_)).trans hx
  exact abs_le.mpr ⟨by linarith, sub_le_self _ (mul_nonneg hu hc)⟩

theorem coordinate_none (S : Finset J) (D : ℕ) (x : ℝ) :
    coordinate S D x (fun _ => true) = x := by
  simp [coordinate, selected, bit, sgn, Chebyshev.T_eval_one]

theorem coordinate_singleton (S : Finset J) (hD : 0 < D) (x : ℝ) (i : J) :
    coordinate S D x (fun j => if j = i then false else true) = if i ∈ S then -x else x := by
  have e (j : J) : (1 - bit j (fun k => if k = i then false else true)) / 2 =
      if j = i then (1 : ℝ) else 0 := by
    by_cases h : j = i <;> norm_num [bit, sgn, h]
  have flip : (Chebyshev.T ℝ D).eval (cos (π / D)) = -1 := by
    simpa using Chebyshev.eval_T_real_cos_int_mul_pi_div (k := 1) hD.ne'
  simp only [coordinate, selected, e, sum_ite_eq']
  split <;> simp [flip, Chebyshev.T_eval_one]

/-- The degree, global range and two experiments used in the packing argument. -/
theorem coordinate_spec (hD : 0 < D) (hS : (S.card : ℝ) ≤ 4 * (D : ℝ)^2 / π^2)
    (hx : |x| ≤ 1) :
    Deg (ordinary J).coord D (coordinate S D x) ∧
    (∀ z, |coordinate S D x z| ≤ 1) ∧
    coordinate S D x (fun _ => true) = x ∧
    ∀ i, coordinate S D x (fun j => if j = i then false else true) = if i ∈ S then -x else x :=
  ⟨coordinate_deg S D x, coordinate_bounded hD hS hx, coordinate_none S D x,
    coordinate_singleton S hD x⟩

#check coordinate_spec
#print axioms coordinate_spec
end
end PartialComposition.FractionalPacking
