module
public import WeightedHarmonic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open scoped InnerProductSpace

/-- Squaring the positive part makes the divided difference uniformly factorizable. -/
def hinge (x : ℝ) := (max x 0)^2

private theorem cross_harmonic (x y : ℝ) :
    (x-y) * harmonic (max x 0) (max (-y) 0) = max x 0 * max (-y) 0 := by
  by_cases hx : 0 < x
  · by_cases hy : y < 0
    · rw [max_eq_left hx.le, max_eq_left (neg_nonneg.mpr hy.le), harmonic, ← sub_eq_add_neg]
      exact mul_div_cancel₀ _ (by linarith : x-y ≠ 0)
    · simp [max_eq_right (neg_nonpos.mpr (le_of_not_gt hy)), harmonic]
  · simp [max_eq_right (le_of_not_gt hx), harmonic]

theorem hinge_diff (x y : ℝ) :
    hinge x - hinge y = (x-y)*(max x 0 + max y 0 - harmonic (max x 0) (max (-y) 0)
      - harmonic (max (-x) 0) (max y 0)) := by
  have rev : harmonic (max (-x) 0) (max y 0) = harmonic (max y 0) (max (-x) 0) := by
    unfold harmonic; rw [add_comm, mul_comm]
  have same (t : ℝ) : t * max t 0 = (max t 0)^2 := by
    rcases le_total t 0 with h|h
    · rw [max_eq_right h, mul_zero, sq, mul_zero]
    · rw [max_eq_left h, sq]
  have split (t : ℝ) : max (-t) 0 = max t 0 - t := by
    rcases le_total t 0 with h|h
    · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, zero_sub]
    · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h, sub_self]
  rw [rev, mul_sub, mul_sub, cross_harmonic,
    show (x-y) * harmonic (max y 0) (max (-x) 0) = -(max y 0 * max (-x) 0) by
      rw [← cross_harmonic y x, ← neg_mul, neg_sub], split x, split y]
  unfold hinge
  linarith [same x, same y]

variable {I : Type} [Fintype I]

theorem hinge_factors (a : I → ℝ) (ha : ∀ i, |a i| ≤ 2) :
    ∃ H : Room, ∃ P Q : I → H.E,
      (∀ i, ‖P i‖^2 ≤ 7) ∧ (∀ i, ‖Q i‖^2 ≤ 7) ∧
      ∀ i j, hinge (a i) - hinge (a j) = (a i-a j) * ⟪P i, Q j⟫_ℝ := by
  let u (p : I × Bool) := max (if p.2 then -a p.1 else a p.1) 0
  obtain ⟨H,F,hF⟩ := harmonic_gram u (fun _ => le_max_right _ _)
  let P (i : I) := WithLp.toLp 2 (WithLp.toLp 2 (max (a i) 0, (1:ℝ)),
    WithLp.toLp 2 (F (i,false), F (i,true)))
  let Q (i : I) := WithLp.toLp 2 (WithLp.toLp 2 ((1:ℝ), max (a i) 0),
    WithLp.toLp 2 (-F (i,true), -F (i,false)))
  have bound (i : I) : (max (a i) 0)^2 + 1 + (max (a i) 0/2 + max (-a i) 0/2) ≤ 7 := by
    obtain ⟨l,r⟩ := abs_le.mp (ha i)
    have p := max_le r (by norm_num : (0:ℝ) ≤ 2)
    have q := max_le (show -a i ≤ 2 by linarith) (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [le_max_right (a i) 0]
  refine ⟨{ E := WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (H.E × H.E)) }, P, Q, ?_, ?_, ?_⟩
  · intro i
    rw [← real_inner_self_eq_norm_sq]
    simp only [P, WithLp.prod_inner_apply, hF, harmonic_self]
    simp [u]
    linarith [bound i]
  · intro i
    rw [← real_inner_self_eq_norm_sq]
    simp only [Q, WithLp.prod_inner_apply, inner_neg_left, inner_neg_right,
      hF, harmonic_self]
    simp [u]
    linarith [bound i]
  · intro i j
    rw [hinge_diff]
    apply congrArg ((a i-a j) * ·)
    simp [P, Q, hF, u, inner_neg_right]
    ring

#check hinge_factors
#print axioms hinge_factors
end PartialComposition.Weighted
