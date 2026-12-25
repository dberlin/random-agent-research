module
public import WeightedRotation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Rotation
open scoped InnerProductSpace

private def outerGap (x : ℝ) := if 1 < x then (x - 2/3)⁻¹ else 0
private def innerGap (y : ℝ) := if y < 1/3 then (2/3 - y)⁻¹ else 0

private theorem gap_bound {x : ℝ} (h : 1/3 ≤ x) : x⁻¹ ∈ Set.Icc (0:ℝ) 3 := by
  have hx : 0 < x := by linarith
  exact ⟨by positivity, (inv_le_iff_one_le_mul₀ hx).mpr (by linarith)⟩

/-- Only separated pairs require cancellation. -/
private theorem gap_mul (x y : ℝ) :
    (x-y) * harmonic (outerGap x) (innerGap y) =
      if 1 < x ∧ y < 1/3 then 1 else 0 := by
  by_cases hx : 1 < x
  · by_cases hy : y < 1/3
    · simp only [outerGap, innerGap, hx, hy, and_self, ite_true, harmonic]
      have hp : 0 < x - 2/3 := by linarith
      have hq : 0 < 2/3 - y := by linarith
      rw [← mul_div_assoc, div_eq_iff (by positivity), one_mul]
      rw [show x-y = (x-2/3) + (2/3-y) by ring]
      generalize x-2/3 = p at hp ⊢
      generalize 2/3-y = q at hq ⊢
      field_simp
      ring
    · simp [innerGap, hy, harmonic, -one_div]
  · simp [outerGap, hx, harmonic]

variable {I : Type} [Fintype I]

private theorem side (a : I → ℝ) :
    ∃ H : Room, ∃ P Q : I → H.E,
      (∀ i, ‖P i‖^2 ≤ 3/2) ∧ (∀ i, ‖Q i‖^2 ≤ 3/2) ∧
      ∀ i j, (a i-a j) * ⟪P i, Q j⟫_ℝ = if 1 < a i ∧ a j < 1/3 then 1 else 0 := by
  let u : I ⊕ I → ℝ := Sum.elim (fun i => outerGap (a i)) (fun i => innerGap (a i))
  have hu (k) : u k ∈ Set.Icc (0:ℝ) 3 := by
    cases k with
    | inl i =>
      change outerGap (a i) ∈ _
      unfold outerGap
      split
      · exact gap_bound (by linarith)
      · norm_num
    | inr i =>
      change innerGap (a i) ∈ _
      unfold innerGap
      split
      · exact gap_bound (by linarith)
      · norm_num
  obtain ⟨H,F,hF⟩ := harmonic_gram u (fun k => (hu k).1)
  have bound (k) : ‖F k‖^2 ≤ 3/2 := by
    rw [← real_inner_self_eq_norm_sq, hF, harmonic_self]
    linarith [(hu k).2]
  refine ⟨H,fun i => F (.inl i),fun i => F (.inr i),fun i => bound _,fun i => bound _,?_⟩
  intro i j
  rw [hF]
  exact gap_mul (a i) (a j)

private theorem masked_det (x y : ℝ) :
    (if 1 < |x| then entry x false * entry y true - entry x true * entry y false else 0) =
      -(entry x true * entry y false) * (if 1 < x ∧ y < 1/3 then 1 else 0) +
      entry x false * entry y true * (if 1 < -x ∧ -y < 1/3 then 1 else 0) := by
  have pos (t : ℝ) (h : 1/3 ≤ t) : entry t false = 0 :=
    forced (b := true) (by simpa [sgn] using h) (by decide)
  have neg (t : ℝ) (h : 1/3 ≤ -t) : entry t true = 0 :=
    forced (b := false) (by simpa [sgn] using h) (by decide)
  by_cases hx : 1 < x
  · have h : 1 < |x| := hx.trans_le (le_abs_self x)
    have hn : ¬1 < -x := by linarith
    by_cases hy : y < 1/3
    · simp [h,hx,hn,hy,pos x (by linarith), -one_div]
    · simp [h,hx,hn,pos x (by linarith),pos y (le_of_not_gt hy)]
  by_cases hn : 1 < -x
  · have h : 1 < |x| := hn.trans_le (neg_le_abs x)
    by_cases hy : -y < 1/3
    · simp [h,hx,hn,hy,neg x (by linarith), -one_div]
    · simp [h,hx,hn,neg x (by linarith),neg y (le_of_not_gt hy)]
  have h : |x| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  simp [not_lt.mpr h,hx,hn]

/-- Factor the exterior rows using the two reflected reciprocal-gap kernels. -/
theorem exterior (a : I → ℝ) :
    ∃ H : Room, ∃ P Q : I → H.E,
      (∀ i, ‖P i‖^2 ≤ 12) ∧ (∀ i, ‖Q i‖^2 ≤ 12) ∧
      ∀ i j b, (if 1 < |a i| then overlap (a i) (a j) b (!b) else 0) =
        (a i-a j) * (-sgn b) * ⟪P i, Q j⟫_ℝ := by
  obtain ⟨H,P,Q,hP,hQ,h⟩ := side a
  obtain ⟨G,U,V,hU,hV,g⟩ := side (fun i => -a i)
  let L (i : I) := WithLp.toLp 2 (-entry (a i) true • P i, -entry (a i) false • U i)
  let R (i : I) := WithLp.toLp 2 (entry (a i) false • Q i, entry (a i) true • V i)
  refine ⟨{ E := WithLp 2 (H.E × G.E) },L,R,?_,?_,?_⟩
  · intro i
    rw [← real_inner_self_eq_norm_sq]
    simp only [L, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq, norm_smul,
      norm_neg, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith [mul_le_mul_of_nonneg_left (hP i) (sq_nonneg (entry (a i) true)),
      mul_le_mul_of_nonneg_left (hU i) (sq_nonneg (entry (a i) false)), norm (a i)]
  · intro i
    rw [← real_inner_self_eq_norm_sq]
    simp only [R, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    linarith [mul_le_mul_of_nonneg_left (hQ i) (sq_nonneg (entry (a i) false)),
      mul_le_mul_of_nonneg_left (hV i) (sq_nonneg (entry (a i) true)), norm (a i)]
  · intro i j b
    have det := masked_det (a i) (a j)
    rw [← h i j, ← g i j] at det
    cases b <;> simp [overlap, row, sgn, L, R, real_inner_smul_left, real_inner_smul_right]
      <;> split_ifs at det ⊢ <;> linarith

#check exterior
#print axioms exterior
end PartialComposition.Weighted.Rotation
