module

public import FaceSignQuadratic

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset FairSigns Real
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- Bound the four-cycle contraction by Cauchy–Schwarz on each row. -/
lemma quad_contraction (I : Finset ι) (b : ℝ) (a : ι → ℝ) :
    (∑ i ∈ I, a i * mean (fun w =>
      lin I (F.centeredEdge b i) w * (F.quad b I w * lin I a w))) ≤
      2 * mean (fun w => F.quad b I w ^ 2) * (∑ i ∈ I, a i ^ 2) := by
  let v j := ∑ k ∈ I, F.centeredEdge b j k * a k
  have he (i : ι) : mean (fun w => lin I (F.centeredEdge b i) w * (F.quad b I w * lin I a w)) =
      ∑ j ∈ I, F.centeredEdge b i j * v j := by
    rw [mean_lin_expand]
    exact sum_congr rfl fun j hj => by rw [F.quad_mixed hj]
  have h₁ : (∑ i ∈ I, a i * ∑ j ∈ I, F.centeredEdge b i j * v j) = ∑ j ∈ I, v j ^ 2 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sq,show v j * v j = (∑ i ∈ I, F.centeredEdge b j i * a i) * v j from rfl,sum_mul]
    exact sum_congr rfl fun i _ => by rw [F.centeredEdge_symm b i j]; ring
  simp only [he]
  rw [h₁,F.quad_variance,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sum_mul]
  exact sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq I (F.centeredEdge b j) a

lemma quad_linear_bound (I : Finset ι) (b : ℝ) (a : ι → ℝ) :
    mean (fun w => F.quad b I w ^ 2 * lin I a w ^ 2) ≤
      5 * mean (fun w => F.quad b I w ^ 2) * (∑ i ∈ I, a i ^ 2) := by
  let V := mean (fun w => F.quad b I w ^ 2)
  let d i := mean (fun w => lin I (F.centeredEdge b i) w * (F.quad b I w * lin I a w))
  have h₁ (i : ι) (hi : i ∈ I) : a i * mean (fun w => sign w i * (F.quad b I w ^ 2 * lin I a w)) ≤
      V * a i ^ 2 + 2 * (a i * d i) := by
    have h : 0 ≤ mean (fun w => lin I (F.centeredEdge b i) w ^ 2) := by
      rw [mean_lin_sq]; exact sum_nonneg fun _ _ => sq_nonneg _
    rw [F.quad_mixed_sq hi]
    unfold V d
    linarith only [mul_nonneg (sq_nonneg (a i)) h]
  have h₂ := sum_le_sum h₁
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h₂
  have h₃ : (∑ i ∈ I, a i*d i) ≤ 2*V*(∑ i ∈ I, a i^2) := F.quad_contraction I b a
  have he (w : Sample ι) : F.quad b I w ^ 2 * lin I a w ^ 2 =
      lin I a w * (F.quad b I w ^ 2 * lin I a w) := by ring
  simp only [he]
  rw [mean_lin_expand]
  change _ ≤ 5*V*_
  linarith only [h₂,h₃]

/-- Fourth moment of a centered sign quadratic. The flip computation
counts paired edges and the mixed contraction counts the four-cycles. -/
theorem quad_fourth (I : Finset ι) (b : ℝ) :
    mean (fun w => F.quad b I w ^ 4) ≤ 15 * mean (fun w => F.quad b I w ^ 2) ^ 2 := by
  let V := mean (fun w => F.quad b I w ^ 2)
  have h (i : ι) (hi : i ∈ I) :
      mean (fun w => sign w i * (lin I (F.centeredEdge b i) w * F.quad b I w ^ 3)) ≤
        15*V*(∑ j ∈ I, F.centeredEdge b i j ^ 2) := by
    refine (F.quad_cube hi b).trans ?_
    unfold V
    linarith only [F.quad_linear_bound I b (F.centeredEdge b i)]
  have ht := sum_le_sum h
  rw [← mul_sum] at ht
  have he (w : Sample ι) : F.quad b I w ^ 4 = F.quad b I w * F.quad b I w ^ 3 := by ring
  have hv : V = (∑ i ∈ I, ∑ j ∈ I, F.centeredEdge b i j ^ 2)/2 := F.quad_variance I b
  simp only [he]
  rw [F.quad_expand]
  change _ ≤ 15*V^2
  linarith only [ht,congrArg (fun z => V*z) hv]

/-- A polynomial form of the `L¹,L²,L⁴` interpolation, avoiding division
by the variance in the degenerate case. -/
theorem quad_cost {I : Finset ι} {b Z : ℝ} (hz : 0 ≤ Z)
    (h : ∀ w : Sample ι, F.quad b I w ≤ 4*Z) :
    (∑ i ∈ I, ∑ j ∈ I, F.centeredEdge b i j ^ 2) ≤ 1920*Z^2 := by
  let Q := F.quad b I
  let V := mean (fun w => Q w^2)
  have hv : 0 ≤ V := by unfold V Q; rw [F.quad_variance]; positivity
  have h₁ : mean (fun w => |Q w|) ≤ 8*Z := by
    have he (w : Sample ι) : |Q w| ≤ 8*Z-Q w := by
      have hh : Q w ≤ 4*Z := h w
      rw [abs_le]; constructor <;> linarith
    have ht := mean_mono he
    rw [mean_sub,mean_const,show mean Q = 0 from F.quad_centered I b,sub_zero] at ht
    exact ht
  let r := √(15*V)
  have hr : 0 ≤ r := sqrt_nonneg _
  have hr' : r^2 = 15*V := Real.sq_sqrt (by positivity)
  have h₂ (w : Sample ι) : (3*r^2) * Q w^2 ≤ Q w^4 + (2*r^3)*|Q w| := by
    have ht := mul_nonneg (mul_nonneg (abs_nonneg (Q w)) (sq_nonneg (|Q w|-r)))
      (add_nonneg (abs_nonneg (Q w)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr))
    have h₄ : Q w ^ 4 = |Q w| ^ 4 := by
      rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,pow_mul,sq_abs]
    rw [h₄,← sq_abs (Q w)]
    linarith only [ht]
  have h₃ := mean_mono h₂
  rw [mean_mul,mean_add,mean_mul (2*r^3)] at h₃
  have h₄ : mean (fun w => Q w ^ 4) ≤ 15*V^2 := F.quad_fourth I b
  have h₅ : V ≤ 8*r*Z := by
    rcases hv.eq_or_lt with e | e
    · rw [← e]; positivity
    apply le_of_mul_le_mul_left _ e
    change 3*r^2*V ≤ _ at h₃
    linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h₁ (pow_nonneg hr 3),
      congrArg (fun a => a*V) hr',congrArg (fun a => a*r*Z) hr']
  have h₆ : V ≤ 960*Z^2 := by
    rcases hv.eq_or_lt with e | e
    · rw [← e]; positivity
    apply le_of_mul_le_mul_left _ e
    linarith only [pow_le_pow_left₀ hv h₅ 2,congrArg (fun a => a*Z^2) hr']
  have he : V = (∑ i ∈ I, ∑ j ∈ I, F.centeredEdge b i j ^ 2)/2 := F.quad_variance I b
  linarith only [he,h₆]

end PachSelection.FacetWeights
