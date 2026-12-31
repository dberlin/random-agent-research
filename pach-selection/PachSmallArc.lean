module

public import PachSmallEnvelope

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

lemma small_sqrt {x y t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ smallL t)
    (hy : 0 ≤ y) (hy' : y ≤ smallL t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    1-smallL t ≤ √((1-x)*(1-y)) ∧ √((1-x)*(1-y)) ≤ 1 := by
  have h : 0 ≤ 1-smallL t := by unfold smallL; nlinarith [ht.1,ht.2]
  constructor
  · apply le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) h (by linarith)
  · exact sqrt_le_one.mpr ((mul_le_of_le_one_right (by linarith : 0 ≤ 1-x)
      (sub_le_self 1 hy)).trans (sub_le_self 1 hx))

lemma small_arc_excess {x : ℝ} (hx : |x| ≤ 0.29) : |arcsin x-x| ≤ 0.005 := by
  have h (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 0.29) : |arcsin u-u| ≤ 0.005 := by
    have h₁ := arcsin_quintic hu (by linarith)
    have h₂ := arcsin_cubic hu (by linarith)
    unfold arcUpper at h₁
    rw [abs_le]
    constructor
    · linarith only [h₂,pow_nonneg hu 3]
    · linarith only [h₁,pow_le_pow_left₀ hu hu' 3,pow_le_pow_left₀ hu hu' 5]
  rcases le_total 0 x with he|he
  · exact h x he (le_of_abs_le hx)
  · have h₁ := h (-x) (neg_nonneg.mpr he) ((neg_le_abs _).trans hx)
    rwa [arcsin_neg,neg_sub_neg,abs_sub_comm] at h₁

/-- Uniform error against the opposite *unconditioned* correlation. -/
theorem small_arc {d k D t : ℝ} (hd : |d| ≤ 0.237) (hk : |k| ≤ smallC t)
    (hD : 1-smallL t ≤ D) (hD' : D ≤ 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |arcsin ((d+k)/D)-d| ≤ 0.0144+0.0393*t^2 := by
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  unfold smallL at hD
  unfold smallC at hk
  have hD₀ : 0.919 ≤ D := by linarith
  have hD₁ : 0 < D := by linarith
  have h₁ : |(d+k)/D| ≤ 0.29 := by
    rw [abs_div,abs_of_pos hD₁,div_le_iff₀ hD₁]
    linarith only [abs_add_le d k,hd,hk,hD₀,ht']
  have h₂ : |(d+k)/D-d| ≤ 0.0094+0.0393*t^2 := by
    rw [show (d+k)/D-d = (k+d*(1-D))/D by field_simp; ring,abs_div,abs_of_pos hD₁,div_le_iff₀ hD₁]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hD')]
    linarith only [hk,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hD'),hD,
      mul_le_mul_of_nonneg_left hD₀ (show 0 ≤ 0.0094+0.0393*t^2 by positivity),sq_nonneg t]
  exact (abs_sub_le _ ((d+k)/D) _).trans (by linarith only [small_arc_excess h₁,h₂])

/-- The reciprocal-square-root error only needs charging to negative changes. -/
lemma small_reciprocal {r t : ℝ} (hr : |r| ≤ 0.237) (hr' : r^2 ≤ 0.051^2 + (0.237*t)^2) :
    1 ≤ 1/√(1-r^2) ∧ 1/√(1-r^2) ≤ 1+0.0015+0.031*t^2 := by
  have he : r^2 ≤ 0.237^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hr 2
  constructor
  · linarith only [reciprocal_sqrt_lower (sq_nonneg r) (by linarith),sq_nonneg r]
  · linarith only [reciprocal_sqrt_upper (sq_nonneg r) (by linarith),hr',sq_nonneg t,
      mul_le_mul_of_nonneg_right he (sq_nonneg r)]

end PachSelection.Orthant
