module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

lemma endpoint_comparison {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt f d x) : f a ≤ f b := by
  have hc : ContinuousOn f (Set.Icc a b) := fun x hx =>
    (h x hx).choose_spec.2.continuousAt.continuousWithinAt
  have hm : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · intro x hx
      exact (h x (interior_subset hx)).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d,hd,he⟩ := h x (interior_subset hx)
      rwa [he.deriv]
  exact hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

lemma reciprocal_sqrt_lower {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) :
    1 + y/2 ≤ 1 / √(1-y) := by
  have h := sub_pos.mpr hy'
  rw [le_div_iff₀ (sqrt_pos.mpr h)]
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow, sq_sqrt h.le]
  linarith only [sq_nonneg y, pow_nonneg hy 3]

lemma reciprocal_sqrt_upper {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 0.44) :
    1 / √(1-y) ≤ 1 + y/2 + 0.62*y^2 := by
  have h : 0 < 1-y := by linarith
  rw [div_le_iff₀ (sqrt_pos.mpr h)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt h.le]
  have he : 0 ≤ 0.49 - 0.87*y - 0.2356*y^2 - 0.3844*y^3 := by
    linarith only [hy', pow_le_pow_left₀ hy hy' 2, pow_le_pow_left₀ hy hy' 3]
  linarith only [mul_nonneg (sq_nonneg y) he]

/-- Integrated sharp lower estimate, used at the large-pair cutoff. -/
lemma arcsin_cubic {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : x + x^3/6 ≤ arcsin x := by
  let f (t : ℝ) := arcsin t - (t + t^3/6)
  suffices h : f 0 ≤ f x by simpa [f, sub_nonneg] using h
  apply endpoint_comparison hx
  intro t ht
  obtain ⟨ht,ht'⟩ := ht
  have ht₁ : t < 1 := lt_of_le_of_lt ht' hx'
  have h := (hasDerivAt_arcsin (x := t) (by linarith) ht₁.ne).sub
    ((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 3).div_const 6))
  refine ⟨_, ?_, h⟩
  norm_num
  rw [← one_div]
  linarith only [reciprocal_sqrt_lower (sq_nonneg t) (by nlinarith)]

/-- A fifth-degree upper polynomial valid beyond `2*0.275/0.83`. -/
def arcUpper (x : ℝ) := x + x^3/6 + 0.124*x^5

lemma arcsin_quintic {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.663) : arcsin x ≤ arcUpper x := by
  let f (t : ℝ) := arcUpper t - arcsin t
  suffices h : f 0 ≤ f x by simpa [f,arcUpper,sub_nonneg] using h
  apply endpoint_comparison hx
  intro t ht
  obtain ⟨ht,ht'⟩ := ht
  have h := (((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 3).div_const 6)).add
    (((hasDerivAt_id' t).pow 5).const_mul 0.124)).sub
      (hasDerivAt_arcsin (x := t) (by linarith) (by linarith))
  refine ⟨_, ?_, h⟩
  norm_num
  rw [← one_div]
  linarith only [reciprocal_sqrt_upper (sq_nonneg t) (by nlinarith)]

lemma arcsin_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.09) : arcsin x ≤ 1.01*x := by
  refine (arcsin_quintic hx (by linarith)).trans ?_
  unfold arcUpper
  linarith only [hx, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' 2) hx,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' 4) hx]

end PachSelection.Orthant
