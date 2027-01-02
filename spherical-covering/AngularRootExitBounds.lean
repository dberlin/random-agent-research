module

public import AngularBandRays

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.ExitBounds
open Set

/-- Work with the actual tilted mean of C. Since S ≥ TZ and the tilted
mean of Z is at least one, the H term absorbs the entire T-dependent loss. -/
theorem price {T s m H C g F X f : ℝ} (ht : T ∈ Icc (0:ℝ) 1)
    (hs : 8.75 ≤ s) (hm : m ∈ Icc (0:ℝ) (T/8.75)) (hh : 0.434+0.637*T ≤ H)
    (hc : -0.176 ≤ C) (hg : |g| ≤ 0.00001) (hu : F ≤ 1.01) (hx : 0 ≤ X) (hf : 0 ≤ f) :
    (C+0.25)*s ≤ f-F+(1-1/46)*X+s*((1+253/45*m)*(C+g)+(1-1/46-m)*H) := by
  have hmt := (le_div_iff₀ (by norm_num : (0:ℝ) < 8.75)).mp hm.2
  have hl : 0.86 ≤ 1-1/46-m := by linarith only [hmt,ht.2]
  have h₁ := mul_le_mul hl hh (by linarith only [ht.1]) (by linarith only [hl])
  have h₂ := mul_le_mul_of_nonneg_left (show -0.177 ≤ C+g by linarith only [hc,(abs_le.mp hg).1]) hm.1
  have h₃ : C+0.37 ≤ (1+253/45*m)*(C+g)+(1-1/46-m)*H := by
    linarith only [h₁,h₂,hmt,ht.1,(abs_le.mp hg).1]
  linarith only [mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ s),hs,hx,hf,hu]

theorem aux {T s m C X B j : ℝ} (ht : T ≤ 1) (hs : 8.75 ≤ s)
    (hm : m ∈ Icc (0:ℝ) (T/8.75)) (hc : -0.176 ≤ C) (hx : X ∈ Icc (-0.041:ℝ) 1.64)
    (hb : B ∈ Icc (-0.375:ℝ) 0.954) (hj : |j| ≤ 0.005) :
    |s*(1-0.22*(1+253/45*m))*C+X-B-j| ≤ max 0.26 (0.78*C+0.27)*s := by
  let a := 1-0.22*(1+253/45*m)
  have ha : a ∈ Icc (0.63:ℝ) 0.78 := by
    have hmt := (le_div_iff₀ (by norm_num : (0:ℝ) < 8.75)).mp hm.2
    unfold a; constructor <;> linarith only [hm.1,hmt,ht]
  have hp : 0 ≤ s := by linarith
  apply abs_le.mpr
  constructor
  · have e : -0.138 ≤ a*C := by
      linarith only [mul_le_mul_of_nonneg_left hc (by linarith [ha.1] : 0 ≤ a),ha.2]
    change _ ≤ s*a*C+X-B-j
    linarith only [mul_le_mul_of_nonneg_left e hp,hs,hx.1,hb.2,(abs_le.mp hj).2,
      mul_le_mul_of_nonneg_right (le_max_left (0.26:ℝ) (0.78*C+0.27)) hp]
  have e : a*C ≤ 0.78*C+0.03 := by
    linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ha.2),ha.1]
  change s*a*C+X-B-j ≤ _
  linarith only [mul_le_mul_of_nonneg_left e hp,hs,hx.2,hb.1,(abs_le.mp hj).1,
    mul_le_mul_of_nonneg_right (le_max_right (0.26:ℝ) (0.78*C+0.27)) hp]

theorem squares {C : ℝ} (hc : C ∈ Icc (-0.176:ℝ) 1.051) :
    (1.65:ℝ)^2 ≤ 500*7*(C+0.25) ∧ (max 0.26 (0.78*C+0.27))^2 ≤ 18/100*7*(C+0.25) := by
  constructor
  · linarith only [hc.1]
  rcases max_choice (0.26:ℝ) (0.78*C+0.27) with h|h <;> rw [h]
  · linarith only [hc.1]
  linarith only [mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr hc.2),hc.1,hc.2]

end SphericalCovering.AngularLoss.AngularRoot.Cell.ExitBounds
