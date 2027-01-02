module

public import ExteriorConeBetaTest
public import ExteriorConeIntegrate
public import ExteriorConePositive
public import ExteriorConeRootPrice
public import ExteriorConeScale

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set ConeTransfer

variable {s : Strip} {n : ℕ} {K t T x : ℝ}

/-- At the root the same cost comparison supplies both signs needed for
all positive rays. -/
theorem root_interval (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (h : Bounds s n K)
    (hc : FieldCost.Test s (1/n) t ∧ FieldCost.Upper s (1/n) t) :
    tangentValue n (centerPrice s n K) t ∈ Icc (0.995:ℝ) 1.01 ∧
    tangentBeta n K (centerPrice s n K) t ∈ Icc s.b.beta (rightRow s).betaMax := by
  have hl : 0.995 ≤ tangentValue n (centerPrice s n K) t :=
    FieldCost.price hs ht ht₀ he hc.1 (by norm_num [bias_exact,Slope.nano])
      (by norm_num [bias_exact,Slope.nano]) (Diagonal.residuals hs h.first h.second h.third)
  have hu := root_price_upper hs ht ht₀ he h hc.2
  have hb := ((Roots.result hs ht ht₀ he).signs _ hl).bounds hs ht ht₀ he
  exact ⟨⟨hl,hu⟩,hb.2.2.1,beta_bound hs ht ht₀ he hu⟩

theorem positive_tail (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (h : Bounds s n K)
    (hc : FieldCost.Test s (1/n) t ∧ FieldCost.Upper s (1/n) t)
    (hfields : ∀ u ∈ Icc (0:ℝ) 1, -(rightRow s).hNeg ≤ (actual hs t).H u ∧
      (actual hs t).H u ≤ (rightRow s).hMax ∧ |(actual hs t).C u| ≤ (rightRow s).cMax ∧
      |(actual hs t).b u| ≤ (rightRow s).bMax)
    (hT : T ∈ Icc (0:ℝ) 1) (hg : |(actual hs t).g T| ≤ 0.00001)
    (hF : (actual hs t).F T ≤ 1.00001) (hj : |(actual hs t).j T| ≤ 0.005)
    (hx : x ∈ SignedTangent.band n) (hx₀ : rightCut s ≤ x)
    (hfeas : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n))) : Point hs t T x := by
  have hK := zero_lt_one.trans hs.2.1
  have hr : √K ≤ x := le_trans (Real.sqrt_le_iff.mpr ⟨by cases s <;> norm_num [rightCut],
    hs.2.2.2.trans (by cases s <;> norm_num [Strip.b,rightCut])⟩) hx₀
  have hx' : 0 ≤ x := (sqrt_nonneg _).trans hr
  have hsq : x^2 < n := (Real.lt_sqrt hx').mp hx.2
  obtain ⟨hf0,hβ⟩ := root_interval hs ht ht₀ he h hc
  have hβ₀ : 0 ≤ tangentBeta n K (centerPrice s n K) t :=
    le_trans (by cases s <;> norm_num [Strip.b]) hβ.1
  have hV := rayV_ratio_bounds hs hT hx hr
  obtain ⟨hP,hJ⟩ := right_integral (c := centerPrice s n K) (actual hs t) hs hT hsq hfeas
    hfields hg hF hj (rayY_bounds hs.1 hx hx' K).2 (rayV_bounds hs hT hr).1 hV.2
  have hf := tangent_lower hs hx hx₀ (scale_lower hs)
  rw [show tailSlope s = (rightRow s).fMin by cases s <;> norm_num [tailSlope,rightRow]] at hf
  rw [show rightCut s = (rightRow s).cut by cases s <;> norm_num [rightCut,rightRow]] at hx₀
  refine right hs.2.2.2 hx₀ hf hβ.2 hP ?_ hJ (by rw [abs_of_nonneg hV.1]; exact hV.2)
  have hl := SignedTangent.L_pos (by linarith [hs.1]) hx
  have diff : SignedTangent.H n x-K*SignedTangent.L n x ≤ x+0.83 :=
    (sub_le_self _ (mul_pos hK hl).le).trans (hazard_le hs.1 hx hx')
  unfold rayExcess
  linarith only [hf0.2,mul_le_mul_of_nonneg_left diff (mul_nonneg hβ₀ (sqrt_nonneg K))]

end SphericalCovering.AngularLoss.Exterior.C16.Cone
