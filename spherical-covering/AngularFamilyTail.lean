module

public import AngularFamilyC
public import AngularRootPair

@[expose] public section

/-! Negative-tail estimates for the 46-dimensional family. The sharper
mean at the actual cut `x ≤ -3.5` avoids spending the larger mean at `-2`
in the signed C column. No subdivision in K is needed. -/

namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Tail
open Real Set Exterior Exterior.Diagonal Exterior.C16.Cone ConeTransfer

variable {K T x : ℝ}

/-- Relative decay of the boundary moment. The denominator of H is
antitone, so it suffices to compare J at the two cuts. -/
theorem mean_bound (hx : x ∈ SignedTangent.band 46) (hx₀ : x ≤ -3.5) :
    SignedTangent.H 46 x ∈ Icc (0:ℝ) 0.001 := by
  have hm : (-2:ℝ) ∈ SignedTangent.band 46 := by
    have h : 2 < √46 := lt_sqrt (by norm_num) |>.mpr (by norm_num)
    exact ⟨by linarith,by linarith⟩
  obtain ⟨_,_,hu⟩ := negative_mass (n := 46) (by norm_num) (x := -2) (by simpa using hm) le_rfl
  push_cast at hu
  have hq := (SignedTangent.order (by norm_num : (3:ℝ) < 46) hx hm (by linarith)).1
  have hp := SignedTangent.q_pos (by norm_num : (0:ℝ) < 46) (by norm_num : (2:ℝ) < 46-1) hx
  have hp' := SignedTangent.q_pos (by norm_num : (0:ℝ) < 46) (by norm_num : (2:ℝ) < 46-1) hm
  refine ⟨(SignedTangent.H_pos (by norm_num) hx).le,?_⟩
  rw [SignedTangent.H,div_le_iff₀ hp]
  rw [SignedTangent.H,div_le_iff₀ hp'] at hu
  have hr := SignedTangent.rad_pos (by norm_num) hx
  have ht : SignedTangent.rad 46 x ≤ 0.81*SignedTangent.rad 46 (-2) := by
    unfold SignedTangent.rad; nlinarith only [hx₀,sq_nonneg (x+3.5)]
  have hf : SignedTangent.f 46 (46-1) x ≤ (0.81:ℝ)^21*SignedTangent.f 46 (46-1) (-2) := by
    unfold SignedTangent.f
    refine (Real.rpow_le_rpow hr.le ht (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by norm_num [SignedTangent.rad])]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num [SignedTangent.rad]) _)
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 0.81) (by norm_num)
      (by norm_num : ((21:ℕ):ℝ) ≤ (46-1-2)/2)).trans_eq (Real.rpow_natCast _ _)
  have hf' := SignedTangent.f_pos (by norm_num : (0:ℝ) < 46) (m := 46-1) hx
  have h := mul_le_mul ht hf hf'.le (by norm_num [SignedTangent.rad])
  unfold SignedTangent.J at hu ⊢
  norm_num at h hu hq hp ⊢
  linarith only [h,hu,hq,hp]

/-- In particular the mixed column lies strictly inside the candidate
`[-.043,1.929]`; the derivative contribution is bounded using `11K/46`. -/
theorem paired_C (hk : K ∈ Icc (6:ℝ) 7) (ht : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ SignedTangent.band 46) (hx₀ : x ≤ -3.5)
    (hf : T ≤ √K*x/46 + √((1-K/46)*(1-x^2/46))) :
    rayAverage 46 x (fun y => √K*(x+y)*angularZ 46 x y*
      value (family.data 46 K).degree (family.data 46 K).C (rayS 46 K T x y)) ∈
        Icc (-0.0005:ℝ) 1.677 := by
  have hK : K ∈ Icc (0:ℝ) 46 := ⟨by linarith only [hk.1],by linarith only [hk.2]⟩
  have h := signed_column hK ht hx (by linarith only [hx₀]) hf (a := (family.data 46 K).C)
    (fun _ hs => C_bounds hk hs) (fun _ hs => C_slope hk hs) (by norm_num)
  obtain ⟨hl,hu⟩ := mean_bound hx hx₀
  have hr : √K ≤ 2.646 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hk.2]⟩
  have hq := mul_le_mul hr hu hl (by norm_num)
  exact ⟨le_trans (by linarith only [hq]) h.1,h.2.trans (by linarith only [hq,hk.2])⟩

variable {s m C X B j A : ℝ}

/-- Lower price using the tilted H minorant; `A` is the actual coefficient
`(K-1)/(1-1/46)` and the price hypotheses are kept explicit. -/
theorem price {H g F f : ℝ} (ht : T ∈ Icc (0:ℝ) 1) (hs : 8.57 ≤ s)
    (hm : m ∈ Icc (0:ℝ) (T/8.57)) (ha : A ∈ Icc (0:ℝ) (276/45))
    (hh : 0.418+0.5*T ≤ H) (hc : -0.18 ≤ C) (hg : |g| ≤ 0.00001)
    (hu : F ≤ 1.01) (hx : 0 ≤ X) (hf : 0 ≤ f) :
    (C+0.29)*s ≤ f-F+(1-1/46)*X+s*((1+A*m)*(C+g)+(1-1/46-m)*H) := by
  have hmt := (le_div_iff₀ (by norm_num : (0:ℝ) < 8.57)).mp hm.2
  have hl : 0.86 ≤ 1-1/46-m := by linarith only [hmt,ht.2]
  have h₁ := mul_le_mul_of_nonneg_left hh (by linarith only [hl] : 0 ≤ 1-1/46-m)
  have h₂ := mul_le_mul_of_nonneg_left (show -0.181 ≤ C+g by linarith only [hc,(abs_le.mp hg).1])
    (mul_nonneg ha.1 hm.1)
  have h₃ : C+0.408 ≤ (1+A*m)*(C+g)+(1-1/46-m)*H := by
    linarith only [h₁,h₂,hmt,ht.1,(abs_le.mp hg).1,mul_le_mul_of_nonneg_right hl ht.1,
      mul_le_mul_of_nonneg_right ha.2 hm.1]
  linarith only [mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ s),hs,hx,hf,hu]

/-- Uniform `J₁` upper bound and its opposite signed companion. The
same tilted mean C is used here and in the price estimate. -/
theorem aux (ht : T ≤ 1) (hs : 8.57 ≤ s) (hm : m ∈ Icc (0:ℝ) (T/8.57))
    (ha : A ∈ Icc (0:ℝ) (276/45)) (hc : -0.18 ≤ C)
    (hx : X ∈ Icc (-0.0005:ℝ) 1.677) (hb : B ∈ Icc (-0.389:ℝ) 1.074) (hj : |j| ≤ 0.005) :
    |s*(1-0.22*(1+A*m))*C+X-B-j| ≤ max 0.267 (0.78*C+0.272)*s := by
  let a := 1-0.22*(1+A*m)
  have hm' : m ≤ 1/8.57 := hm.2.trans (div_le_div_of_nonneg_right ht (by norm_num))
  have ha' : a ∈ Icc (0.622:ℝ) 0.78 := by
    unfold a
    constructor
    · linarith only [mul_le_mul ha.2 hm' hm.1 (by norm_num)]
    · linarith only [mul_nonneg ha.1 hm.1]
  have hp : 0 ≤ s := by linarith
  apply abs_le.mpr
  constructor
  · have e : -0.1404 ≤ a*C := by
      linarith only [mul_le_mul_of_nonneg_left hc (by linarith [ha'.1] : 0 ≤ a),ha'.2]
    change _ ≤ s*a*C+X-B-j
    linarith only [mul_le_mul_of_nonneg_left e hp,hs,hx.1,hb.2,(abs_le.mp hj).2,
      mul_le_mul_of_nonneg_right (le_max_left (0.267:ℝ) (0.78*C+0.272)) hp]
  have e : a*C ≤ 0.78*C+0.029 := by
    linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ha'.2),ha'.1]
  change s*a*C+X-B-j ≤ _
  linarith only [mul_le_mul_of_nonneg_left e hp,hs,hx.2,hb.1,(abs_le.mp hj).1,
    mul_le_mul_of_nonneg_right (le_max_right (0.267:ℝ) (0.78*C+0.272)) hp]

/-- Exact minimum slack of the scalar envelope, attained at `C = -.18`.
The second branch is a concave quadratic whose minimum is at a corner. -/
theorem corner_slack (hc : C ∈ Icc (-0.18:ℝ) 1.082) :
    0.057015 ≤ 18/100*6.48*(C+0.29) - (max 0.267 (0.78*C+0.272))^2 := by
  rcases max_choice (0.267:ℝ) (0.78*C+0.272) with h|h <;> rw [h]
  · linarith only [hc.1]
  linarith only [mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr hc.2),hc.1,hc.2]

theorem squares (hc : C ∈ Icc (-0.18:ℝ) 1.082) :
    (1.72:ℝ)^2 ≤ 500*6.48*(C+0.29) ∧
      (max 0.267 (0.78*C+0.272))^2 ≤ 18/100*6.48*(C+0.29) :=
  ⟨by linarith only [hc.1],by linarith only [corner_slack hc]⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Tail
