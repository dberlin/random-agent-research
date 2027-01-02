module

public import AngularRootHull
public import AngularBandRays
public import ExteriorConeMass

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set Exterior Exterior.C16.Cone ConeTransfer

variable {x : ℝ}

/-- Squaring clears the fractional power in the positive-ray guide. -/
private lemma guide_large (hx : x ∈ SignedTangent.band 46) (h : 3.5 ≤ x) :
    550 ≤ angularG₀ 46 x := by
  have hx₂ : x^2 < (46:ℝ) := sub_pos.mp (SignedTangent.rad_pos (by norm_num) hx)
  have he : 0 < 1-x^2/46 := by linarith
  have hu : 1-x^2/46 ≤ 3/4 := by nlinarith
  rw [angularG₀,Nat.cast_ofNat]
  refine le_trans ?_ (rpow_le_rpow_of_nonpos he hu (by norm_num))
  apply le_of_sq_le_sq _ (by positivity)
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/4),
    show -((46:ℝ)-1)/2*((2:ℕ):ℝ) = -((45:ℕ):ℝ) by norm_num,
    rpow_neg (by norm_num : (0:ℝ) ≤ 3/4), rpow_natCast]
  norm_num

lemma right_price (hx : x ∈ SignedTangent.band 46) (h : 3.5 ≤ x) :
    22*x*angularM 46 x ≤ proposal.L*angularG₀ 46 x := by
  have hm := mass_upper (n := 46) (by norm_num) (by linarith : 0 < x)
  rw [le_div_iff₀ (by norm_num; linarith)] at hm
  have hL : 0.044 ≤ proposal.L := by norm_num [proposal,price,scale]
  have hh := mul_le_mul hL (guide_large hx h) (by norm_num) (by linarith)
  norm_num at hm
  linarith only [hm,hh]

lemma right_weight (hx : x ∈ SignedTangent.band 46) (h : 3.5 ≤ x) :
    18*x*angularM 46 x ≤ proposal.weight 46 6.5 0.75 x := by
  have hm := mass_pos_ray (n := 46) (by norm_num) hx
  have hn := (div_le_one hm).mp (ratio_mem (n := 46) (by norm_num) hx (by linarith)).2
  have sx : 0 ≤ x := by linarith
  have hs : √6.5 ≤ 2.55 := sqrt_le_iff.mpr (by norm_num)
  have hb : √6.5*(6.5*x*angularN 46 x) ≤ 2.55*(6.5*x*angularM 46 x) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 6.5*x))
      (sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_right hs (by positivity))
  let d := √6.5*((6.5-1)/(1-1/((46:ℕ):ℝ))-6.5*x*angularN 46 x)
  have hd : -(2.55*6.5)*(x*angularM 46 x) ≤ d := by
    unfold d
    rw [mul_sub]
    linarith only [hb,mul_nonneg (sqrt_nonneg (6.5:ℝ))
      (by norm_num : 0 ≤ ((6.5:ℝ)-1)/(1-1/((46:ℕ):ℝ)))]
  have he : -12.5*(x*angularM 46 x) ≤ min (0.55*d) (0.75*d) := by
    apply le_min <;> linarith only [hd,mul_nonneg sx hm.le]
  have hw := le_max_right 0 (proposal.L*angularG₀ 46 x-angularM 46 x+min (0.55*d) (0.75*d))
  change _ ≤ angularM 46 x + 2 * max 0 (proposal.L*angularG₀ 46 x-angularM 46 x+min (0.55*d) (0.75*d))
  linarith only [right_price hx h,hw,he,mul_le_mul_of_nonneg_right h hm.le,hm]

end SphericalCovering.AngularLoss.AngularRoot.Cell
