module

public import ExteriorConeEnvelope
public import ExteriorConeCorners
public import ExteriorConeDiagonal

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set ConeTransfer

variable {s : Strip} {n : ℕ} {K t T x : ℝ}

def limit (s : Strip) (K : ℝ) := 1/((-left s)*√K)

/-- Data on the compact argument interval. In particular, none of these
obligations ranges over the unbounded rescaled negative exit parameter. -/
structure LeftCheck (hs : s.Covers n K) (t T : ℝ) where
  d : ℝ
  Bm : ℝ
  Bp : ℝ
  Cm : ℝ
  Cp : ℝ
  Cd : ℝ
  envelope : Envelope s (actual hs t) Bm Bp Cm Cp Cd
  tilt : s ≠ .first → ∀ u ∈ Icc (0:ℝ) 1,
    |tiltPenalty (n*regularA n K) (fun v => (actual hs t).C v + (actual hs t).g T)
      (actual hs t).H u| ≤ d
  corners : ∀ u ∈ Icc (0:ℝ) 1, ∀ l ∈ ({0,limit s K} : Set ℝ), ∀ m ∈ ({0,limit s K} : Set ℝ),
    corner s n K T d Bm Bp Cm Cp Cd (actual hs t) l m u

private theorem negative_velocity (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx₀ : x ≤ -2) : |rayV n K T x| * (angularN n x/angularM n x) =
      exitScale n K x * (1+n*regularA n K*(T/((-x)*√K))) := by
  have hk := zero_lt_one.trans hs.2.1
  have hr := sqrt_pos.mpr hk
  have ha : 0 ≤ regularA n K := hs.bounds.2.2.2.2.2.1
  have hx : 0 < -x := by linarith
  have hv : rayV n K T x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le
    (sub_nonpos.mpr (le_trans (by linarith : x ≤ 0)
      (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) hr.le) hT.1)))
  rw [abs_of_nonpos hv,rayV,exitScale]
  have hx' : x ≠ 0 := by linarith
  field_simp
  ring

theorem left_point (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (h : Bounds s n K)
    (hc : FieldCost.Test s (1/n) t ∧ FieldCost.Upper s (1/n) t)
    (hT : T ∈ Icc (0:ℝ) 1) (e : LeftCheck hs t T) (hx : x ∈ SignedTangent.band n)
    (hxL : x ≤ left s) (hf : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n))) : Point hs t T x := by
  have hk := zero_lt_one.trans hs.2.1
  have hr := sqrt_pos.mpr hk
  have hL : left s ≤ -2 := by cases s <;> norm_num [left]
  have hx₀ := hxL.trans hL
  have h₁ : 0 < -left s := by linarith
  have h₂ : 0 < -x := by linarith
  have hy := scale_pos hs hx hx₀
  obtain ⟨hr₁,hr₂⟩ := negative_ratio (by linarith [hs.1]) hx hx₀
  have hz := hr₁.trans hr₂
  have hmin : -left s*√K ≤ -x*√K := mul_le_mul_of_nonneg_right (neg_le_neg hxL) hr.le
  have hl : 1/exitScale n K x ∈ Icc 0 (limit s K) := by
    exact ⟨by positivity,one_div_le_one_div_of_le (mul_pos h₁ hr)
      (hmin.trans (le_mul_of_one_le_right (mul_pos h₂ hr).le hz))⟩
  have hm : T/((-x)*√K) ∈ Icc 0 (limit s K) :=
    ⟨div_nonneg hT.1 (mul_pos h₂ hr).le,
      (div_le_div_of_nonneg_right hT.2 (mul_pos h₂ hr).le).trans
        (one_div_le_one_div_of_le (mul_pos h₁ hr) hmin)⟩
  have hz' := zero_lt_one.trans_le hz
  have hm' := mean_corner hs hT hx hf hz' hl hm e.corners
  obtain ⟨hF,_,hj⟩ := diagonal_bounds hs ht ht₀ he h hT
  obtain ⟨hH,hC⟩ := e.envelope.paired hs hT hx hx₀ hf
  obtain ⟨hmj,hpj⟩ := left_aux _ hs hT hx hx₀ hf hj e.envelope.b e.envelope.first hC
  exact hm'.point hz' hy (leftPrice_lower _ hs hT hx hx₀ hf hF hH e.tilt)
    (weight_lower hs ht ht₀ he h hc hx hx₀) (negative_velocity hs hT hx₀).le hmj hpj

end SphericalCovering.AngularLoss.Exterior.C16.Cone
