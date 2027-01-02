module

public import ExteriorConeNegative
public import ExteriorConeIntegrate
import all AngularTangents

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real MeasureTheory Set SignedTangent ConeTransfer

variable {s : Strip} {n : ℕ} {K T x L H c d : ℝ} {U U' : ℝ → ℝ}

private lemma pair_nonneg {b : ℝ} {G : ℝ → ℝ} (hx : x ≤ 0) (hb : -x ≤ b)
    (hG : ContinuousOn G (Icc x b)) (hp : ∀ z ∈ Icc 0 (-x), 0 ≤ G (-z) + G z)
    (ht : ∀ z ∈ Icc (-x) b, 0 ≤ G z) : 0 ≤ ∫ z in x..b, G z := by
  have ha : 0 ≤ -x := neg_nonneg.mpr hx
  have h₀ := ha.trans hb
  have hi {a e : ℝ} (h₁ : x ≤ a) (h₂ : a ≤ e) (h₃ : e ≤ b) :
      IntervalIntegrable G volume a e :=
    ContinuousOn.intervalIntegrable_of_Icc h₂ (hG.mono (Icc_subset_Icc h₁ h₃))
  have hr : ContinuousOn (fun z => G (-z)) (Icc 0 (-x)) :=
    hG.comp continuous_neg.continuousOn (fun z hz =>
      ⟨neg_le_neg_iff.mp (by simpa using hz.2), (neg_nonpos.mpr hz.1).trans h₀⟩)
  have h := intervalIntegral.integral_nonneg (μ := volume) ha hp
  rw [intervalIntegral.integral_add (ContinuousOn.intervalIntegrable_of_Icc ha hr)
    (hi hx ha hb),intervalIntegral.integral_comp_neg,neg_neg,neg_zero,
    intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hx h₀) (hi hx ha hb)] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl (hx.trans ha) hb)
    (hi (hx.trans ha) hb le_rfl)]
  exact add_nonneg h (intervalIntegral.integral_nonneg hb ht)

private lemma pair_slope (hdU : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt U (U' u) u)
    (hc : ∀ u ∈ Icc (0:ℝ) 1, c ≤ U' u) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b) :
    c*(b-a) ≤ U b-U a := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have hsub := Icc_subset_Icc ha.1 hb.2
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope U U' h
    (fun u hu => (hdU u (hsub hu)).continuousAt.continuousWithinAt)
    (fun u hu => hdU u (hsub (Ioo_subset_Icc_self hu)))
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((hc z (hsub (Ioo_subset_Icc_self hz))).trans_eq he)

/-- On the paired part the constant term cancels. On the remaining positive
part the lower range bound suffices, since the quadratic correction is nonpositive. -/
private lemma signed_lower (hn : 3 < (n:ℝ)) (hk : 0 ≤ K) (hx : x ∈ band n) (hx₀ : x ≤ 0)
    {S : ℝ → ℝ} (hS : Continuous S) (hm : MapsTo S (Icc x √(n:ℝ)) (Icc 0 1))
    (hs : ∀ z, S z - S (-z) = 2*√K*z/n)
    (hU : ∀ u ∈ Icc (0:ℝ) 1, L ≤ U u)
    (hdU : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt U (U' u) u)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, c ≤ U' u) (hc : c ≤ 0) :
    L*√K*SignedTangent.H n x+c*K/n ≤
      (∫ z in x..√(n:ℝ), √K*z*U (S z)*f n (n-1) z) / q n (n-1) x := by
  have hp : 0 < (n:ℝ) := by linarith
  have h₁ : 2 < (n:ℝ)-1 := by linarith
  have ha : -x ≤ √(n:ℝ) := by linarith [hx.1]
  have hf := f_cont (n:ℝ) h₁
  have hf₀ {z : ℝ} (hz : z ∈ Icc x √(n:ℝ)) : 0 ≤ f n (n-1) z := by
    have hz' := pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr ⟨hx.1.le.trans hz.1,hz.2⟩) 2
    rw [sq_abs,sq_sqrt hp.le] at hz'
    exact rpow_nonneg (sub_nonneg.mpr hz') _
  have hu : ContinuousOn U (Icc 0 1) := fun u h => (hdU u h).continuousAt.continuousWithinAt
  have hv : ContinuousOn (fun z => U (S z)) (Icc x √(n:ℝ)) := hu.comp hS.continuousOn hm
  let G (z : ℝ) := √K*z*U (S z)*f n (n-1) z - L*√K*(z*f n (n-1) z) -
    c*K/n*(z^2*f n (n-1) z)
  have hi : ContinuousOn (fun z => √K*z*U (S z)*f n (n-1) z) (Icc x √(n:ℝ)) := by fun_prop
  have hj : Continuous (fun z => L*√K*(z*f n (n-1) z)) := by fun_prop
  have h₂ : Continuous (fun z => c*K/n*(z^2*f n (n-1) z)) := by fun_prop
  have hG : 0 ≤ ∫ z in x..√(n:ℝ), G z := by
    apply pair_nonneg (G := G) hx₀ ha ((hi.sub hj.continuousOn).sub h₂.continuousOn)
    · intro z hz
      have hz₀ := hz.1
      have hz' : z ∈ Icc x √(n:ℝ) := ⟨hx₀.trans hz₀,hz.2.trans ha⟩
      have hm' : -z ∈ Icc x √(n:ℝ) := ⟨by linarith [hz.2],by linarith [hx.2]⟩
      have hle : S (-z) ≤ S z := sub_nonneg.mp (by rw [hs]; positivity)
      have h := pair_slope hdU hb (hm hm') (hm hz') hle
      rw [hs] at h
      have he : f n (n-1) (-z) = f n (n-1) z := by simp [f,rad]
      unfold G
      rw [he]
      convert mul_nonneg (mul_nonneg (by positivity : 0 ≤ √K*z) (hf₀ hz')) (sub_nonneg.mpr h) using 1
      rw [← sq_sqrt hk]
      simp only [sqrt_sq (sqrt_nonneg K)]
      ring
    · intro z hz
      have hz₀ := (neg_nonneg.mpr hx₀).trans hz.1
      have hz' : z ∈ Icc x √(n:ℝ) := ⟨hx₀.trans hz₀,hz.2⟩
      have hf' := hf₀ hz'
      unfold G
      apply sub_nonneg.mpr
      refine le_trans (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hk) hp.le)
        (mul_nonneg (sq_nonneg z) hf')) ?_
      convert mul_nonneg (mul_nonneg (by positivity : 0 ≤ √K*z) hf')
        (sub_nonneg.mpr (hU _ (hm hz'))) using 1
      ring
  have hi' := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx.2.le hi
  unfold G at hG
  rw [intervalIntegral.integral_sub (hi'.sub (hj.intervalIntegrable _ _)) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_sub hi' (hj.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,J_integral hp h₁ hx] at hG
  have hq := q_pos hp h₁ hx
  rw [le_div_iff₀ hq,SignedTangent.H,add_mul,mul_assoc _ (_ / _),div_mul_cancel₀ _ hq.ne']
  linarith only [hG,mul_le_mul_of_nonpos_left (negative_second hn hx hx₀)
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hk) hp.le)]

private def capS (n : ℕ) (K T x z : ℝ) :=
  (T - √K*x/n)*√(rad n z / rad n x) + √K*z/n

private lemma capS_ray (hp : 0 < (n:ℝ)) (hx : x ∈ band n) (y : ℝ) :
    capS n K T x (raySphere n x y) = rayS n K T x y := by
  have hz : √(rad n (raySphere n x y) / rad n x) = angularZ n x y := by
    change √(rad n (raySphere n x y) / rad n x) = (√(rayZArg n x y))⁻¹
    rw [raySphere_rad hp hx,div_right_comm,div_self (rad_pos hp hx).ne',one_div,sqrt_inv]
  have he : raySphere n x y = (x+y)*angularZ n x y := by
    rw [raySphere,div_eq_mul_inv]; rfl
  rw [capS,hz,he,rayS,rayY]
  ring

private lemma cap_average (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (V : ℝ → ℝ) :
    rayAverage n x (fun y => V (raySphere n x y)) =
      (∫ z in x..√(n:ℝ), V z*f n (n-1) z) / q n (n-1) x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hr := rad_pos hp hx
  have hw : 0 < angularTailWeight n x := mul_pos (div_pos hr hp) (f_pos hp hx)
  obtain ⟨he,hi⟩ := raySphere_image hp hx
  rw [rayAverage,← mul_div_mul_left _ _ hw.ne',angular_tail_mass hn hx,
    intervalIntegral.integral_of_le hx.2.le,integral_Ioc_eq_integral_Ioo,← he,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun y _ => (raySphere_deriv hp hx y).hasDerivWithinAt) hi.injOn,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have hz : 0 < angularZ n x y := inv_pos.mpr (sqrt_pos.mpr (rayZArg_pos hp hx y))
  rw [abs_of_pos (mul_pos (div_pos hr hp) (pow_pos hz 3)),smul_eq_mul,angularTailWeight,
    mul_assoc (rad n x / n) (f n (n-1) x),mul_left_comm (f n (n-1) x),
    ← raySphere_density hp hx y]
  ring

/-- Bounds for the signed first moment of a field on a negative ray. -/
theorem negative_pair (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ band n) (hx₀ : x ≤ 0) (hfeas : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)))
    {U U' : ℝ → ℝ} {L H c d : ℝ}
    (hU : ∀ u ∈ Icc (0:ℝ) 1, U u ∈ Icc L H)
    (hdU : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt U (U' u) u)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, U' u ∈ Icc c d) (hc : c ≤ 0) (hd : 0 ≤ d) :
    rayAverage n x (fun y => √K*(x+y)*angularZ n x y * U (rayS n K T x y)) ∈
      Icc (L*√K*SignedTangent.H n x+c*K/n) (H*√K*SignedTangent.H n x+d*K/n) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hk := (zero_lt_one.trans hs.2.1).le
  have hS : Continuous (capS n K T x) := by unfold capS rad; fun_prop
  have hm : MapsTo (capS n K T x) (Icc x √(n:ℝ)) (Icc 0 1) := by
    have h : MapsTo (capS n K T x) (Ioo x √(n:ℝ)) (Icc 0 1) := by
      intro z hz
      rw [← (raySphere_image hp hx).1] at hz
      obtain ⟨y,hy,rfl⟩ := hz
      rw [capS_ray hp hx]
      exact rayS_mem hs hT (sub_pos.mp (rad_pos hp hx)) hfeas (le_of_lt hy)
    simpa only [closure_Ioo hx.2.ne,isClosed_Icc.closure_eq] using h.closure hS
  have he (z : ℝ) : capS n K T x z - capS n K T x (-z) = 2*√K*z/n := by
    simp only [capS,rad,neg_sq]
    ring
  have hr := cap_average hn hx (fun z => √K*z*U (capS n K T x z))
  have hz (y : ℝ) : raySphere n x y = (x+y)*angularZ n x y := by
    rw [raySphere,div_eq_mul_inv]; rfl
  simp only [↓capS_ray hp hx,hz,← mul_assoc] at hr
  rw [hr]
  refine ⟨signed_lower hn hk hx hx₀ hS hm he (fun u hu => (hU u hu).1)
    hdU (fun u hu => (hb u hu).1) hc,?_⟩
  have h := signed_lower (U := fun u => -U u) (U' := fun u => -U' u) (L := -H) (c := -d)
    hn hk hx hx₀ hS hm he (fun u hu => neg_le_neg (hU u hu).2)
    (fun u hu => (hdU u hu).neg) (fun u hu => neg_le_neg (hb u hu).2) (neg_nonpos.mpr hd)
  simpa only [mul_neg,neg_mul,neg_div,intervalIntegral.integral_neg,← neg_add,neg_le_neg_iff] using h

end SphericalCovering.AngularLoss.Exterior.C16.Cone
