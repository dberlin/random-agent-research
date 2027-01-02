module

public import ExteriorConeNegative
public import ExteriorConeIntegrate

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real MeasureTheory Set SignedTangent ConeTransfer

variable {s : Strip} {n : ℕ} {K T x A d : ℝ} {V H : ℝ → ℝ}

private lemma arg_lower (hn : 0 < (n:ℝ)) (x y : ℝ) :
    1-x^2/n ≤ 1+(2*x*y+y^2)/n := by
  field_simp
  linarith only [sq_nonneg (x+y)]

private lemma tilt_factor (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (hx₀ : x ≤ -2) :
    let c := √(1-x^2/n)
    let z := angularN n x / angularM n x
    1-1/(n:ℝ) ≤ c*z ∧ c*z ≤ 1 ∧ ∀ y, c*angularZ n x y ≤ 1 := by
  intro c z
  have hp : 0 < (n:ℝ) := by linarith
  have h₀ : 0 < 1-x^2/n := sub_pos.mpr ((div_lt_one hp).mpr (sub_pos.mp (rad_pos hp hx)))
  have h (y : ℝ) : c*angularZ n x y ≤ 1 := by
    rw [angularZ,← div_eq_mul_inv,div_le_one (sqrt_pos.mpr (h₀.trans_le (arg_lower hp x y)))]
    exact sqrt_le_sqrt (arg_lower hp x y)
  refine ⟨(div_le_iff₀' (sqrt_pos.mpr h₀)).mp (negative_ratio hn hx hx₀).2,?_,h⟩
  have hm := mass_pos_ray hn hx
  have hi : IntegrableOn (angularKernel n x) (Ioi 0) := Integrable.of_integral_ne_zero hm.ne'
  have hz := Diagonal.integrable hn hx continuous_fst
  rw [show z = angularN n x / angularM n x from rfl,← mul_div_assoc,div_le_one hm,
    angularN,← integral_const_mul]
  apply integral_mono_ae (hz.const_mul c) hi
  filter_upwards with y
  have hw : 0 ≤ angularKernel n x y := rpow_nonneg (h₀.trans_le (arg_lower hp x y)).le _
  exact (mul_assoc c (angularZ n x y) (angularKernel n x y)).symm.le.trans
    (mul_le_of_le_one_left hw (h y))

def tiltPenalty (A : ℝ) (V H : ℝ → ℝ) (u : ℝ) := u * min 0 (A*V u-H u)

private lemma penalty_point {a b u w c z : ℝ} (ha : 0 ≤ a) (hau : a ≤ u)
    (hw : 0 ≤ w) (hz : 0 < z) (hc : c*z ≤ 1) (hcw : c*w ≤ 1)
    (hd : |u * min 0 b| ≤ d) :
    w/z * (u*min 0 b) ≤ a*b + d - d*c*w := by
  have h₁ : u*min 0 b ≤ a*b := (mul_le_mul_of_nonpos_right hau (min_le_left _ _)).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
  have h₂ : c*w ≤ w/z := (le_div_iff₀ hz).mpr (by
    linarith only [mul_le_mul_of_nonneg_right hc hw])
  have h₃ := mul_le_mul_of_nonpos_right h₂
    (mul_nonpos_of_nonneg_of_nonpos (ha.trans hau) (min_le_left (0:ℝ) b))
  linarith only [h₁,h₃,mul_nonneg (sub_nonneg.mpr hcw) (sub_nonneg.mpr (abs_le.mp hd).1)]

/-- On the negative tail the normalized tilt costs at most `d/n` for a
nonpositive penalty. The lower bound on its mean comes from `negative_ratio`. -/
theorem tilt_lower (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ band n)
    (hx₀ : x ≤ -2) (hfeas : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)))
    (hV : Continuous V) (hH : Continuous H)
    (hd : ∀ u ∈ Icc (0:ℝ) 1, |tiltPenalty A V H u| ≤ d) :
    let S := rayS n K T x
    let z := angularN n x / angularM n x
    rayAverage n x (fun y => angularZ n x y * tiltPenalty A V H (S y)) / z - d/n ≤
      rayAverage n x (fun y => T*angularZ n x y * (A*V (S y)-H (S y))) := by
  intro S z
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hx' := sub_pos.mp (rad_pos hp hx)
  have h₀ : 0 < 1-x^2/n := sub_pos.mpr ((div_lt_one hp).mpr hx')
  have hm := mass_pos_ray hn hx
  have hd₀ := (abs_nonneg _).trans (hd 0 ⟨le_rfl,zero_le_one⟩)
  let c := √(1-x^2/n)
  let w := angularKernel n x
  let Z := angularZ n x
  let U := fun y => Z y / z * tiltPenalty A V H (S y)
  let W := fun y => T*Z y * (A*V (S y)-H (S y))
  have hi : IntegrableOn w (Ioi 0) := Integrable.of_integral_ne_zero hm.ne'
  have hiZ : IntegrableOn (fun y => Z y*w y) (Ioi 0) := Diagonal.integrable hn hx continuous_fst
  have hiU : IntegrableOn (fun y => U y*w y) (Ioi 0) := by
    simpa only [U,Z,S,w,rayS,rayY,mul_assoc] using Diagonal.integrable hn hx
      (f := fun p => p.1 / z * tiltPenalty A V H (T*p.1 + √K*p.2/n))
      (by unfold tiltPenalty; fun_prop)
  have hiW : IntegrableOn (fun y => W y*w y) (Ioi 0) := by
    simpa only [W,Z,S,w,rayS,rayY,mul_assoc] using Diagonal.integrable hn hx
      (f := fun p => T*p.1 * (A*V (T*p.1 + √K*p.2/n)-H (T*p.1 + √K*p.2/n))) (by fun_prop)
  obtain ⟨hc,hc',hcw⟩ := tilt_factor hn hx hx₀
  obtain ⟨h₁,h₂⟩ := negative_ratio hn hx hx₀
  have hz : 0 < z := zero_lt_one.trans_le (h₁.trans h₂)
  have hsum : IntegrableOn (fun y => W y*w y+d*w y) (Ioi 0) := hiW.add (hi.const_mul d)
  have htot : IntegrableOn (fun y => W y*w y+d*w y-d*c*(Z y*w y)) (Ioi 0) :=
    hsum.sub (hiZ.const_mul _)
  have h := integral_mono_ae hiU htot (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    have hw : 0 ≤ w y := rpow_nonneg (h₀.trans_le (arg_lower hp x y)).le _
    have hZ : 0 ≤ Z y := inv_nonneg.mpr (sqrt_nonneg _)
    have ha : T*Z y ≤ S y := le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (mul_nonneg (sqrt_nonneg _) hy'.le) hZ) hp.le)
    have hu : U y ≤ W y+d-d*c*Z y := penalty_point (mul_nonneg hT.1 hZ) ha hZ hz hc' (hcw y)
      (hd _ (rayS_mem hs hT hx' hfeas hy'.le))
    exact (mul_le_mul_of_nonneg_right hu hw).trans_eq (by ring))
  rw [integral_sub hsum (hiZ.const_mul _),integral_add hiW (hi.const_mul _),
    integral_const_mul,integral_const_mul] at h
  change (∫ y in Ioi (0:ℝ), U y*w y) ≤ (∫ y in Ioi (0:ℝ), W y*w y) +
    d*angularM n x - d*c*angularN n x at h
  have he : rayAverage n x (fun y => angularZ n x y * tiltPenalty A V H (S y)) / z =
      rayAverage n x U := by
    unfold rayAverage U Z
    simp only [div_mul_eq_mul_div,integral_div]
    exact div_right_comm _ _ _
  rw [he]
  change (∫ y in Ioi (0:ℝ), U y*w y) / angularM n x - d/n ≤
    (∫ y in Ioi (0:ℝ), W y*w y) / angularM n x
  have hl : 1-1/(n:ℝ) ≤ c*(angularN n x/angularM n x) := hc
  rw [← mul_div_assoc,le_div_iff₀ hm] at hl
  rw [sub_le_iff_le_add,div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
  rw [show d/(n:ℝ) = d*(1/n) by ring]
  linarith only [h,mul_le_mul_of_nonneg_left hl hd₀]

end SphericalCovering.AngularLoss.Exterior.C16.Cone
