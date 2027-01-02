module

public import AngularFamilyB
public import AngularFamilyH
public import AngularBandRays
import all AngularRootRight
import all AngularRootPositive

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands Real Set Exterior Exterior.Diagonal Exterior.C16.Cone ConeTransfer

variable {K T x : ℝ}

/-! The initial strip has a smaller minimum price than its central slice.
Keep the positive summand of the weight correction: the upper mass bound
makes it worth at least `4.75*x*M`, before the square-root factor. -/

private lemma price_right (hk : K ∈ Icc (6:ℝ) 7) (hx : x ∈ SignedTangent.band 46)
    (h : 3.5 ≤ x) : 17*x*angularM 46 x ≤ family.L K * angularG₀ 46 x := by
  have hm := mass_upper (n := 46) (by norm_num) (by linarith : 0 < x)
  rw [le_div_iff₀ (by norm_num; linarith)] at hm
  norm_num at hm
  have hh := mul_le_mul (L_bounds hk).1.le (guide_large hx h) (by norm_num)
    (by linarith only [(L_bounds hk).1])
  linarith only [hm,hh]

lemma weight_right (hk : K ∈ Icc (6:ℝ) 7) (hx : x ∈ SignedTangent.band 46)
    (h : 3.5 ≤ x) : 24*x*angularM 46 x ≤ (family.data 46 K).weight 46 K 0.75 x := by
  have hp : 0 < x := by linarith
  have hm := mass_pos_ray (n := 46) (by norm_num) hx
  have hm' := mass_upper (n := 46) (by norm_num) hp
  rw [le_div_iff₀ (by norm_num; linarith)] at hm'
  norm_num at hm'
  have hn := (div_le_one hm).mp (ratio_mem (n := 46) (by norm_num) hx hp.le).2
  have hs : √K ≤ 2.646 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hk.2]⟩
  have hk' : 0 ≤ K := by linarith only [hk.1]
  have hq : -2.25*(x*angularM 46 x) ≤ (K-1)/(1-1/((46:ℕ):ℝ))-K*x*angularN 46 x := by
    have ha := mul_le_mul_of_nonneg_left hn (mul_nonneg hk' hp.le)
    have hb := mul_le_mul_of_nonneg_right hk.2 (mul_nonneg hp.le hm.le)
    norm_num
    linarith only [ha,hb,hk.1,hm']
  let d := √K*((K-1)/(1-1/((46:ℕ):ℝ))-K*x*angularN 46 x)
  have hd : -6*(x*angularM 46 x) ≤ d := by
    unfold d
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (sqrt_nonneg K))
    linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hp.le hm.le),mul_nonneg hp.le hm.le]
  have he : -4.5*(x*angularM 46 x) ≤ min (0.55*d) (0.75*d) := by
    apply le_min <;> linarith only [hd,mul_nonneg hp.le hm.le]
  have hw := le_max_right 0 (family.L K*angularG₀ 46 x-angularM 46 x+min (0.55*d) (0.75*d))
  change _ ≤ angularM 46 x + 2 * max 0 (family.L K*angularG₀ 46 x-angularM 46 x+min (0.55*d) (0.75*d))
  linarith only [price_right hk hx h,hw,he,mul_le_mul_of_nonneg_right h hm.le,hm]

private lemma projection_right (hk : K ∈ Icc (6:ℝ) 7) (ht : T ∈ Icc (0:ℝ) 1) (h : 3.5 ≤ x) :
    rayV 46 K T x ∈ Icc (0:ℝ) (2.646*x) := by
  have hs : √K ≤ 2.646 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hk.2]⟩
  have ha := Family.axis_initial (covers hk) ht
  change √K*(x-axis 46 K T) ∈ Icc (0:ℝ) (2.646*x)
  have hp : 0 ≤ x-axis 46 K T := by linarith only [h,ha.2]
  exact ⟨mul_nonneg (sqrt_nonneg K) hp,mul_le_mul hs (sub_le_self x ha.1) hp (by norm_num)⟩

/-- Positive rays are automatically feasible on the entire strip, without
any extra tangent constraint on `T`. -/
theorem feasible_right (hk : K ∈ Icc (6:ℝ) 7) (ht : T ∈ Icc (0:ℝ) 1) (h : 3.5 ≤ x)
    {y : ℝ} (hy : 0 < y) : rayS 46 K T x y ∈ Icc (0:ℝ) 1 ∧
    rayY 46 K x y ∈ Icc (0:ℝ) 18 ∧ rayV 46 K T x * angularZ 46 x y ∈ Icc (0:ℝ) (2.646*x) := by
  have hp : 0 ≤ x := by linarith
  have hk' : 0 ≤ K := by linarith only [hk.1]
  have hr : √K ≤ x := (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hk.2]⟩).trans h
  have hs := mul_le_mul_of_nonneg_right hr hy.le
  have hz : angularZ 46 x y ∈ Icc (0:ℝ) 1 := by
    unfold angularZ
    exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))⟩
  have hv := projection_right hk ht h
  have ht₀ := ht.1
  refine ⟨?_,?_,mul_nonneg hv.1 hz.1,(mul_le_of_le_one_right hv.1 hz.2).trans hv.2⟩
  · rw [rayS,rayY,mul_div_right_comm,← add_mul,angularZ,← div_eq_mul_inv]
    refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
    apply le_trans (add_le_add_left ht.2 _)
    apply le_sqrt_of_sq_le
    rw [add_sq,div_pow,mul_pow,sq_sqrt hk']
    push_cast
    linarith only [hs,sq_nonneg y,mul_le_mul_of_nonneg_right hk.2 (sq_nonneg y)]
  rw [rayY,angularZ,← div_eq_mul_inv]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt hk',sq_sqrt (by positivity)]
  push_cast
  linarith only [sq_nonneg y,mul_nonneg hp hy.le,mul_le_mul_of_nonneg_right hk.2 (sq_nonneg y)]

/-- The same four ray constants work for every `K` in the closed initial
strip. In particular `7² ≤ (18/100)·24·12` controls the auxiliary square. -/
theorem positive (hk : K ∈ Icc (6:ℝ) 7) (hb : (family.data 46 K).Budgets 46 K)
    (ht : T ∈ Icc (0:ℝ) 1) (hx : x ∈ SignedTangent.band 46) (h : 3.5 ≤ x) :
    Nonempty ((family.data 46 K).RayBounds (covers hk) hb 0.75 T x) := by
  let p := family.data 46 K
  let φ := p.fields (covers hk) hb
  have hm := mass_pos_ray (n := 46) (by norm_num) hx
  have hp : 0 < x := by linarith
  have hf : 17*x ≤ tangentValue 46 (p.c 46) x := by
    apply le_of_mul_le_mul_left _ hm
    rw [tangent_exact (by norm_num) hx,p.scale (by norm_num),mul_comm]
    exact price_right hk hx h
  refine ⟨⟨x,12,24,2.646,7,hp,by norm_num,by norm_num,?_,weight_right hk hx h,?_,?_,
    by norm_num [Band.row],by norm_num [Band.row]⟩⟩
  · rw [DiagonalFields.rayP]
    apply le_sub_comm.mp
    apply mean_le hx (by linarith)
    intro y hy
    obtain ⟨hs,hy',hv⟩ := feasible_right hk ht h hy
    have hh := H_bounds hk hs
    have hc := C_bounds hk hs
    have hg := (abs_le.mp (φ.bg T ht)).2
    have hu := (φ.bf T ht).2
    unfold eps at hg hu ⊢
    dsimp only [φ,p] at hg hu hf
    dsimp only
    rw [sub_mul]
    have hh₀ := le_trans (by norm_num : (0:ℝ) ≤ 0.418) hh.1
    linarith only [hf,h,hu,mul_le_mul hs.2 hh.2 hh₀ zero_le_one,mul_nonneg hy'.1 hh₀,
      (mul_le_mul_of_nonneg_left hc.2 hv.1).trans (mul_le_mul_of_nonneg_right hv.2 (by norm_num)),
      mul_le_mul hg hv.2 hv.1 (by norm_num)]
  · have hv := projection_right hk ht h
    obtain ⟨hn,hn'⟩ := ratio_mem (n := 46) (by norm_num) hx hp.le
    have hn₀ := (le_div_iff₀ hm).mp hn
    rw [zero_mul] at hn₀
    rw [abs_of_nonneg (mul_nonneg hv.1 hn₀)]
    exact mul_le_mul hv.2 ((div_le_one hm).mp hn') hn₀ (by positivity)
  rw [DiagonalFields.rayJ]
  apply mean_abs hx (by positivity)
  intro y hy
  obtain ⟨hs,hy',hv⟩ := feasible_right hk ht h hy
  have hc := C_bounds hk hs
  have hb' := B_bounds hk hs
  have hj := φ.bj T ht
  unfold eps at hj
  have ha : |value p.degree p.C (rayS 46 K T x y)| ≤ 1.082 :=
    abs_le.mpr ⟨by linarith only [hc.1],hc.2⟩
  have hu := abs_le.mp (show |rayY 46 K x y * value p.degree p.C (rayS 46 K T x y)| ≤ 18*1.082 by
    rw [abs_mul,abs_of_nonneg hy'.1]; exact mul_le_mul hy'.2 ha (abs_nonneg _) (by norm_num))
  have hw := abs_le.mp (show |rayV 46 K T x * angularZ 46 x y * value p.degree p.C (rayS 46 K T x y)| ≤
      2.646*x*1.082 by
    rw [abs_mul,abs_of_nonneg hv.1]; exact mul_le_mul hv.2 ha (abs_nonneg _) (by positivity))
  dsimp only [φ,p] at hj hu hw
  dsimp only [theta]
  apply abs_le.mpr
  constructor <;> linarith only [h,hu.1,hu.2,hw.1,hw.2,hb'.1,hb'.2,abs_le.mp hj]

/-- The positive part of the divided-difference test, including the cut.
The only hypothesis on the projected point is `x² < 46`. -/
theorem positive_sound (hk : K ∈ Icc (6:ℝ) 7) (hb : (family.data 46 K).Budgets 46 K)
    (ht : T ∈ Icc (0:ℝ) 1) (hx : x^2 < 46) (h : 3.5 ≤ x) :
    let p := family.data 46 K
    0 ≤ p.D 46 K T x ∧
    K * angularN 46 x ^ 2 ≤ 500 * p.weight 46 K 0.75 x * p.D 46 K T x ∧
    p.E 46 K T x ^ 2 ≤ (18/100) * p.weight 46 K 0.75 x * p.D 46 K T x := by
  have hx' : x ∈ SignedTangent.band 46 :=
    abs_lt.mp ((lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; exact hx))
  have hne : x ≠ axis 46 K T := by linarith only [h,(Family.axis_initial (covers hk) ht).2]
  obtain ⟨b⟩ := positive hk hb ht hx' h
  exact b.sound ht hx' hne

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
