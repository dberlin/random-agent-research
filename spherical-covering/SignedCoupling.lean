module

public import SignedLoss
public import SignedScore
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! # The common-displacement coupling of spherical cap exits

We integrate the original spherical coordinate against the unnormalized
`SignedTangent` density, and use a common `U` coordinate for nonnegative
exits. All the comparisons below use the same reference center. -/
noncomputable section
namespace SphericalCovering.SignedCoupling
open MeasureTheory Real Set SignedTangent SignedLoss SignedScore

variable {n t x y u a d K : ℝ}

def E (n x : ℝ) (g : ℝ → ℝ) := (∫ z in x..√n, g z*f n (n-1) z)/q n (n-1) x

def coeff (n x z : ℝ) := z-x*√((n-z^2)/(n-x^2))
def Y (n t d x z : ℝ) := scale n t * (z-d*coeff n x z-t)
def Z (n x u : ℝ) := √(x^2 + c n x*u)
def coupled (n a x u : ℝ) := a*Z n x u + (1-a)*x*√(1-u/n)
def ref (n t a u : ℝ) := n*scale n t*(coupled n a t u-t)

def normalizer (n x : ℝ) := (c n x)^((n-1-2)/2)*c n x / (2*q n (n-1) x)

/- The numerator above is evaluated on the squared-radius scale. -/

def kernel (n u : ℝ) := (n-u)^((n-1-2)/2)
def law (n x u : ℝ) := normalizer n x * kernel n u / Z n x u
def avg (n x : ℝ) (g : ℝ → ℝ) := ∫ u in Ioo (0:ℝ) n, g u * law n x u

def center (n t a : ℝ) := avg n t (ref n t a)
def noise (n t a u : ℝ) := (ref n t a u - center n t a)/n

def cost (ν n t a x : ℝ) :=
  E n x (fun z => SignedScore.loss ν (Y n t (1-a) x z - center n t a/n))

private lemma Z_cont (n x : ℝ) : Continuous (Z n x) := by unfold Z; fun_prop
lemma ref_cont (n t a : ℝ) : Continuous (ref n t a) := by
  unfold ref coupled Z
  fun_prop
lemma noise_cont (n t a : ℝ) : Continuous (noise n t a) :=
  ((ref_cont n t a).sub continuous_const).div_const _

private lemma Z_alt (n x u : ℝ) : (x^2 + c n x*u) = u + x^2*(1-u/n) := by
  unfold c
  ring

private lemma Z_sq (hn : 0 < n) (hu : u ∈ Ioo (0:ℝ) n) (x : ℝ) :
    Z n x u ^ 2 = u + x^2*(1-u/n) := by
  have h : 0 < 1-u/n := sub_pos.mpr ((div_lt_one hn).mpr hu.2)
  rw [Z,Z_alt,sq_sqrt (by have := hu.1; positivity)]

private lemma Z_pos (hn : 0 < n) (hu : u ∈ Ioo (0:ℝ) n) (x : ℝ) : 0 < Z n x u := by
  have h : 0 < 1-u/n := sub_pos.mpr ((div_lt_one hn).mpr hu.2)
  rw [Z,Z_alt]
  have := hu.1
  positivity

private lemma Z_radius (hn : 0 < n) (hu : u ∈ Ioo (0:ℝ) n) (x : ℝ) :
    n-Z n x u ^ 2 = c n x * (n-u) := by
  rw [Z_sq hn hu]
  unfold c
  field_simp
  ring

lemma exit_eq (hn : 0 < n) (hx : x ∈ band n) (hu : u ∈ Ioo (0:ℝ) n) (t a : ℝ) :
    Y n t (1-a) x (Z n x u) = scale n t*(coupled n a x u-t) := by
  have hr := rad_pos hn hx
  unfold rad at hr
  have he : (n-Z n x u^2)/(n-x^2) = 1-u/n := by
    rw [Z_radius hn hu,c]
    field_simp
  unfold Y coeff coupled
  rw [he]
  ring

/-- At fixed `U` the coupled coordinate is increasing and 1-Lipschitz,
including the left endpoint, without differentiating the square root. -/
theorem contraction (hn : 0 < n) (hu : u ∈ Ioo (0:ℝ) n) (ha : a ∈ Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    coupled n a x u ≤ coupled n a y u ∧ coupled n a y u-coupled n a x u ≤ y-x := by
  let v := 1-u/n
  have hv : 0 ≤ v := sub_nonneg.mpr ((div_le_one hn).mpr hu.2.le)
  have hv' : v ≤ 1 := sub_le_self 1 (div_nonneg hu.1.le hn.le)
  have hz : Z n x u ≤ Z n y u := by
    rw [← sq_le_sq₀ (Z_pos hn hu x).le (Z_pos hn hu y).le,Z_sq hn hu,Z_sq hn hu]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy _) hv)
  have hz' : Z n y u ≤ Z n x u + (y-x) := by
    have h : x*v ≤ Z n x u := by
      rw [← sq_le_sq₀ (mul_nonneg hx hv) (Z_pos hn hu x).le,Z_sq hn hu,mul_pow]
      exact (mul_le_mul_of_nonneg_left (by nlinarith : v^2 ≤ v) (sq_nonneg x)).trans
        (le_add_of_nonneg_left hu.1.le)
    rw [← sq_le_sq₀ (Z_pos hn hu y).le (add_nonneg (Z_pos hn hu x).le (sub_nonneg.mpr hxy)),
      add_sq,Z_sq hn hu,Z_sq hn hu]
    change u + y^2*v ≤ u + x^2*v + _ + _
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hxy),
      mul_le_mul_of_nonneg_left hv' (sq_nonneg (y-x))]
  have hs : √v ≤ 1 := by rw [sqrt_le_iff]; exact ⟨zero_le_one,by simpa using hv'⟩
  have hd := sub_nonneg.mpr ha.2
  unfold coupled
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left hz ha.1)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hd) (sqrt_nonneg _))
  change a*Z n y u + (1-a)*y*√v - (a*Z n x u + (1-a)*x*√v) ≤ y-x
  linarith only [mul_le_mul_of_nonneg_left hz' ha.1,
    mul_le_mul_of_nonneg_left hs (mul_nonneg hd (sub_nonneg.mpr hxy))]

variable (hn : 3 < n)
include hn

/-- `U` has the stated decreasing-tilt density. The substitution only
needs a derivative on the open interval, which also handles `x = 0`. -/
theorem disintegrate (hx : x ∈ band n) (hx0 : 0 ≤ x) (g : ℝ → ℝ) :
    E n x g = avg n x (fun u => g (Z n x u)) := by
  have hp : 0 < n := by linarith
  have hc := c_pos hn hx
  let p := fun u => c n x/(2*Z n x u)
  have hd (u) (hu : u ∈ Ioo (min 0 n) (max 0 n)) : HasDerivAt (Z n x) (p u) u := by
    rw [min_eq_left hp.le,max_eq_right hp.le] at hu
    have := hu.1
    refine ((((hasDerivAt_id' u).const_mul (c n x)).const_add (x^2)).sqrt
      (by positivity)).congr_deriv ?_
    simp [p,Z]
  have hi := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := n) (g := fun z => g z * f n (n-1) z)
    (Z_cont n x).continuousOn hd (fun u hu => div_nonneg hc.le
      (mul_nonneg (by norm_num) (sqrt_nonneg _)))
  have he : Z n x n = √n := by rw [Z,c,show x^2+(1-x^2/n)*n = n by field_simp; ring]
  rw [show Z n x 0 = x by simp [Z,sqrt_sq hx0],he,intervalIntegral.integral_of_le hp.le,
    integral_Ioc_eq_integral_Ioo] at hi
  rw [E,← hi,← integral_div,avg]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  simp only [Function.comp_apply,p,law,normalizer,f,rad,kernel,Z_radius hp hu,
    mul_rpow hc.le (sub_nonneg.mpr hu.2.le)]
  ring

lemma mass (hx : x ∈ band n) (hx0 : 0 ≤ x) :
    (∫ u in Ioo (0:ℝ) n, law n x u) = 1 := by
  have h := disintegrate hn hx hx0 (fun _ => 1)
  have hq := q_pos (by linarith) (by linarith : 2 < n-1) hx
  simp only [E,avg,one_mul] at h
  exact h.symm.trans (div_self hq.ne')

lemma law_int (hx : x ∈ band n) (hx0 : 0 ≤ x) : IntegrableOn (law n x) (Ioo (0:ℝ) n) :=
  Integrable.of_integral_ne_zero (by rw [mass hn hx hx0]; norm_num)

lemma law_pos (hx : x ∈ band n) (hu : u ∈ Ioo (0:ℝ) n) : 0 < law n x u := by
  have hp : 0 < n := by linarith
  have hz := Z_pos hp hu x
  have hc := c_pos hn hx
  have hq := q_pos hp (by linarith : 2 < n-1) hx
  have hk := sub_pos.mpr hu.2
  unfold law normalizer kernel
  positivity

variable {g h : ℝ → ℝ}
lemma avg_int (hx : x ∈ band n) (hx0 : 0 ≤ x) (hg : Continuous g) :
    IntegrableOn (fun u => g u * law n x u) (Ioo (0:ℝ) n) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := n)).exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.bdd_mul (law_int hn hx hx0) hg.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hu => hM _ (Ioo_subset_Icc_self hu))

lemma avg_mono (hx : x ∈ band n) (hx0 : 0 ≤ x) (hg : Continuous g) (hh : Continuous h)
    (hs : ∀ u ∈ Ioo (0:ℝ) n, g u ≤ h u) : avg n x g ≤ avg n x h :=
  setIntegral_mono_on (avg_int hn hx hx0 hg) (avg_int hn hx hx0 hh) measurableSet_Ioo
    fun u hu => mul_le_mul_of_nonneg_right (hs u hu) (law_pos hn hx hu).le

lemma avg_const (hx : x ∈ band n) (hx0 : 0 ≤ x) (a : ℝ) : avg n x (fun _ => a) = a := by
  rw [avg,integral_const_mul,mass hn hx hx0,mul_one]

omit hn in
lemma avg_mul (n x r : ℝ) (g : ℝ → ℝ) : avg n x (fun u => r*g u) = r*avg n x g := by
  simp only [avg,mul_assoc,integral_const_mul]

lemma avg_add (hx : x ∈ band n) (hx0 : 0 ≤ x) (hg : Continuous g) (hh : Continuous h) :
    avg n x (fun u => g u + h u) = avg n x g + avg n x h := by
  simp only [avg,add_mul,integral_add (avg_int hn hx hx0 hg) (avg_int hn hx hx0 hh)]

lemma avg_sub (hx : x ∈ band n) (hx0 : 0 ≤ x) (hg : Continuous g) (hh : Continuous h) :
    avg n x (fun u => g u - h u) = avg n x g - avg n x h := by
  simp only [avg,sub_mul,integral_sub (avg_int hn hx hx0 hg) (avg_int hn hx hx0 hh)]

lemma centered_cost (ht : t ∈ band n) (ht0 : 0 < t) (hx : x ∈ band n) (hx0 : 0 ≤ x)
    (ha : a ∈ Icc (0:ℝ) 1) {ν : ℝ} (hv : 0 ≤ ν) :
    cost ν n t a x ≤ SignedScore.loss ν (shift n t x) +
      lossSlope ν (shift n t x)*avg n x (noise n t a) + avg n x (fun u => noise n t a u^2) := by
  have hp : 0 < n := by linarith
  have hs := scale_pos hn ht ht0
  have hc : Continuous (SignedScore.loss ν) := by
    unfold SignedScore.loss
    exact (continuous_id'.pow 2).div (by fun_prop) (fun u => by positivity)
  have hy : Continuous (fun u => Y n t (1-a) x (Z n x u) - center n t a/n) := by
    unfold Y coeff Z
    fun_prop
  have he := noise_cont n t a
  have hu : Continuous (fun u => lossSlope ν (shift n t x)*noise n t a u) := continuous_const.mul he
  rw [cost,disintegrate hn hx hx0]
  let s := shift n t x
  have hi : avg n x (fun u => SignedScore.loss ν s + lossSlope ν s*noise n t a u + noise n t a u^2) =
      SignedScore.loss ν s + lossSlope ν s*avg n x (noise n t a) + avg n x (fun u => noise n t a u^2) := by
    rw [avg_add hn hx hx0 (continuous_const.fun_add hu) (show Continuous (fun u => noise n t a u^2) by fun_prop),
      avg_add hn hx hx0 continuous_const hu,
      avg_mul,avg_const hn hx hx0]
  apply le_trans _ hi.le
  apply avg_mono hn hx hx0 (hc.comp hy) ((continuous_const.add hu).add (he.pow 2))
  intro u hU
  apply centered_exit hv
  dsimp
  rw [exit_eq hp hx hU]
  have hε : noise n t a u = scale n t*(coupled n a t u-t)-center n t a/n := by
    unfold noise ref
    field_simp
  have hshift : s = scale n t*(x-t) := by unfold s shift scale; ring
  rw [hε,hshift]
  rcases le_total t x with h|h
  · have h1 := contraction hp hU ha ht0.le h
    left
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h1.1 hs.le,
      mul_le_mul_of_nonneg_left h1.2 hs.le]
  have h1 := contraction hp hU ha hx0 h
  right
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h1.1 hs.le,
    mul_le_mul_of_nonneg_left h1.2 hs.le]

private lemma norm_pos (hx : x ∈ band n) : 0 < normalizer n x := by
  have hc := c_pos hn hx
  have hq := q_pos (by linarith) (by linarith : 2 < n-1) hx
  unfold normalizer
  positivity

private lemma raw_compare (hx : x ∈ band n) (hy : y ∈ band n)
    (hx0 : 0 < x) (hxy : x ≤ y) (hu : u ∈ Ioo (0:ℝ) n) :
    normalizer n x * law n y u ≤ normalizer n y * law n x u ∧
    (x*normalizer n y)*law n x u ≤ (y*normalizer n x)*law n y u := by
  have hp : 0 < n := by linarith
  have hz := Z_pos hp hu x
  have hw := Z_pos hp hu y
  have hv : 0 ≤ 1-u/n := sub_nonneg.mpr ((div_le_one hp).mpr hu.2.le)
  have hnx := norm_pos hn hx
  have hny := norm_pos hn hy
  have hk : 0 < kernel n u := rpow_pos_of_pos (sub_pos.mpr hu.2) _
  have hxy' := pow_le_pow_left₀ hx0.le hxy 2
  have hz1 : Z n x u ≤ Z n y u := by
    rw [← sq_le_sq₀ hz.le hw.le,Z_sq hp hu,Z_sq hp hu]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hxy' hv)
  have hy0 := hx0.trans_le hxy
  have hz2 : x*Z n y u ≤ y*Z n x u := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,Z_sq hp hu,Z_sq hp hu]
    linarith only [mul_le_mul_of_nonneg_right hxy' hu.1.le]
  unfold law
  constructor
  · field_simp
    exact hz1
  field_simp
  rwa [mul_comm _ y]

private lemma point_compare (hx : x ∈ band n) (hy : y ∈ band n)
    (hx0 : 0 < x) (hxy : x ≤ y) (hu : u ∈ Ioo (0:ℝ) n) :
    x * law n y u ≤ y * law n x u ∧ x * law n x u ≤ y * law n y u := by
  have hnx := norm_pos hn hx
  have hny := norm_pos hn hy
  have hy0 := hx0.trans_le hxy
  have hi {a b : ℝ} (h : ∀ z ∈ Ioo (0:ℝ) n, a*law n y z ≤ b*law n x z) : a ≤ b := by
    have he := setIntegral_mono_on (Integrable.const_mul (law_int hn hy hy0.le) a)
      (Integrable.const_mul (law_int hn hx hx0.le) b) measurableSet_Ioo h
    rwa [integral_const_mul,integral_const_mul,mass hn hx hx0.le,mass hn hy hy0.le,mul_one,mul_one] at he
  have h1 : normalizer n x ≤ normalizer n y := hi fun z hz =>
    (raw_compare hn hx hy hx0 hxy hz).1
  have h2 : x*normalizer n y ≤ y*normalizer n x := by
    have he := setIntegral_mono_on (Integrable.const_mul (law_int hn hx hx0.le) (x*normalizer n y))
      (Integrable.const_mul (law_int hn hy hy0.le) (y*normalizer n x)) measurableSet_Ioo
      (fun z hz => (raw_compare hn hx hy hx0 hxy hz).2)
    rwa [integral_const_mul,integral_const_mul,mass hn hx hx0.le,mass hn hy hy0.le,mul_one,mul_one] at he
  obtain ⟨h3,h4⟩ := raw_compare hn hx hy hx0 hxy hu
  constructor
  · apply le_of_mul_le_mul_left _ hnx
    linarith only [mul_le_mul_of_nonneg_left h3 hx0.le,
      mul_le_mul_of_nonneg_right h2 (law_pos hn hx hu).le]
  apply le_of_mul_le_mul_left _ hny
  linarith only [h4,mul_le_mul_of_nonneg_left h1 (mul_pos hy0 (law_pos hn hy hu)).le]

/-- The normalized density ratio in either direction never exceeds
`max (x/t) (t/x)`. -/
theorem ratio (ht : t ∈ band n) (ht0 : 0 < t) (hx : x ∈ band n) (hx0 : 0 < x)
    (hu : u ∈ Ioo (0:ℝ) n) :
    law n x u ≤ max (x/t) (t/x)*law n t u := by
  rcases le_total t x with h|h
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (law_pos hn ht hu).le)
    rw [div_mul_eq_mul_div,le_div_iff₀ ht0,mul_comm]
    exact (point_compare hn ht hx ht0 h hu).1
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (law_pos hn ht hu).le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hx0,mul_comm]
  exact (point_compare hn hx ht hx0 h hu).2

private lemma ratio_gap (ht : t ∈ band n) (ht0 : 0 < t) (hx : x ∈ band n)
    {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1) (hxk : k*t ≤ x) (hu : u ∈ Ioo (0:ℝ) n) :
    |law n x u-law n t u| ≤ |x-t|/(k*t)*law n t u := by
  have hx0 := (mul_pos hk ht0).trans_le hxk
  have hr := ratio hn ht ht0 hx hx0 hu
  have hr' := ratio hn hx hx0 ht ht0 hu
  rw [max_comm] at hr'
  have he : max (x/t) (t/x) ≤ 1+|x-t|/(k*t) := by
    rw [max_le_iff]
    have h1 := div_le_div_of_nonneg_left (abs_nonneg (x-t)) (mul_pos hk ht0) hxk
    have h2 := div_le_div_of_nonneg_left (abs_nonneg (x-t)) (mul_pos hk ht0)
      (mul_le_of_le_one_left ht0.le hk')
    constructor
    · apply le_trans _ (add_le_add le_rfl h2)
      rw [← sub_le_iff_le_add',div_sub_one ht0.ne']
      exact div_le_div_of_nonneg_right (le_abs_self _) ht0.le
    apply le_trans _ (add_le_add le_rfl h1)
    rw [← sub_le_iff_le_add',div_sub_one hx0.ne',abs_sub_comm]
    exact div_le_div_of_nonneg_right (le_abs_self _) hx0.le
  have hp := (law_pos hn ht hu).le
  rw [abs_le]
  constructor
  · rcases le_total (law n x u) (law n t u) with h|h
    · have hd : 0 ≤ |x-t|/(k*t) := by positivity
      linarith only [hr',mul_le_mul_of_nonneg_right he (law_pos hn hx hu).le,
        mul_le_mul_of_nonneg_left h hd]
    exact (neg_nonpos.mpr (by positivity)).trans (sub_nonneg.mpr h)
  linarith only [hr,mul_le_mul_of_nonneg_right he hp]

lemma avg_abs (hx : x ∈ band n) (hx0 : 0 ≤ x) (hg : Continuous g) :
    |avg n x g| ≤ avg n x (fun u => |g u|) := by
  rw [abs_le]
  have h1 := avg_mono hn hx hx0 (continuous_const.fun_mul hg) hg.abs
    (fun u _ => show -1*g u ≤ |g u| by rw [neg_one_mul]; exact neg_le_abs _)
  rw [avg_mul,neg_one_mul] at h1
  exact ⟨neg_le.mp h1,avg_mono hn hx hx0 hg hg.abs fun u _ => le_abs_self _⟩

lemma avg_sq (hx : x ∈ band n) (hx0 : 0 ≤ x) (hg : Continuous g) :
    avg n x g ^ 2 ≤ avg n x (fun u => g u ^ 2) := by
  let m := avg n x g
  have h := avg_mono hn hx hx0 (show Continuous (fun u => 2*m*g u-m^2) by fun_prop)
    (show Continuous (fun u => g u ^ 2) by fun_prop) (fun u _ => by nlinarith [sq_nonneg (g u-m)])
  rw [avg_sub hn hx hx0 (continuous_const.fun_mul hg) continuous_const,avg_mul,avg_const hn hx hx0] at h
  unfold m at h
  linarith only [h]

lemma mean_gap (ht : t ∈ band n) (ht0 : 0 < t) (hx : x ∈ band n)
    {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1) (hxk : k*t ≤ x) (hg : Continuous g) :
    |avg n x g-avg n t g| ≤ |x-t|/(k*t)*avg n t (fun u => |g u|) := by
  have hx0 := (mul_pos hk ht0).trans_le hxk
  have hi := avg_int hn hx hx0.le hg
  have hj := avg_int hn ht ht0.le hg
  unfold avg
  rw [← integral_sub hi hj,← integral_const_mul]
  apply le_trans (abs_integral_le_integral_abs)
  apply setIntegral_mono_on (Integrable.abs (Integrable.sub hi hj))
    (Integrable.const_mul (avg_int hn ht ht0.le hg.abs) _) measurableSet_Ioo
  intro u hu
  simp only [Pi.sub_apply,← mul_sub,abs_mul]
  rw [mul_left_comm (|x-t|/(k*t))]
  exact mul_le_mul_of_nonneg_left (ratio_gap hn ht ht0 hx hk hk' hxk hu) (abs_nonneg _)

/-! ## Rationalized reference and uniform positive bound -/

def j (n t u : ℝ) := 1/(1+√(1+c n t/t^2*u))
def v (n u : ℝ) := 1/(1+√(1-u/n))
def D₂ (n t θ u : ℝ) :=
  (1-θ/n)*(c n t*j n t u+(1-c n t)*v n u)*v n u

omit hn in
private lemma sqrt_shift {y : ℝ} (hy : 0 ≤ 1+y) :
    √(1+y) = 1+y*(1/(1+√(1+y))) := by
  field_simp
  linarith only [sq_sqrt hy]

private lemma j_diff (ht : t ∈ band n) (ht0 : 0 < t) (hu : u ∈ Ioo (0:ℝ) n) :
    Z n t u - t = c n t/t*u*j n t u := by
  have hp : 0 < n := by linarith
  have hc := c_pos hn ht
  have h0 := hu.1
  have he : t*√(1+c n t/t^2*u) = Z n t u := by
    rw [← sq_eq_sq₀ (by positivity) (Z_pos hp hu t).le,mul_pow,sq_sqrt (by positivity),
      Z,sq_sqrt (by positivity)]
    field_simp
  have hj : √(1+c n t/t^2*u) = 1+c n t/t^2*u*j n t u := sqrt_shift (by positivity)
  rw [← he,hj]
  field_simp
  ring

lemma ref_eq (ht : t ∈ band n) (ht0 : 0 < t) (hu : u ∈ Ioo (0:ℝ) n)
    {θ : ℝ} (hθ : n*a = t^2 + θ*c n t) :
    ref n t a u = j n t u*u*(θ-D₂ n t θ u*u) := by
  have hp : 0 < n := by linarith
  have hc := c_pos hn ht
  have h0 := hu.1
  have hm : 0 < 1-u/n := sub_pos.mpr ((div_lt_one hp).mpr hu.2)
  have hv : √(1-u/n) = 1-u/n*v n u := by
    simpa only [v,← sub_eq_add_neg,neg_mul] using
      (sqrt_shift (y := -(u/n)) (by rw [← sub_eq_add_neg]; exact hm.le))
  have hj : √(1+c n t/t^2*u) = 1+c n t/t^2*u*j n t u := sqrt_shift (by positivity)
  have hdiff : j n t u-v n u =
      -(c n t/t^2*u*j n t u+u/n*v n u)*j n t u*v n u := by
    rw [show -(c n t/t^2*u*j n t u+u/n*v n u) = √(1-u/n)-√(1+c n t/t^2*u) by
      linarith only [hv,hj]]
    unfold j v
    field_simp
    ring
  have ha : (1-a)/c n t = 1-θ/n := by
    have h := hθ
    unfold c at h ⊢
    have hr := rad_pos hp ht
    unfold rad at hr
    field_simp at h ⊢
    linarith
  have hd : n*a = θ+(1-θ/n)*t^2 := by rw [hθ,c]; ring
  have h1 : ref n t a u = n*a*u*j n t u - (1-a)/c n t * t^2*u*v n u := by
    rw [ref,coupled,sub_eq_iff_eq_add.mp (j_diff hn ht ht0 hu),hv,scale]
    field_simp
    ring
  rw [h1,ha,hd]
  have h2 : (1-θ/n)*t^2*u*(j n t u-v n u) = -j n t u*u*D₂ n t θ u*u := by
    rw [hdiff,D₂,show 1-c n t = t^2/n by unfold c; ring]
    field_simp
  linarith only [h2]

lemma D₂_bounds (ht : t ∈ band n) (hu : u ∈ Ioo (0:ℝ) n) {θ : ℝ}
    (hθ : θ ∈ Icc (0:ℝ) 2) :
    (1-2/n)*j n t u/2 ≤ D₂ n t θ u ∧ D₂ n t θ u ≤ v n u^2 := by
  have hp : 0 < n := by linarith
  have hc := c_pos hn ht
  have hc1 : 0 ≤ 1-c n t := by unfold c; simp; positivity
  have hv : 1/2 ≤ v n u := by
    unfold v
    apply one_div_le_one_div_of_le (by positivity)
    have h : √(1-u/n) ≤ 1 := by
      rw [sqrt_le_iff]
      exact ⟨zero_le_one,by simpa using sub_le_self (1:ℝ) (div_nonneg hu.1.le hp.le)⟩
    linarith
  have hj : j n t u ≤ 1/2 := by
    unfold j
    apply one_div_le_one_div_of_le (by norm_num)
    have h := sqrt_le_sqrt (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg hc.le (sq_nonneg t)) hu.1.le) : (1:ℝ) ≤ 1+c n t/t^2*u)
    rw [sqrt_one] at h
    linarith
  have hjv := hj.trans hv
  have hj0 : 0 ≤ j n t u := by unfold j; positivity
  have hv0 := hj0.trans hjv
  have h1 : j n t u ≤ c n t*j n t u+(1-c n t)*v n u := by
    linarith only [mul_le_mul_of_nonneg_left hjv hc1]
  have h2 : c n t*j n t u+(1-c n t)*v n u ≤ v n u := by
    linarith only [mul_le_mul_of_nonneg_left hjv hc.le]
  have hh : 0 ≤ 1-2/n := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have hh' : 1-2/n ≤ 1-θ/n := sub_le_sub_left (div_le_div_of_nonneg_right hθ.2 hp.le) _
  unfold D₂
  constructor
  · rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul hh' h1 hj0 (hh.trans hh')) hv (by norm_num)
      (mul_nonneg (hh.trans hh') (hj0.trans h1))
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (hj0.trans h1)
    (sub_le_self _ (div_nonneg hθ.1 hp.le))).trans h2) hv0

lemma ref_upper (ht : t ∈ band n) (ht0 : 0 < t) (hu : u ∈ Ioo (0:ℝ) n)
    {θ : ℝ} (he : n*a = t^2 + θ*c n t) (hθ : θ ∈ Icc (0:ℝ) 2) :
    ref n t a u ≤ θ^2/(2*(1-2/n)) := by
  have hp : 0 < n := by linarith
  have hd : 0 < 1-2/n := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have hj : 0 ≤ j n t u := by unfold j; positivity
  have h0 := hu.1
  have h := (D₂_bounds hn ht hu hθ).1
  rw [ref_eq hn ht ht0 hu he,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 2*(1-2/n)*j n t u*u^2),sq_nonneg (θ-(1-2/n)*j n t u*u)]

/-! ## From the uncentered scalar certificates to the noise moments -/

variable {V r k β B : ℝ}

/-- `r = 0` for the large range; `r = 1` for the finite boxes. The
certificate is an integral only in `U`, with explicit normalized density. -/
def Moment (n t a r V x : ℝ) :=
  avg n x (fun u => (ref n t a u-r)^2) ≤ V

private lemma mean_bound (hx : x ∈ band n) (hx0 : 0 ≤ x) (hg : Continuous g)
    (hv : avg n x (fun u => g u^2) ≤ V) :
    avg n x (fun u => |g u|) ≤ √V := by
  have h := avg_sq hn hx hx0 hg.abs
  simp only [sq_abs] at h
  have he := sqrt_le_sqrt (h.trans hv)
  rw [sqrt_sq_eq_abs] at he
  exact (le_abs_self _).trans he

private lemma mean_deviation (hx : x ∈ band n) (hx0 : 0 ≤ x)
    (hv : Moment n t a r V x) : |avg n x (ref n t a)-r| ≤ √V := by
  have he := (ref_cont n t a).fun_sub (continuous_const (y := r))
  have h := (avg_abs hn hx hx0 he).trans (mean_bound hn hx hx0 he hv)
  rwa [avg_sub hn hx hx0 (ref_cont n t a) continuous_const,avg_const hn hx hx0] at h

private lemma center_variance (ht : t ∈ band n) (ht0 : 0 < t)
    (hv : Moment n t a r V t) :
    avg n t (fun u => (ref n t a u-center n t a)^2) ≤ V := by
  have hg := ref_cont n t a
  let m := center n t a
  have he : avg n t (fun u => (ref n t a u-r)^2) =
      avg n t (fun u => (ref n t a u-m)^2) + (m-r)^2 := by
    have hf : (fun u => (ref n t a u-r)^2) = fun u =>
        (ref n t a u-m)^2 + 2*(m-r)*ref n t a u + (r^2-m^2) := by funext; ring
    rw [hf,avg_add hn ht ht0.le (by fun_prop) continuous_const,
      avg_add hn ht ht0.le (by fun_prop) (continuous_const.fun_mul hg),avg_mul,avg_const hn ht ht0.le]
    unfold m center
    ring
  unfold Moment at hv
  rw [he] at hv
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hv

private lemma coarse_variance (ht : t ∈ band n) (ht0 : 0 < t) (hx : x ∈ band n)
    (hx0 : 0 ≤ x) (hvt : Moment n t a r V t) (hv : Moment n t a r V x) :
    avg n x (fun u => (ref n t a u-center n t a)^2) ≤ 4*V := by
  have hg := ref_cont n t a
  have hm := avg_sq hn ht ht0.le (hg.fun_sub (continuous_const (y := r)))
  rw [avg_sub hn ht ht0.le hg continuous_const,avg_const hn ht ht0.le] at hm
  have hmr : (center n t a-r)^2 ≤ V := hm.trans hvt
  have hi : avg n x (fun u => (ref n t a u-center n t a)^2) ≤
      avg n x (fun u => 2*(ref n t a u-r)^2+2*(center n t a-r)^2) := by
    apply avg_mono hn hx hx0 (by fun_prop) (by fun_prop)
    intro u _
    linarith only [sq_nonneg (ref n t a u+center n t a-2*r)]
  rw [avg_add hn hx hx0 (by fun_prop) continuous_const,avg_mul,avg_const hn hx hx0] at hi
  unfold Moment at hv
  linarith only [hi,hmr,hv]

private lemma near_variance (ht : t ∈ band n) (ht0 : 0 < t) (hx : x ∈ band n)
    (hx0 : 0 < x) (hk : 0 < k) (h1 : k*t ≤ x) (h2 : k*x ≤ t)
    (hvt : Moment n t a r V t) :
    avg n x (fun u => (ref n t a u-center n t a)^2) ≤ V/k := by
  have hg : Continuous (fun u => (ref n t a u-center n t a)^2) := by
    have := ref_cont n t a
    fun_prop
  have hi := avg_int hn hx hx0.le hg
  have hj := avg_int hn ht ht0.le hg
  apply le_trans _ (div_le_div_of_nonneg_right (center_variance hn ht ht0 hvt) hk.le)
  unfold avg
  rw [← integral_div]
  apply setIntegral_mono_on hi (Integrable.div_const hj k) measurableSet_Ioo
  intro u hu
  have he : max (x/t) (t/x) ≤ 1/k := by
    rw [max_le_iff,div_le_div_iff₀ ht0 hk,div_le_div_iff₀ hx0 hk]
    constructor <;> linarith
  have h := (ratio hn ht ht0 hx hx0 hu).trans
    (mul_le_mul_of_nonneg_right he (law_pos hn ht hu).le)
  rw [one_div,← div_eq_inv_mul] at h
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

omit hn in
private lemma noise_sq (n t a x : ℝ) : avg n x (fun u => noise n t a u^2) =
    avg n x (fun u => (ref n t a u-center n t a)^2)/n^2 := by
  simp only [noise,div_pow,avg,div_mul_eq_mul_div,integral_div]

variable (p : Band)

private lemma shift_size (ht : t ∈ band n) (ht0 : 0 < t) (ht₂ : p.t₂ ≤ t^2) (x : ℝ) :
    p.t₂ * |x-t| / t ≤ |shift n t x| := by
  have hp : 0 < n := by linarith
  have hc := c_pos hn ht
  rw [shift,abs_div,abs_mul,abs_of_pos ht0,abs_of_pos hc]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht₂ (abs_nonneg _)) ht0.le)
  rw [show t^2*|x-t|/t = t*|x-t| by field_simp]
  exact le_div_self (by positivity) hc (sub_le_self _ (div_nonneg (sq_nonneg _) hp.le))

theorem variance_split (ht : t ∈ band n) (ht0 : 0 < t) (hx : x ∈ band n) (hx0 : 0 ≤ x)
    (ht₂ : p.t₂ ≤ t^2) (hr : 1/n ≤ p.r) (hβ' : β < 1)
    (hV : 0 ≤ V) (hvt : Moment n t a r V t) (hv : Moment n t a r V x) :
    avg n x (fun u => noise n t a u^2) ≤ V/(1-β)*p.r^2 ∨
      (β*p.t₂ ≤ |shift n t x| ∧ avg n x (fun u => noise n t a u^2) ≤ 4*V*p.r^2) := by
  have hp : 0 < n := by linarith
  have hk := sub_pos.mpr hβ'
  have hr2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1/n) hr 2
  have he (B : ℝ) (hB : 0 ≤ B) (h : avg n x (fun u => (ref n t a u-center n t a)^2) ≤ B) :
      avg n x (fun u => noise n t a u^2) ≤ B*p.r^2 := by
    rw [noise_sq]
    apply (div_le_div_of_nonneg_right h (sq_nonneg n)).trans
    simpa only [div_pow,one_pow,← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hr2 hB
  by_cases h : β*p.t₂ ≤ |shift n t x|
  · exact Or.inr ⟨h,he _ (by positivity) (coarse_variance hn ht ht0 hx hx0 hvt hv)⟩
  have hd := (shift_size hn p ht ht0 ht₂ x).trans_lt (lt_of_not_ge h)
  rw [div_lt_iff₀ ht0] at hd
  have he' : |x-t| < β*t := lt_of_mul_lt_mul_left (by linarith only [hd]) p.t₂_pos.le
  obtain ⟨hl,hu⟩ := abs_lt.mp he'
  have h1 : (1-β)*t ≤ x := by linarith
  have h2 : (1-β)*x ≤ t := by
    linarith only [mul_lt_mul_of_pos_left hu hk,mul_nonneg (sq_nonneg β) ht0.le]
  exact Or.inl (he _ (by positivity) (near_variance hn ht ht0 hx ((mul_pos hk ht0).trans_le h1)
    hk h1 h2 hvt))

theorem mean_noise (ht : t ∈ band n) (ht0 : 0 < t) (hx : x ∈ band n) (hx0 : 0 ≤ x)
    (ht₂ : p.t₂ ≤ t^2) (hr : 1/n ≤ p.r) (hk : 0 < k) (hk' : k ≤ 1)
    (hB : 0 ≤ B) (hV : √V ≤ B*k) (hvt : Moment n t a r V t)
    (hfar : x < k*t → |avg n x (ref n t a)-center n t a| ≤ B*(1-k)) :
    |avg n x (noise n t a)| ≤ B*p.r/p.t₂*|shift n t x| := by
  have hp : 0 < n := by linarith
  have hg := ref_cont n t a
  have hm : |avg n x (ref n t a)-center n t a| ≤ B*(|x-t|/t) := by
    by_cases h : k*t ≤ x
    · have he := hg.fun_sub (continuous_const (y := r))
      have hgap := mean_gap hn ht ht0 hx hk hk' h he
      have hi := (mean_bound hn ht ht0.le he hvt).trans hV
      rw [avg_sub hn hx hx0 hg continuous_const,avg_const hn hx hx0,
        avg_sub hn ht ht0.le hg continuous_const,avg_const hn ht ht0.le,sub_sub_sub_cancel_right] at hgap
      apply hgap.trans
      apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ |x-t|/(k*t))).trans
      field_simp
      exact le_rfl
    apply (hfar (lt_of_not_ge h)).trans
    apply mul_le_mul_of_nonneg_left _ hB
    rw [le_div_iff₀ ht0]
    linarith only [neg_le_abs (x-t),lt_of_not_ge h]
  have he : avg n x (noise n t a) = (avg n x (ref n t a)-center n t a)/n := by
    rw [← avg_const hn hx hx0 (center n t a),← avg_sub hn hx hx0 hg continuous_const]
    simp only [noise,avg,div_mul_eq_mul_div,integral_div]
  rw [he,abs_div,abs_of_pos hp]
  have hs : |x-t|/t ≤ |shift n t x|/p.t₂ := by
    rw [le_div_iff₀ p.t₂_pos,mul_comm,← mul_div_assoc]
    exact shift_size hn p ht ht0 ht₂ x
  apply (div_le_div_of_nonneg_right hm hp.le).trans
  rw [div_eq_mul_one_div]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hs hB) hr (by positivity)
    (by have := p.t₂_pos; positivity)).trans
  exact le_of_eq (by ring)

/-! ## Fixed center and the two conditional bounds -/

lemma mean_Y (hx : x ∈ band n) (t d : ℝ) :
    E n x (Y n t d x) = scale n t*(H n x-d*L n x-t) := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  have hf := f_cont n hm
  have hg : Continuous (fun z => coeff n x z*f n (n-1) z) := by unfold coeff; fun_prop
  have h1 : (∫ z in x..√n, coeff n x z*f n (n-1) z) = I n x := I_integral hn hx
  have hq := q_pos hp hm hx
  unfold E Y
  simp only [sub_mul,mul_assoc]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (((continuous_id'.fun_mul hf).fun_sub (continuous_const.fun_mul hg)).intervalIntegrable _ _)
    ((continuous_const.fun_mul hf).intervalIntegrable _ _),intervalIntegral.integral_sub
    ((continuous_id'.fun_mul hf).intervalIntegrable _ _)
    ((continuous_const.fun_mul hg).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,h1,J_integral hp hm hx]
  change scale n t*(J n (n-1) x-d*I n x-t*q n (n-1) x)/q n (n-1) x = _
  unfold H L
  field_simp

theorem center_eq (ht : t ∈ band n) (ht0 : 0 < t) (a : ℝ) :
    center n t a = n*scale n t*(H n t-(1-a)*L n t-t) := by
  have hp : 0 < n := by linarith
  have he := mean_Y hn ht t (1-a)
  rw [disintegrate hn ht ht0.le] at he
  rw [center,mul_assoc,← he,← avg_mul,avg,avg]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [exit_eq hp ht hu,ref]
  ring

lemma center_nonneg (ht : t ∈ band n) (ht0 : 0 < t)
    (hr : H n t = K*L n t) (ha : a = (K-1)/(n-1)) : 0 ≤ center n t a := by
  have hp : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have hL := L_pos hn ht
  have hs := scale_pos hn ht ht0
  have he := root_eq hn ht hr
  have ht' := mul_le_mul_of_nonneg_right (tilted_order hn ht) ht0.le
  rw [hr] at ht'
  have h0 : t ≤ n*(K-1)/(n-1)*L n t := by rw [← he]; linarith only [ht']
  rw [center_eq hn ht ht0,hr,ha]
  apply mul_nonneg (mul_pos hp hs).le
  field_simp at h0 ⊢
  linarith only [h0]

/-- Scalar data shared by the two cases. -/
structure Data (p : Band) (n t K a : ℝ) : Prop where
  dim : 322 ≤ n
  threshold : t ∈ band n
  t0 : 0.795 ≤ t
  t₂ : p.t₂ ≤ t^2
  rho : 1/n ≤ p.r
  root : H n t = K*L n t
  param : a = (K-1)/(n-1)
  range : a ∈ Icc (0:ℝ) 1
  gamma : 1 ≤ p.γ
  angle : p.γ ≤ 2/theta n K t
  nu : p.ν ≤ 2
  D₁ : 1+D1 n t ≤ p.ν

omit hn
variable {p}

namespace Data
variable (w : Data p n t K a)
include w

lemma dim_pos : 3 < n := by linarith [w.dim]
lemma t_pos : 0 < t := by linarith [w.t0]

lemma angle_id : n*a = t^2 + theta n K t*c n t := by
  rw [w.param,theta,div_mul_cancel₀ _ (c_pos w.dim_pos w.threshold).ne']
  ring

lemma angle_range : theta n K t ∈ Icc (0:ℝ) 2 := by
  have ht : 0 < theta n K t := by
    by_contra! h
    exact (p.hγ.trans_le w.angle).not_ge (div_nonpos_of_nonneg_of_nonpos (by norm_num) h)
  exact ⟨ht.le,by simpa using (le_div_iff₀ ht).mp (w.gamma.trans w.angle)⟩

lemma mean_upper (hx : x ∈ band n) (hx0 : 0 ≤ x) :
    avg n x (ref n t a) ≤ 2.02 := by
  have hn := w.dim_pos
  have hp : 0 < n := by linarith
  have he : 0 < 1-2/n := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  apply le_trans _ (avg_const hn hx hx0 2.02).le
  apply avg_mono hn hx hx0 (ref_cont _ _ _) continuous_const
  intro u hu
  apply (ref_upper hn w.threshold w.t_pos hu w.angle_id w.angle_range).trans
  rw [div_le_iff₀ (by positivity)]
  have h := pow_le_pow_left₀ w.angle_range.1 w.angle_range.2 2
  have h2 : 2/n ≤ 2/322 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) w.dim
  linarith only [h,h2]

lemma positive_loss (hx : x ∈ band n) (hx0 : 0 ≤ x) :
    p.α^2*p.γ*SignedScore.loss p.ν (shift n t x) ≤ b n t x := by
  have hp : 0 < n := by linarith [w.dim]
  have ha : p.α ≤ alpha n := by
    unfold Band.α alpha
    rw [sub_div,div_self hp.ne']
    exact sub_le_sub_left w.rho _
  apply le_trans _ (SignedLoss.positive w.dim w.threshold w.t0 w.root w.gamma w.angle
    p.hν w.D₁ w.nu hx hx0)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ p.α_pos.le ha 2) p.hγ.le) (loss_nonneg p.hν _)

theorem finite_pos (hx : x ∈ band n) (hx0 : 0 ≤ x)
    (hr : p.r ≤ 1/200) (ht : 4.49 ≤ p.t₂)
    (hvt : Moment n t a 1 1.95 t) (hv : Moment n t a 1 1.95 x) :
    cost p.ν n t a x ≤ p.Z 11 2.3 (b n t x) := by
  have hn := w.dim_pos
  refine p.centered_finite (w.positive_loss hx hx0) ?_ (p.finite_variance w.nu hr ht ?_)
    (centered_cost hn w.threshold w.t_pos hx hx0 w.range p.hν)
  · apply mean_noise hn p w.threshold w.t_pos hx hx0 w.t₂ w.rho
      (by norm_num : (0:ℝ) < 1/3) (by norm_num) (by norm_num) (by rw [sqrt_le_iff]; norm_num) hvt
    intro _
    have h1 := mean_deviation hn w.threshold w.t_pos.le hvt
    have h2 := mean_deviation hn hx hx0 hv
    have he : √(1.95:ℝ) ≤ 1.4 := by rw [sqrt_le_iff]; norm_num
    rw [abs_le] at h1 h2 ⊢
    unfold center
    constructor <;> linarith
  have h := variance_split hn p w.threshold w.t_pos hx hx0 w.t₂ w.rho
    (by norm_num : (0.15:ℝ) < 1) (by norm_num) hvt hv
  norm_num at h ⊢
  exact h

theorem large_pos (hx : x ∈ band n) (hx0 : 0 ≤ x)
    (hr : p.r ≤ 1/400) (ht : 1.88^2 ≤ p.t₂)
    (hvt : Moment n t a 0 4.8 t) (hv : Moment n t a 0 4.8 x)
    (hm : -0.41 ≤ avg n x (ref n t a)) :
    cost p.ν n t a x ≤ p.Z 16 5.6 (b n t x) := by
  have hn := w.dim_pos
  refine p.centered_large (w.positive_loss hx hx0) ?_ (p.large_variance w.nu hr ht ?_)
    (centered_cost hn w.threshold w.t_pos hx hx0 w.range p.hν)
  · apply mean_noise hn p w.threshold w.t_pos hx hx0 w.t₂ w.rho
      (by norm_num : (0:ℝ) < 0.4) (by norm_num) (by norm_num) (by rw [sqrt_le_iff]; norm_num) hvt
    intro _
    have hc := center_nonneg hn w.threshold w.t_pos w.root w.param
    have h1 : center n t a ≤ 2.02 := w.mean_upper w.threshold w.t_pos.le
    have h2 := w.mean_upper hx hx0
    rw [abs_le]
    constructor <;> linarith
  have h := variance_split hn p w.threshold w.t_pos hx hx0 w.t₂ w.rho
    (by norm_num : (0.1:ℝ) < 1) (by norm_num) hvt hv
  norm_num at h ⊢
  exact h

/-! ## Negative thresholds -/

lemma a_bound : a*√n ≤ t := by
  have hn := w.dim_pos
  have hp : 0 < n := by linarith
  have ht := w.t_pos
  have hc := c_pos hn w.threshold
  have hs : 10 ≤ √n := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith [w.dim])
  have hs' : 0 < √n := by linarith
  have h1 : 4 ≤ t*√n := by nlinarith [w.t0]
  have h2 : 1+t/√n ≤ 2 := by linarith [(div_le_one hs').mpr w.threshold.2.le]
  have he : t*(√n-t)*(1+t/√n) = c n t * (t*√n) := by
    unfold c
    field_simp
    linarith only [congrArg (fun z => t^2*z) (sq_sqrt hp.le)]
  have h3 : 2*c n t ≤ t*(√n-t) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+t/√n)
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h2 hc.le,mul_le_mul_of_nonneg_left h1 hc.le]
  apply le_of_mul_le_mul_right _ hs'
  rw [mul_assoc,← sq,sq_sqrt hp.le,mul_comm a,w.angle_id]
  linarith only [h3,mul_le_mul_of_nonneg_right w.angle_range.2 hc.le]

lemma nonpos_Y (hx0 : x ≤ 0) {z : ℝ} (hz : z ≤ √n) : Y n t (1-a) x z ≤ 0 := by
  have ha := w.range
  apply mul_nonpos_of_nonneg_of_nonpos (scale_pos w.dim_pos w.threshold w.t_pos).le
  unfold coeff
  linarith only [(mul_le_mul_of_nonneg_left hz ha.1).trans w.a_bound,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2)
      (mul_nonpos_of_nonpos_of_nonneg hx0 (sqrt_nonneg ((n-z^2)/(n-x^2))))]

private lemma pointwise_negative (hx : x ∈ band n) (hx0 : x ≤ 0) :
    p.ν * cost p.ν n t a x ≤ center n t a/n - scale n t*(H n x-(1-a)*L n x-t) := by
  have hn := w.dim_pos
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  have hq := q_pos hp hm hx
  have hc := center_nonneg hn w.threshold w.t_pos w.root w.param
  have hf := f_cont n hm
  have hy : Continuous (Y n t (1-a) x) := by unfold Y coeff; fun_prop
  have hv := p.hν
  let g := fun z => SignedScore.loss p.ν (Y n t (1-a) x z-center n t a/n)
  have hg : Continuous g := by
    unfold g SignedScore.loss
    exact ((hy.fun_sub continuous_const).pow 2).div (by fun_prop) (fun z => by positivity)
  rw [← mean_Y hn hx t (1-a)]
  change p.ν * E n x g ≤ center n t a/n - E n x (Y n t (1-a) x)
  rw [E,E,← mul_div_assoc,← intervalIntegral.integral_const_mul,sub_div' hq.ne']
  apply div_le_div_of_nonneg_right _ hq.le
  rw [q,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((continuous_const.fun_mul hf).intervalIntegrable _ _)
      ((hy.fun_mul hf).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on hx.2.le
    ((continuous_const.fun_mul (hg.fun_mul hf)).intervalIntegrable _ _)
    (((continuous_const.fun_mul hf).fun_sub (hy.fun_mul hf)).intervalIntegrable _ _)
  intro z hz
  have hrad : 0 ≤ rad n z := by
    have hh : |z| ≤ √n := abs_le.mpr ⟨hx.1.le.trans hz.1,hz.2⟩
    have h := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,sq_sqrt hp.le] at h
    exact sub_nonneg.mpr h
  have hneg : Y n t (1-a) x z-center n t a/n ≤ 0 :=
    sub_nonpos.mpr ((w.nonpos_Y hx0 hz.2).trans (div_nonneg hc hp.le))
  have hphi : p.ν*g z ≤ center n t a/n-Y n t (1-a) x z := by
    unfold g SignedScore.loss
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),abs_of_nonpos hneg]
    linarith only [hneg]
  rw [← mul_assoc,← sub_mul]
  exact mul_le_mul_of_nonneg_right hphi (rpow_nonneg hrad _)

private lemma negative_order (hx : x ∈ band n) (hx0 : x ≤ 0) :
    H n x ≤ L n x ∧ 0.795 ≤ L n x := by
  have hn := w.dim_pos
  have hp : 0 < n := by linarith
  have h0 : (0:ℝ) ∈ band n := ⟨neg_neg_of_pos (sqrt_pos_of_pos hp),sqrt_pos_of_pos hp⟩
  have h := order hn hx h0 hx0
  have he : L n 0 = H n 0 := by simp [L_formula]
  have h1 := tilted_order hn h0
  have h2 := mul_le_mul_of_nonneg_left (tilted_zero w.dim) (H_pos hn h0).le
  have h3 : 0.795 ≤ H n 0 := by
    have hi := h1.trans h2
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num),one_mul] at hi
    exact hi
  exact ⟨h.2.1.trans (he.symm.le.trans h.2.2),h3.trans (he.symm.le.trans h.2.2)⟩

omit w in
/-- The two scalar endpoint tests for the negative branch. The variable
`m` is any certified lower bound on `(K-1)/θ`. -/
def NegativeGate (p : Band) (n t K : ℝ) : Prop :=
  0 < p.ν ∧ ∃ m : ℝ, 1 < K ∧ m ≤ (K-1)/theta n K t ∧
    p.ν/p.γ + 2.02*p.r ≤ scale n t *
      (0.795*min (p.ν/p.γ*m*K/(K-1)-1) (p.ν/p.γ*m)-t)

theorem negative (gate : NegativeGate p n t K) (hx : x ∈ band n) (hx0 : x ≤ 0) :
    cost p.ν n t a x ≤ b n t x / p.γ := by
  obtain ⟨hv,m,hK,hm,htest⟩ := gate
  have hn := w.dim_pos
  have hp : 0 < n := by linarith
  have ht := w.threshold
  have hs := scale_pos hn ht w.t_pos
  have ha := w.range
  have hq := q_pos hp (by linarith : 2 < n-1) hx
  have hqt := q_pos hp (by linarith : 2 < n-1) ht
  have he : -1 ≤ e n t x := by unfold e; linarith only [div_pos hqt hq]
  let l := p.ν/p.γ
  have hl : 0 < l := div_pos hv p.hγ
  let M := min (l*m*K/(K-1)-1) (l*m)
  have hM : 0 ≤ M := by
    change l + 2.02*p.r ≤ scale n t * (0.795*M-t) at htest
    have h := pos_of_mul_pos_right ((add_pos hl (by have := p.hr; positivity)).trans_le htest) hs.le
    linarith only [h,w.t_pos]
  have hbr : M*L n x ≤ (l*K/theta n K t-(1-a))*L n x+(1-l/theta n K t)*H n x := by
    have h1 : M ≤ l*K/theta n K t-(1-a) := by
      apply (min_le_left _ _).trans
      have h' := mul_le_mul_of_nonneg_right hm
        (by have : 0 < K := by linarith
            positivity : 0 ≤ l*K/(K-1))
      have hk' : 0 < K-1 := by linarith
      rw [show (K-1)/theta n K t*(l*K/(K-1)) = l*K/theta n K t by field_simp,
        show m*(l*K/(K-1)) = l*m*K/(K-1) by ring] at h'
      linarith only [h',ha.1]
    have h2 : M ≤ l*K/theta n K t-(1-a)+(1-l/theta n K t) := by
      apply (min_le_right _ _).trans
      have h' := mul_le_mul_of_nonneg_left hm hl.le
      rw [show l*((K-1)/theta n K t) = l*K/theta n K t-l/theta n K t by ring] at h'
      linarith only [h',ha.1]
    have ho := w.negative_order hx hx0
    linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr ho.1),
      mul_le_mul_of_nonneg_right h2 (H_pos hn hx).le]
  have hL : 0.795*M ≤ M*L n x := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (w.negative_order hx hx0).2 hM
  have hC : C n t*L n t = scale n t/theta n K t := by
    have ht' : 0 < theta n K t := by
      by_contra! h
      exact (p.hγ.trans_le w.angle).not_ge (div_nonpos_of_nonneg_of_nonpos (by norm_num) h)
    rw [eq_div_iff ht'.ne',theta,← mul_div_assoc,root_C hn ht w.root,scale]
  have hb : l*b n t x = l*e n t x +
      scale n t*(l*K/theta n K t * L n x-l/theta n K t * H n x) := by
    rw [b,w.root]
    calc
      _ = l*e n t x + l*(C n t*L n t)*(K*L n x-H n x) := by ring
      _ = _ := by rw [hC]; ring
  have hc : center n t a/n ≤ 2.02*p.r := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (w.mean_upper ht w.t_pos.le) w.rho (by positivity) (by norm_num)
  apply le_of_mul_le_mul_left _ hv
  rw [show p.ν*(b n t x/p.γ) = l*b n t x by unfold l; ring,hb]
  change l + 2.02*p.r ≤ scale n t * (0.795*M-t) at htest
  linarith only [w.pointwise_negative hx hx0,hc,htest,
    mul_le_mul_of_nonneg_left (hL.trans hbr) hs.le,mul_le_mul_of_nonneg_left he hl.le]

private lemma negative_Z {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (gate : NegativeGate p n t K) (hx : x ∈ band n) (hx0 : x ≤ 0) :
    cost p.ν n t a x ≤ p.Z A B (b n t x) := by
  have hn := w.dim_pos
  have h := SignedTangent.loss hn w.threshold w.t_pos.le hx
  have h' : 0 ≤ 2*(1+max (e n t x) 0)*b n t x := (sq_nonneg _).trans h
  have hb := nonneg_of_mul_nonneg_right h' (by have := le_max_right (e n t x) 0; positivity)
  have hα := p.α_pos
  have hg := p.hγ
  have hr := p.hr
  have hT := p.t₂_pos
  apply (w.negative gate hx hx0).trans
  apply le_add_of_le_of_nonneg _ (by positivity)
  have hh : p.α ≤ 1 := sub_le_self _ hr.le
  have hi : p.α^2 ≤ 1+A*p.r/p.t₂ :=
    (by nlinarith : p.α^2 ≤ 1).trans (le_add_of_nonneg_right (by positivity))
  rw [div_le_div_iff₀ hg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hi (mul_nonneg hb hg.le)]

theorem finite (gate : NegativeGate p n t K) (hr : p.r ≤ 1/200) (ht : 4.49 ≤ p.t₂)
    (hv : ∀ y ∈ band n, 0 ≤ y → Moment n t a 1 1.95 y) (hx : x ∈ band n) :
    cost p.ν n t a x ≤ p.Z 11 2.3 (b n t x) := by
  rcases le_total 0 x with h|h
  · exact w.finite_pos hx h hr ht (hv t w.threshold w.t_pos.le) (hv x hx h)
  exact w.negative_Z (by norm_num) (by norm_num) gate hx h

theorem large (gate : NegativeGate p n t K) (hr : p.r ≤ 1/400) (ht : 1.88^2 ≤ p.t₂)
    (hv : ∀ y ∈ band n, 0 ≤ y → Moment n t a 0 4.8 y ∧ -0.41 ≤ avg n y (ref n t a))
    (hx : x ∈ band n) : cost p.ν n t a x ≤ p.Z 16 5.6 (b n t x) := by
  rcases le_total 0 x with h|h
  · exact w.large_pos hx h hr ht (hv t w.threshold w.t_pos.le).1 (hv x hx h).1 (hv x hx h).2
  exact w.negative_Z (by norm_num) (by norm_num) gate hx h

end Data

/-! ## Density in the scalar moment certificates -/

def density (n x u : ℝ) := (1-u/n)^((n-3)/2) / √(x^2+(1-x^2/n)*u)

private lemma law_eq (hn : 3 < n) (x : ℝ) (hu : u ∈ Ioo (0:ℝ) n) :
    law n x u = (normalizer n x * n^((n-3)/2)) * density n x u := by
  have hp : 0 < n := by linarith
  have hv := sub_nonneg.mpr ((div_le_one hp).mpr hu.2.le)
  rw [law,kernel,show n-u = n*(1-u/n) by field_simp,
    show n-1-2 = n-3 by ring,mul_rpow hp.le hv,density,Z,c]
  ring

/-- Rewrite every scalar certificate in `Data.finite` and `Data.large` as
a quotient of ordinary one-dimensional integrals. -/
theorem avg_density (hn : 3 < n) (hx : x ∈ band n) (hx0 : 0 ≤ x) (g : ℝ → ℝ) :
    avg n x g = (∫ u in Ioo (0:ℝ) n, g u*density n x u) /
      (∫ u in Ioo (0:ℝ) n, density n x u) := by
  have hp : 0 < n := by linarith
  let N := normalizer n x * n^((n-3)/2)
  have hN : 0 < N := mul_pos (norm_pos hn hx) (rpow_pos_of_pos hp _)
  have hi : N * (∫ u in Ioo (0:ℝ) n, density n x u) = 1 := by
    rw [← mass hn hx hx0,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    exact (law_eq hn x hu).symm
  rw [show (∫ u in Ioo (0:ℝ) n, density n x u) = 1/N from
    (eq_div_iff hN.ne').mpr (by rw [mul_comm]; exact hi),one_div,div_inv_eq_mul,← integral_mul_const,avg]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only [N]
  rw [law_eq hn x hu]
  ring

/-- The unnormalized density is a decreasing tilt of `exp (-l*u)`,
uniformly in the conditioning coordinate, including zero. -/
theorem tilt_anti (hn : 3 < n) {l : ℝ} (hl : l ≤ (n-3)/(2*n)) (hx : x ∈ band n) :
    AntitoneOn (fun u => exp (l*u)*density n x u) (Ioo 0 n) := by
  have hp : 0 < n := by linarith
  have hc := c_pos hn hx
  intro u hu v hv huv
  let k := (n-3)/2
  have hk : 0 < k := by unfold k; linarith
  have h1 : 0 < 1-u/n := sub_pos.mpr ((div_lt_one hp).mpr hu.2)
  have h2 : 0 < 1-v/n := sub_pos.mpr ((div_lt_one hp).mpr hv.2)
  have h3 : l*(v-u) ≤ k*((v-u)/(n-u)) := by
    have h' : l ≤ k/n := hl.trans (le_of_eq (by unfold k; ring))
    apply (mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr huv)).trans
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sub_nonneg.mpr huv)
      (sub_pos.mpr hu.2) (sub_le_self _ hu.1.le)) hk.le
  have h4 : exp (l*v)*(1-v/n)^k ≤ exp (l*u)*(1-u/n)^k := by
    rw [rpow_def_of_pos h2,rpow_def_of_pos h1,← exp_add,← exp_add,exp_le_exp]
    have h := log_le_sub_one_of_pos (div_pos h2 h1)
    rw [log_div h2.ne' h1.ne',show (1-v/n)/(1-u/n)-1 = -((v-u)/(n-u)) by
      have := sub_pos.mpr hu.2
      field_simp
      ring] at h
    linarith only [h3,mul_le_mul_of_nonneg_left h hk.le]
  change exp (l*v)*((1-v/n)^k/Z n x v) ≤ exp (l*u)*((1-u/n)^k/Z n x u)
  rw [← mul_div_assoc,← mul_div_assoc]
  apply (div_le_div_of_nonneg_right h4 (Z_pos hp hv x).le).trans
  apply div_le_div_of_nonneg_left (by positivity) (Z_pos hp hu x)
  exact sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left huv hc.le))

end SphericalCovering.SignedCoupling
