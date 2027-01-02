module

public import SignedIntensityBounds

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedUniform
open MeasureTheory Set Real SignedPair SignedIntensity SignedPerpLaw SignedIntensityBounds
open SignedTangent hiding J threshold

/-! Uniform reductions of the frame budgets. All coordinates are unit
coordinates; in particular the paper's radial variable t is divided by √n.
The conditional calculation is performed with a symmetric joint density
on the entire square, avoiding a singular measure at either pole. -/

variable {n : ℕ} {d t h a P l r s x u v : ℝ}
local notation "p" => ((n:ℝ)-1)
local notation "unitI" => Set.Ioo (-1:ℝ) 1

def scale (r x : ℝ) := r*√(1-x^2)

/-- Joint density of the two coordinates. The positive part cuts off
exactly the complement of the allowable transverse strip. -/
def joint (n : ℕ) (l r x y : ℝ) :=
  max 0 (1-x^2-((y-l*x)/r)^2) ^ (((n:ℝ)-4)/2) /
    (r*q 1 ((n:ℝ)-1) (-1)*q 1 ((n:ℝ)-1-1) (-1))

private lemma radial (hx : x ∈ unitI) : 0 < 1-x^2 := by
  nlinarith only [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]

private lemma unit_sq (hx : x ∈ Icc (-1:ℝ) 1) : 0 ≤ 1-x^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]

private lemma scale_pos (hr : 0 < r) (hx : x ∈ unitI) : 0 < scale r x :=
  mul_pos hr (sqrt_pos.mpr (radial hx))

private lemma bounds (hc : l^2+r^2=1) (hx : x ∈ unitI) :
    -1 ≤ scale r x * (-1) + l*x ∧ scale r x*1+l*x ≤ 1 := by
  have he : (l*x)^2 + (scale r x)^2 + (l*√(1-x^2))^2 + (r*x)^2 = 1 := by
    unfold scale
    simp only [mul_pow,sq_sqrt (radial hx).le]
    linarith only [hc]
  have hp : (l*x + scale r x)^2 ≤ 1 := by
    have h₁ := sq_nonneg (l*√(1-x^2)-r*x)
    unfold scale at *
    linarith only [he,h₁]
  have hm : (l*x - scale r x)^2 ≤ 1 := by
    have h₁ := sq_nonneg (l*√(1-x^2)+r*x)
    unfold scale at *
    linarith only [he,h₁]
  constructor <;> nlinarith only [hp,hm,sq_nonneg (l*x+scale r x-1),sq_nonneg (l*x-scale r x+1)]

lemma joint_symm (hr : 0 < r) (hc : l^2+r^2=1) (n : ℕ) (x y : ℝ) :
    joint n l r x y = joint n l r y x := by
  have he : 1-x^2-((y-l*x)/r)^2 = 1-y^2-((x-l*y)/r)^2 := by
    field_simp
    linear_combination (y^2-x^2)*hc
  rw [joint,he,joint]

variable (hn : 6 < (n:ℝ))
include hn

private lemma norm₁ : 0 < q 1 ((n:ℝ)-1) (-1) := normalizer (by linarith)
private lemma norm₂ : 0 < q 1 (p-1) (-1) := normalizer (by linarith)

private lemma density : Continuous (dens n) := (f_cont 1 (by linarith)).div_const _
private lemma density' : Continuous (dens p) := (f_cont 1 (by linarith)).div_const _

lemma joint_cont (l r : ℝ) : Continuous (fun z : ℝ × ℝ => joint n l r z.1 z.2) := by
  unfold joint
  have he : 0 ≤ ((n:ℝ)-4)/2 := by linarith
  fun_prop

omit hn in
private lemma radius_eq (hx : x ∈ unitI) :
    f 1 ((n:ℝ)-1) x = √(1-x^2)*(1-x^2)^(((n:ℝ)-4)/2) := by
  unfold f rad
  rw [sqrt_eq_rpow,← rpow_add (radial hx)]
  congr 1
  ring

lemma joint_slice (hr : 0 < r) (hx : x ∈ unitI) (l : ℝ) {w : ℝ} (hw : w ∈ Icc (-1:ℝ) 1) :
    scale r x * joint n l r x (scale r x*w+l*x) = dens n x * dens p w := by
  have he : 1-x^2-((scale r x*w+l*x-l*x)/r)^2 = (1-x^2)*(1-w^2) := by
    rw [add_sub_cancel_right,scale,mul_assoc,mul_div_cancel_left₀ _ hr.ne',mul_pow,
      sq_sqrt (radial hx).le]
    ring
  rw [joint,he,max_eq_right (mul_nonneg (radial hx).le (unit_sq hw)),
    mul_rpow (radial hx).le (unit_sq hw),dens,dens,radius_eq hx,scale,f,rad,
    show p-1-2 = (n:ℝ)-4 by ring]
  have h₁ := norm₁ hn
  have h₂ := norm₂ hn
  field_simp

private lemma outside (hr : 0 < r) (hx : x ∈ unitI) (l y : ℝ)
    (hy : y ∉ Ioo (scale r x*(-1)+l*x) (scale r x*1+l*x)) : joint n l r x y = 0 := by
  have hp := scale_pos hr hx
  have he : 1-x^2-((y-l*x)/r)^2 ≤ 0 := by
    rw [sub_nonpos,div_pow,le_div_iff₀ (by positivity)]
    have hq : (1-x^2)*r^2 = scale r x^2 := by rw [scale,mul_pow,sq_sqrt (radial hx).le,mul_comm]
    rw [hq]
    simp only [mem_Ioo,not_and_or,not_lt] at hy
    rcases hy with h|h
    · rw [← neg_sq (y-l*x)]
      exact pow_le_pow_left₀ hp.le (by linarith) _
    exact pow_le_pow_left₀ hp.le (by linarith) _
  rw [joint,max_eq_left he,zero_rpow (by linarith : ((n:ℝ)-4)/2 ≠ 0),zero_div]

private def lower (l r t x : ℝ) := min 1 (max (-1) (threshold l r t x))

private lemma slice_integral (hr : 0 < r) (hc : l^2+r^2=1) (hx : x ∈ unitI)
    (t : ℝ) (g : ℝ → ℝ) :
    (∫ y in Ioo t 1, g y * joint n l r x y) =
      dens n x * ∫ w in lower l r t x..1, g (scale r x*w+l*x)*dens p w := by
  let b := scale r x
  let u := lower l r t x
  let k := fun y => g y*joint n l r x y
  have hb := scale_pos hr hx
  have hu : u ∈ Icc (-1:ℝ) 1 := ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  have h₁ := (bounds hc hx).2
  have he : (Ioo t 1) ∩ Ioo (b*(-1)+l*x) (b*1+l*x) = Ioo (b*u+l*x) (b*1+l*x) := by
    ext y
    have hd (z : ℝ) : b*z+l*x < y ↔ z < (y-l*x)/b := by
      rw [lt_div_iff₀ hb,mul_comm z]; constructor <;> intro hi <;> linarith
    have hu' : y < b*1+l*x → (y-l*x)/b < 1 :=
      fun hy => (div_lt_one hb).mpr (by linarith)
    have ht : threshold l r t x < (y-l*x)/b ↔ t < y := by
      change (t-l*x)/b < (y-l*x)/b ↔ _
      rw [div_lt_div_iff_of_pos_right hb,sub_lt_sub_iff_right]
    change b*1+l*x ≤ 1 at h₁
    simp only [mem_inter_iff,mem_Ioo,hd,u,lower,min_lt_iff,max_lt_iff,ht]
    grind
  have hi : k = (Ioo (b*(-1)+l*x) (b*1+l*x)).indicator k := by
    funext y
    by_cases hy : y ∈ Ioo (b*(-1)+l*x) (b*1+l*x)
    · exact (indicator_of_mem hy k).symm
    rw [indicator_of_notMem hy]
    exact mul_eq_zero_of_right _ (outside hn hr hx l y hy)
  have hle : b*u+l*x ≤ b*1+l*x := add_le_add_left (mul_le_mul_of_nonneg_left hu.2 hb.le) _
  change (∫ y in Ioo t 1, k y) = _
  conv_lhs => rw [hi,setIntegral_indicator measurableSet_Ioo,he,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle,← intervalIntegral.smul_integral_comp_mul_add k b (l*x),
    smul_eq_mul,← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hu.2]
  intro w hw
  have hq := joint_slice hn hr hx l (show w ∈ Icc (-1:ℝ) 1 from ⟨hu.1.trans hw.1,hw.2⟩)
  change scale r x*(g (scale r x*w+l*x)*joint n l r x (scale r x*w+l*x)) = _
  rw [mul_left_comm,hq,mul_left_comm]

lemma prob_joint (hr : 0 < r) (hc : l^2+r^2=1) (hx : x ∈ unitI) (t : ℝ) :
    prob n l r t x * dens n x = ∫ y in Ioo t 1, joint n l r x y := by
  have he := slice_integral hn hr hc hx t (fun _ => 1)
  simp only [one_mul,dens,intervalIntegral.integral_div] at he
  rw [prob,tail,q,sqrt_one,mul_comm,he]
  rfl

omit hn in
private lemma mass_eq {m : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    (∫ w in x..1, dens m w) = tail m x := by
  rw [tail,max_eq_right hx.1,min_eq_right hx.2,q,sqrt_one]
  simp only [dens,intervalIntegral.integral_div]

omit hn in
private lemma second_mass {m : ℝ} (hm : 3 < m) (hx : x ∈ Icc (-1:ℝ) 1) :
    (∫ w in x..1, w^2*dens m w) = (tail m x + x*(1-x^2)*dens m x)/m := by
  have hp : 0 < m := by linarith
  have hc : Continuous (dens m) := (f_cont _ (by linarith)).div_const _
  let g := fun w => w*(1-w^2)*dens m w
  have hd (w : ℝ) (hw : w ∈ Ioo x 1) : HasDerivAt g (dens m w - m*(w^2*dens m w)) w := by
    have hw' : w ∈ band 1 := by rw [band,sqrt_one]; exact ⟨hx.1.trans_lt hw.1,hw.2⟩
    have hr := rad_pos zero_lt_one hw'
    have hi := hasDerivAt_id' w
    have hk := (f_deriv zero_lt_one hw' (m-1)).div_const (q 1 (m-1) (-1))
    refine ((hi.fun_mul ((hi.pow 2).const_sub 1)).fun_mul hk).congr_deriv ?_
    simp only [Pi.pow_apply,dens]
    unfold rad at *
    have hq : 0 < q 1 (m-1) (-1) := normalizer (by linarith)
    field_simp
    ring
  have hi : Continuous (fun w => m*(w^2*dens m w)) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
    (show Continuous g by unfold g; fun_prop).continuousOn hd
    ((hc.fun_sub hi).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,mass_eq hx] at he
  unfold g at he
  rw [eq_div_iff hp.ne']
  linarith only [he]

/-- Reverse conditioning only requires even terms through degree two. -/
private lemma transverse {A B : ℝ} (g : ℝ → ℝ) (hg : Continuous g)
    (he : ∀ y, g y + g (-y) = 2*(A+B*y^2)) :
    (∫ y in (-1:ℝ)..1, g y * dens p y) = A+B/p := by
  have hd := density' hn
  have hi : Continuous (fun y => g y * dens p y) := hg.fun_mul hd
  have hs := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 1)
    (fun y => g y * dens p y)
  rw [neg_neg] at hs
  have ht : tail p (-1) = 1 := by
    rw [tail,max_self,min_eq_right (by norm_num : (-1:ℝ) ≤ 1),div_self (norm₂ hn).ne']
  have hx : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := left_mem_Icc.mpr (by norm_num)
  have hc : Continuous (fun y => g (-y)*dens p (-y)) := by fun_prop
  have hb : Continuous (fun y => 2*B*(y^2*dens p y)) := by fun_prop
  have hh : (∫ y in (-1:ℝ)..1, g y*dens p y) + (∫ y in (-1:ℝ)..1, g (-y)*dens p (-y)) =
      (∫ y in (-1:ℝ)..1, 2*A*dens p y) + (∫ y in (-1:ℝ)..1, 2*B*(y^2*dens p y)) := by
    rw [← intervalIntegral.integral_add (hi.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      ← intervalIntegral.integral_add ((continuous_const.fun_mul hd).intervalIntegrable _ _)
        (hb.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro y _
    have hneg : dens p (-y) = dens p y := by simp [dens,f,rad]
    dsimp only
    rw [hneg,← add_mul,he]
    ring
  rw [hs,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,mass_eq hx,
    second_mass (by linarith) hx,ht] at hh
  norm_num at hh
  rw [div_eq_mul_inv]
  linarith only [hh]

private lemma full_slice (hr : 0 < r) (hc : l^2+r^2=1) (hx : x ∈ unitI)
    {A B : ℝ} (g : ℝ → ℝ) (hg : Continuous g)
    (he : ∀ y, g (scale r x*y+l*x) + g (scale r x*(-y)+l*x) = 2*(A+B*y^2)) :
    (∫ y in unitI, g y*joint n l r x y) = dens n x * (A+B/p) := by
  have hb := scale_pos hr hx
  have h₁ := (bounds hc hx).1
  have hl : lower l r (-1) x = -1 := by
    unfold lower
    have hh : threshold l r (-1) x ≤ -1 := by
      change (-1-l*x)/scale r x ≤ -1
      rw [div_le_iff₀ hb]
      linarith
    rw [max_eq_left hh,min_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
  rw [slice_integral hn hr hc hx,hl,
    transverse hn (fun y => g (scale r x*y+l*x)) (by fun_prop) he]

def meanWeight (n : ℕ) (d l r x : ℝ) :=
  (1-(l*x)^2)/d + (-r^2*(1-x^2)/d)/((n:ℝ)-1)

lemma weight_slice (hr : 0 < r) (hc : l^2+r^2=1) (hx : x ∈ unitI) (d : ℝ) :
    (∫ y in unitI, weight d y*joint n l r x y) = dens n x * meanWeight n d l r x := by
  unfold meanWeight
  refine full_slice hn hr hc hx (weight d) (by unfold weight; fun_prop) ?_
  intro y
  have he : scale r x ^ 2 = r^2*(1-x^2) := by rw [scale,mul_pow,sq_sqrt (radial hx).le]
  unfold weight
  rw [show -r^2*(1-x^2) = -(scale r x)^2 by rw [he]; ring]
  ring

/-- Projection: the normalized unit coordinate version of the first
signed-intensity identity. -/
theorem projected_eq (d : ℝ) (hr : 0 < r) (hc : l^2+r^2=1) (ht : t ∈ unitI) :
    projected n d t l r =
      ((1-r^2/p)*tail n t - (l^2-r^2/p)*second n t)/d := by
  let k := fun x y => weight d x * joint n l r x y
  have hk : Integrable (Function.uncurry k)
      ((volume.restrict unitI).prod (volume.restrict (Ioo t 1))) := by
    have hcont : Continuous (Function.uncurry k) :=
      (show Continuous (fun w : ℝ × ℝ => weight d w.1) by unfold weight; fun_prop).mul
        (joint_cont hn l r)
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have he : projected n d t l r = ∫ y in Ioo t 1, dens n y * meanWeight n d l r y := by
    refine Eq.trans (b := ∫ x in unitI, ∫ y in Ioo t 1, k x y) ?_ ?_
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only [trace,k]
      rw [integral_const_mul,← prob_joint hn hr hc hx]
      ring
    rw [integral_integral_swap hk]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    have hy' : y ∈ unitI := ⟨ht.1.trans hy.1,hy.2⟩
    dsimp only [k]
    simp_rw [joint_symm hr hc n _ y]
    exact weight_slice hn hr hc hy' d
  have hi := density hn
  have hj : Continuous (fun x => ((l^2-r^2/p)/d)*(x^2*dens n x)) := by fun_prop
  have hsub : projected n d t l r =
      ∫ x in t..1, ((1-r^2/p)/d*dens n x - (l^2-r^2/p)/d*(x^2*dens n x)) := by
    rw [he,intervalIntegral.integral_of_le ht.2.le,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    unfold meanWeight
    ring
  rw [hsub,intervalIntegral.integral_sub ((continuous_const.fun_mul hi).intervalIntegrable _ _)
    (hj.intervalIntegrable _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    mass_eq (Ioo_subset_Icc_self ht),second_mass (by linarith) (Ioo_subset_Icc_self ht),second]
  ring

def signed (n : ℕ) (d t l r x : ℝ) := (t-l*x)*weight d x * joint n l r x t

/-- Signed, before deleting the nonpositive thresholds. -/
def signedValue (n : ℕ) (d t l r : ℝ) :=
  dens n t * (t*r^2/d) * (1-(l*t)^2+(2*l^2-r^2)*(1-t^2)/((n:ℝ)-1))

lemma signed_eq (hr : 0 < r) (hc : l^2+r^2=1) (ht : t ∈ unitI) (d : ℝ) :
    (∫ x in unitI, signed n d t l r x) = signedValue n d t l r := by
  let A := t*r^2/d * (1-(l*t)^2)
  let B := t*r^2/d * ((2*l^2-r^2)*(1-t^2))
  let g := fun x => (t-l*x)*weight d x
  have he (w : ℝ) : g (scale r t*w+l*t) + g (scale r t*(-w)+l*t) = 2*(A+B*w^2) := by
    have hs : scale r t ^ 2 = r^2*(1-t^2) := by rw [scale,mul_pow,sq_sqrt (radial ht).le]
    have hi (y : ℝ) : t-l*(y+l*t) = t*r^2-l*y := by linear_combination -t*hc
    unfold g weight A B
    rw [hi,hi]
    simp only [div_eq_mul_inv]
    linear_combination (2*t*(2*l^2-r^2)*w^2*d⁻¹)*hs
  unfold signed
  simp_rw [joint_symm hr hc n _ t]
  rw [full_slice hn hr hc ht g (by unfold g weight; fun_prop) he]
  unfold signedValue A B
  ring

def transversePeak (n : ℕ) := ((n:ℝ)-3)*pairCoeff (n+1)

lemma transverse_bound (hu : u ∈ Ioo (0:ℝ) 1) : u*dens p u ≤ transversePeak n := by
  have he := cost_bound (n := n+1) (by push_cast; linarith) hu
  rw [SignedPerp.cost,SignedPerp.norm,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    show (n:ℝ)-2 = p-1 by ring,show (n:ℝ)-1 = p by rfl] at he
  rw [div_le_iff₀ (by linarith),mul_comm (pairCoeff _)] at he
  exact he

private lemma pair_nonneg : 0 ≤ pairCoeff n := by
  have hh : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  exact (SignedPerp.cost_nonneg (by linarith : 5 < p) hh).trans (cost_bound hn hh)

omit hn in
private lemma dpos {m : ℝ} (hm : 3 < m) (hx : x ∈ unitI) : 0 ≤ dens m x := by
  have hb : x ∈ band 1 := by simpa [band] using hx
  exact div_nonneg (f_pos zero_lt_one hb).le (normalizer (by linarith)).le

private lemma peak_nonneg : 0 ≤ transversePeak n := by
  have hh : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  exact (mul_nonneg hh.1.le (dpos (by linarith : 3 < p) ⟨by norm_num,hh.2⟩)).trans
    (transverse_bound hn hh)

private lemma signed_inside (hr : 0 < r) (hx : x ∈ unitI) (d : ℝ)
    (hu : threshold l r t x ∈ unitI) :
    signed n d t l r x = (threshold l r t x * dens p (threshold l r t x)) * weight d x * dens n x := by
  have hp := scale_pos hr hx
  have he := joint_slice hn hr hx l (Ioo_subset_Icc_self hu)
  have hw : scale r x * threshold l r t x = t-l*x := mul_div_cancel₀ _ hp.ne'
  rw [hw,sub_add_cancel] at he
  unfold signed
  rw [← hw]
  linarith only [congrArg (fun z => z*threshold l r t x * weight d x) he]

private lemma signed_outside (hr : 0 < r) (hx : x ∈ unitI) (d : ℝ)
    (hu : threshold l r t x ∉ unitI) : signed n d t l r x = 0 := by
  have hp := scale_pos hr hx
  have hh : t ∉ Ioo (scale r x*(-1)+l*x) (scale r x*1+l*x) := by
    intro ht
    apply hu
    change (t-l*x)/scale r x ∈ unitI
    rw [mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith only [ht.1,ht.2]
  rw [signed,outside hn hr hx l t hh,mul_zero]

def deletion (n : ℕ) (d t h : ℝ) :=
  (Ioi h).indicator (fun x => transversePeak n * weight d t * dens n x)

variable (z : Parameters d t h a P l r)
include z

private lemma deletion_nonneg (hx : x ∈ unitI) : 0 ≤ deletion n d t h x := by
  unfold deletion
  by_cases hx' : x ∈ Ioi h
  · rw [indicator_of_mem hx']
    have ht : t ∈ unitI := ⟨by linarith [z.start],z.clip.trans_lt z.stop⟩
    have hw := div_nonneg (radial ht).le z.scale.le
    exact mul_nonneg (mul_nonneg (peak_nonneg hn) hw) (dpos (by linarith) hx)
  rw [indicator_of_notMem hx']

private lemma pointwise_cost (hs : s ∈ Ioo (0:ℝ) 1) (hx : x ∈ unitI) :
    pairError n d t l r s x * dens n x ≤
      pairCoeff n * (signed n d t l r x + deletion n d t h x) := by
  have hu := dpos (by linarith : 3 < (n:ℝ)) hx
  have hw : 0 ≤ weight d x := div_nonneg (radial hx).le z.scale.le
  have hp := pair_nonneg hn
  have hdel := deletion_nonneg hn z hx
  let w := threshold l r t x
  unfold pairError SignedUnit.error
  split
  · rename_i hi
    have hi' : w ∈ unitI := ⟨by unfold w; linarith [hi.1],hi.2⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hdel) hp)
    rw [signed_inside hn z.right hx d hi']
    have h₁ := mul_le_mul_of_nonneg_right (cost_bound hn hs)
      (mul_nonneg (mul_nonneg (mul_nonneg hi.1.le (dpos (by linarith : 3 < p) hi')) hw) hu)
    linarith only [h₁]
  rename_i hi
  rw [zero_mul,zero_mul]
  apply mul_nonneg hp
  by_cases hh : w ∈ unitI
  · rw [signed_inside hn z.right hx d hh]
    have hle : w ≤ 0 := le_of_not_gt (fun hw => hi ⟨hw,hh.2⟩)
    rcases hle.eq_or_lt with he|he
    · change w = 0 at he
      change 0 ≤ w * dens p w * _ * _ + _
      rw [he,zero_mul,zero_mul,zero_mul,zero_add]
      exact hdel
    have hn' : h < x := by
      have hs' : t-l*x < 0 := by
        have hk := (div_lt_iff₀ (scale_pos z.right hx)).mp he
        rwa [zero_mul] at hk
      rw [z.level] at hs'
      exact lt_of_mul_lt_mul_left (sub_neg.mp hs') z.left.le
    have h₁ : weight d x ≤ weight d t := div_le_div_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_left₀ z.start (z.clip.trans hn'.le) 2) 1) z.scale.le
    have hb := transverse_bound hn (show -w ∈ Ioo (0:ℝ) 1 from ⟨neg_pos.mpr he,by linarith [hh.1]⟩)
    rw [show dens p (-w) = dens p w by simp [dens,f,rad]] at hb
    rw [deletion,indicator_of_mem (show x ∈ Ioi h from hn')]
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hb h₁ hw (peak_nonneg hn)) hu
    change 0 ≤ w * dens p w * _ * _ + _
    linarith only [h₂]
  rw [signed_outside hn z.right hx d hh,zero_add]
  exact hdel

def errorValue (n : ℕ) (d t h l r : ℝ) :=
  pairCoeff n * (signedValue n d t l r + transversePeak n * weight d t * tail n h)

theorem cost_le (hs : s ∈ Ioo (0:ℝ) 1) :
    cost n d t l r s ≤ errorValue n d t h l r := by
  let μ := volume.restrict unitI
  have ht : t ∈ unitI := ⟨by linarith [z.start],z.clip.trans_lt z.stop⟩
  have hi : Continuous (signed n d t l r) := by
    have hc := (joint_cont hn l r).comp (show Continuous (fun x : ℝ => (x,t)) by fun_prop)
    exact (show Continuous (fun x => (t-l*x)*weight d x) by unfold weight; fun_prop).mul hc
  have hs₁ : Integrable (signed n d t l r) μ :=
    hi.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hd : Integrable (deletion n d t h) μ :=
    (((density hn).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _).indicator measurableSet_Ioi
  have he : (∫ x in unitI, deletion n d t h x) = transversePeak n*weight d t*tail n h := by
    have hh : h ∈ Icc (-1:ℝ) 1 := ⟨by linarith [ht.1,z.clip],z.stop.le⟩
    have hi' : unitI ∩ Ioi h = Ioo h 1 := by ext x; simp only [mem_inter_iff,mem_Ioo,mem_Ioi]; grind
    rw [deletion,setIntegral_indicator measurableSet_Ioi,hi',integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hh.2,mass_eq hh]
  have hr : (∫ x in unitI, pairCoeff n * (signed n d t l r x + deletion n d t h x)) =
      errorValue n d t h l r := by
    rw [integral_const_mul,integral_add hs₁ hd,signed_eq hn z.right z.circle ht,he]
    rfl
  rw [← hr,cost]
  refine integral_mono_of_nonneg ?_ ((hs₁.add hd).const_mul _) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    apply mul_nonneg _ (dpos (by linarith) hx)
    apply mul_nonneg _ (div_nonneg (radial hx).le z.scale.le)
    unfold SignedUnit.error
    split
    · rename_i hy
      exact mul_nonneg (mul_nonneg (SignedPerp.cost_nonneg (by linarith) hs) hy.1.le)
        (dpos (by linarith) ⟨by linarith [hy.1],hy.2⟩)
    exact le_rfl
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  exact pointwise_cost hn z hs hx

omit z

/-! Upper survival and endpoint density bounds on the unit sphere. -/

private lemma mass_pos {x : ℝ} (hx : x ∈ unitI) : 0 < tail n x := by
  have hb : x ∈ band 1 := by simpa [band] using hx
  rw [tail,max_eq_right hx.1.le,min_eq_right hx.2.le]
  exact div_pos (q_pos zero_lt_one (by linarith) hb) (norm₁ hn)

private lemma mills {x : ℝ} (hx : x ∈ unitI) :
    p*x*tail n x ≤ (1-x^2)*dens n x := by
  have hb : x ∈ band 1 := by simpa [band] using hx
  have he := sub_pos.mp (A_pos zero_lt_one (by linarith : 2 < p) hb)
  rw [SignedTangent.J,rad,lt_div_iff₀ (by linarith : 0 < p)] at he
  rw [tail,max_eq_right hx.1.le,min_eq_right hx.2.le,dens,← mul_div_assoc,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [he]) (norm₁ hn).le

def hazard (n : ℕ) (x : ℝ) := x*(1-x^2)*dens n x / tail n x

lemma hazard_upper {x : ℝ} (hx : x ∈ unitI) :
    hazard n x ≤ p*(1+n*x^2)/((n:ℝ)+1) := by
  have hb : x ∈ band 1 := by simpa [band] using hx
  have hr := R_lower zero_lt_one (by linarith : 2 < p) hb
  rw [R,← mul_div_assoc,le_div_iff₀ (J_pos zero_lt_one (by linarith) hb),
    SignedTangent.J,rad,sub_add_cancel,show p+2 = (n:ℝ)+1 by ring] at hr
  have hm := mass_pos hn hx
  rw [hazard,div_le_div_iff₀ hm (by positivity),tail,max_eq_right hx.1.le,
    min_eq_right hx.2.le,dens]
  have hp : 0 < p := by linarith
  have hq := norm₁ hn
  field_simp at hr ⊢
  linarith only [hr]

lemma hazard_upper_simple {x : ℝ} (hx : x ∈ unitI) :
    hazard n x ≤ n*x^2+1-2*x^2 := by
  refine (hazard_upper hn hx).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [radial hx]

/-- The true mass beyond the deletion height decreases at least as
fast as the displayed exponential in the normalized squared radius. -/
theorem survival (ht : 0 ≤ t) (hth : t ≤ h) (hh : h < 1) :
    tail n h ≤ exp (-(p/2)*((h^2-t^2)/(1-t^2))) * tail n t := by
  have ht' : t ∈ unitI := ⟨by linarith,hth.trans_lt hh⟩
  have hp := radial ht'
  let γ := p/2/(1-t^2)
  let g := fun x => exp (γ*(x^2-t^2)) * (q 1 p x / q 1 p (-1))
  have hi (x : ℝ) (hx : x ∈ Icc t h) : x ∈ unitI := ⟨ht'.1.trans_le hx.1,hx.2.trans_lt hh⟩
  have hd (x : ℝ) (hx : x ∈ Icc t h) :
      HasDerivAt g (exp (γ*(x^2-t^2)) * (p*x*tail n x/(1-t^2)-dens n x)) x := by
    have he := hi x hx
    have h₁ := ((((hasDerivAt_id' x).pow 2).sub_const (t^2)).const_mul γ).exp
    have h₂ := (q_deriv 1 x (by linarith : 2 < p)).div_const (q 1 p (-1))
    refine (h₁.fun_mul h₂).congr_deriv ?_
    rw [tail,max_eq_right he.1.le,min_eq_right he.2.le,dens]
    simp only [Pi.pow_apply]
    unfold γ
    ring
  have hm : AntitoneOn g (Icc t h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr ((div_le_iff₀ hp).mpr ?_))
    exact (mills hn (hi x hx')).trans (by
      rw [mul_comm (dens n x)]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ ht hx'.1 2) _)
        (dpos (by linarith) (hi x hx')))
  have he := hm (left_mem_Icc.mpr hth) (right_mem_Icc.mpr hth) hth
  have hh' : h ∈ unitI := hi h (right_mem_Icc.mpr hth)
  unfold g at he
  rw [sub_self,mul_zero,exp_zero,one_mul] at he
  rw [neg_mul,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm,
    show p/2*((h^2-t^2)/(1-t^2)) = γ*(h^2-t^2) by unfold γ; ring,
    tail,max_eq_right hh'.1.le,min_eq_right hh'.2.le,tail,
    max_eq_right ht'.1.le,min_eq_right ht'.2.le]
  exact he

/-- Upper cost after reversing the signed term and restoring the
deleted tail. The second summand involves only the survival bound. -/
def tailRate (n : ℕ) (t h : ℝ) := exp (-(((n:ℝ)-1)/2)*((h^2-t^2)/(1-t^2)))

def Cbound (n : ℕ) (d t h r : ℝ) :=
  n*pairCoeff n * ((n-1:ℝ)*(1+n*t^2)/((n:ℝ)+1) * (r^2/(d*(1-t^2))) *
    ((1-t^2)*(1+(h^2-t^2)/(1-t^2)+2/((n:ℝ)-1))) +
    transversePeak n * weight d t * tailRate n t h)

def Tbound (n : ℕ) (d l r M : ℝ) :=
  (((n:ℝ)-1)*(1-d) - (l^2-r^2/((n:ℝ)-1))*M)/d

def Lbound (n : ℕ) (d t h M : ℝ) :=
  1 + (((n:ℝ)-1-n*d-M) +
    max 0 (n*(d-1+h^2)+2*(1-h^2))*tailRate n t h)/d

include z

omit hn in
private lemma ht_unit : t ∈ unitI := ⟨by linarith [z.start],z.clip.trans_lt z.stop⟩

theorem trace_budget {M : ℝ} (hl : 0 ≤ l^2-r^2/p) (hm : M ≤ hazard n t) :
    n*projected n d t l r - p*tail n t ≤ Tbound n d l r M * tail n t := by
  have hq := mass_pos hn (ht_unit z)
  rw [hazard,le_div_iff₀ hq] at hm
  have hp : 0 < p := by linarith
  have hn' : 0 < (n:ℝ) := by linarith
  have hd := z.scale
  have he : n*projected n d t l r - p*tail n t =
      (p*(1-d)*tail n t - (l^2-r^2/p)*(t*(1-t^2)*dens n t))/d := by
    rw [projected_eq hn d z.right z.circle (ht_unit z),second]
    field_simp
    linear_combination -(p*tail n t)*z.circle
  rw [he,Tbound,div_mul_eq_mul_div,sub_mul (p*(1-d)),mul_assoc (l^2-r^2/p)]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left hm hl) _) hd.le

theorem clipping_budget {M : ℝ} (hm : M ≤ hazard n t) :
    tail n t+n*clip n d t h ≤ Lbound n d t h M*tail n t := by
  have hh : h ∈ unitI := ⟨by linarith [z.start,z.clip],z.stop⟩
  have hs : tail n h ≤ tailRate n t h * tail n t := survival hn z.start z.clip z.stop
  have hh' := mass_pos hn hh
  have ht' := mass_pos hn (ht_unit z)
  have h₁ := hazard_upper_simple hn hh
  rw [hazard,div_le_iff₀ hh'] at h₁
  rw [hazard,le_div_iff₀ ht'] at hm
  have hi := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ)
    ((n:ℝ)*(d-1+h^2)+2*(1-h^2))) hh'.le
  have hj := mul_le_mul_of_nonneg_left hs (le_max_left (0:ℝ)
    ((n:ℝ)*(d-1+h^2)+2*(1-h^2)))
  have hd := z.scale
  have hn' : 0 < (n:ℝ) := by linarith
  have he : (n:ℝ)*clip n d t h =
      ((p-n*d)*(tail n t-tail n h) - t*(1-t^2)*dens n t + h*(1-h^2)*dens n h)/d := by
    rw [clip_eq (by linarith) z.start z.clip z.stop,second,second]
    field_simp
    ring
  rw [he,Lbound,add_mul 1,one_mul,div_mul_eq_mul_div]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hd.le
  linarith only [hi,hj,hm,h₁]

theorem pair_budget (hs : s ∈ Ioo (0:ℝ) 1) :
    n*cost n d t l r s ≤ Cbound n d t h r * tail n t := by
  have ht := ht_unit z
  have hx := radial ht
  have hq := mass_pos hn ht
  have hu := hazard_upper hn ht
  rw [hazard,div_le_iff₀ hq] at hu
  have hd := z.scale
  have hr := z.right
  have hp : 0 < p := by linarith
  let F := 1+(h^2-t^2)/(1-t^2)+2/p
  have hdiff := sub_nonneg.mpr (pow_le_pow_left₀ z.start z.clip 2)
  have hf : 0 ≤ F := by unfold F; positivity
  have h₁ : 1-(l*t)^2 + (2*l^2-r^2)*(1-t^2)/p ≤ (1-t^2)*F := by
    have hsq : r^2*h^2 = h^2-t^2 := by
      rw [z.level,mul_pow]
      linear_combination h^2*z.circle
    have hi : 1-(l*t)^2 ≤ 1-t^2+(h^2-t^2) := by
      rw [← hsq,mul_pow]
      linarith only [mul_nonneg (sq_nonneg r) hdiff,
        congrArg (fun y => y*t^2) z.circle]
    have hj := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (show 2*l^2-r^2 ≤ 2 by
      linarith [z.circle,sq_nonneg r]) hx.le) hp.le
    have he : (1-t^2)*F = 1-t^2+(h^2-t^2)+2*(1-t^2)/p := by
      unfold F
      field_simp
    rw [he]
    exact add_le_add hi hj
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (dpos (by linarith : 3 < (n:ℝ)) ht)
      (div_nonneg (mul_nonneg z.start (sq_nonneg r)) hd.le))
  have h₃ := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (div_nonneg (sq_nonneg r) (mul_pos hd hx).le) (mul_nonneg hx.le hf))
  have h₄ := mul_le_mul_of_nonneg_left (survival hn z.start z.clip z.stop)
    (mul_nonneg (peak_nonneg hn) (div_nonneg hx.le hd.le))
  refine (mul_le_mul_of_nonneg_left (cost_le hn z hs) (Nat.cast_nonneg n)).trans ?_
  rw [Cbound,errorValue,← mul_assoc,mul_assoc (n*pairCoeff n),add_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg n) (pair_nonneg hn))
  apply add_le_add
  · refine h₂.trans ?_
    convert h₃ using 1 <;> unfold F <;> field_simp
  unfold weight tailRate
  linarith only [h₄]

omit z hn

/-! Squared-radius cells. The change of coordinates is monotone; using
the exact cap mass on each physical cell and then a right-endpoint lower
bound avoids any global error term in the normalized weight. -/
def point (t h y : ℝ) := √(t^2+(h^2-t^2)*y)

lemma point_mono (ht : 0 ≤ t) (hh : t ≤ h) : Monotone (point t h) :=
  fun _ _ hxy => sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left hxy
    (sub_nonneg.mpr (pow_le_pow_left₀ ht hh 2))) _)

lemma point_zero (ht : 0 ≤ t) (h : ℝ) : point t h 0 = t := by
  simp [point,sqrt_sq ht]

lemma point_one (hh : 0 ≤ h) (t : ℝ) : point t h 1 = h := by
  unfold point
  rw [mul_one,add_sub_cancel,sqrt_sq hh]

private lemma point_sq (ht : 0 ≤ t) (hh : t ≤ h) (hx : 0 ≤ x) :
    point t h x ^ 2 = t^2+(h^2-t^2)*x :=
  sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht hh 2)) hx))

def mapped (t h : ℝ) (ht : 0 ≤ t) (hh : t ≤ h) (m : Mesh 0 1) : Mesh t h where
  size := m.size
  node i := point t h (m.node i)
  left := by rw [m.left,point_zero ht]
  right := by rw [m.right,point_one (ht.trans hh)]
  mono := (point_mono ht hh).comp m.mono

private lemma env_gain (a C : ℝ) : envelope a C = gain a C 1 := by
  unfold envelope gain saving
  simp only [one_pow,mul_one]
  split <;> ring

private lemma env_mono (ha : 0 ≤ a) {C D : ℝ} (hc : 0 ≤ C) (hcd : C ≤ D) :
    envelope a C ≤ envelope a D := by
  rw [env_gain a D]
  simpa only [one_pow,one_mul] using
    gain_lower ha hcd hc le_rfl (right_mem_Icc.mpr zero_le_one) (one_mul (1:ℝ)).le

private lemma env_pos (ha : 0 ≤ a) {C : ℝ} (hc : 0 ≤ C) : 0 ≤ envelope a C := by
  have he := env_mono ha (le_refl 0) hc
  rwa [show envelope a 0 = 0 by simp [envelope,ha]] at he

include hn

private lemma cell_lower (hd : 0 < d) (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    weight d v * dens n v * (v-u) ≤ cellMass n d u v := by
  have hh := density hn
  have hf : Continuous (fun x => 1*(weight d x * dens n x)) := by unfold weight; fun_prop
  have hi := cell_mass hn hd (show -1 ≤ u by linarith) hv huv 1
  rw [one_mul] at hi
  rw [← hi,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le huv,
    mul_comm _ (v-u),← smul_eq_mul,← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on huv intervalIntegrable_const
    (hf.intervalIntegrable _ _)
  intro x hx
  rw [one_mul]
  exact mul_le_mul (div_le_div_of_nonneg_right (sub_le_sub_left
    (pow_le_pow_left₀ (hu.trans hx.1) hx.2 2) _) hd.le)
    (density_anti (by linarith) ⟨hu.trans hx.1,hx.2.trans hv⟩ ⟨hu.trans huv,hv⟩ hx.2)
    (density_nonneg (by linarith) ⟨by linarith,hv⟩)
    (div_nonneg (unit_sq ⟨by linarith [hx.1],hx.2.trans hv⟩) hd.le)

omit hn in
private lemma density_scale {f₀ : ℝ} (hf : 0 ≤ f₀) (ht : t ∈ unitI)
    (he : 1-x^2 = (1-t^2)*f₀) :
    dens n x = dens n t * f₀ ^ (((n:ℝ)-3)/2) := by
  unfold dens f rad
  rw [he,mul_rpow (radial ht).le hf,show (n:ℝ)-1-2 = n-3 by ring]
  ring

/-- `B = b²` and `e = ℓ`, in manuscript notation. -/
structure Strip (n : ℕ) (t h B e : ℝ) : Prop where
  start : 0 < t
  width : h^2-t^2 = (1-t^2)*B/n
  ell : e = (1-t^2)/(n*t^2)
  positive : 0 < B
  narrow : B < n

def attenuation (n : ℕ) (B y : ℝ) := 1-B*y/n

def power (n : ℕ) (B y : ℝ) := attenuation n B y ^ (((n:ℝ)+1)/2)

def U (B e y : ℝ) := √B*(1-y)/(√(1+B*e)+√(1+B*e*y))

def argument (n : ℕ) (B e y : ℝ) := U B e y / (√(n:ℝ)*√(attenuation n B y))

variable {B e : ℝ} (st : Strip n t h B e)
include st z

private lemma ell_pos : 0 < e := by
  rw [st.ell]
  have hp := st.start
  have h₁ : 0 < (n:ℝ) := by linarith
  exact div_pos (radial (ht_unit z)) (by positivity)

omit z in
private lemma attenuation_range (hx : x ∈ Icc (0:ℝ) 1) :
    0 < attenuation n B x ∧ attenuation n B x ≤ 1 := by
  have hp := st.positive
  have hx₀ := hx.1
  have hn' : 0 < (n:ℝ) := by linarith
  unfold attenuation
  exact ⟨sub_pos.mpr ((div_lt_one hn').mpr
    ((mul_le_of_le_one_right hp.le hx.2).trans_lt st.narrow)),sub_le_self _ (by positivity)⟩

omit hn st in
private lemma point_range (hx : x ∈ Icc (0:ℝ) 1) : point t h x ∈ Icc t h := by
  have hm := point_mono z.start z.clip
  exact ⟨(point_zero z.start h).symm.le.trans (hm hx.1),
    (hm hx.2).trans_eq (point_one (z.start.trans z.clip) t)⟩

omit hn in
lemma radial_point (hx : x ∈ Icc (0:ℝ) 1) :
    1-point t h x ^ 2 = (1-t^2)*attenuation n B x := by
  rw [point_sq z.start z.clip hx.1,st.width,attenuation]
  ring

lemma point_factor (hx : x ∈ Icc (0:ℝ) 1) :
    point t h x = t*√(1+B*e*x) := by
  have hp := st.start
  have he := ell_pos hn z st
  have hb := st.positive
  have hx' := hx.1
  have hn' : 0 < (n:ℝ) := by linarith
  apply (sq_eq_sq₀ (hp.le.trans (point_range z hx).1) (by positivity)).mp
  rw [point_sq z.start z.clip hx.1,st.width,mul_pow,sq_sqrt (by positivity),st.ell]
  field_simp

lemma scaled_threshold (hx : x ∈ Icc (0:ℝ) 1) :
    threshold l r t (point t h x) = argument n B e x := by
  have ht := st.start
  have hh := ht.trans_le z.clip
  have he := ell_pos hn z st
  have hb := st.positive
  have hc := radial (ht_unit z)
  have hn' : 0 < (n:ℝ) := by linarith
  have hr := z.right
  have hx' := hx.1
  have hf := (attenuation_range hn st hx).1
  have hs : (r*h)^2 = (1-t^2)*B/n := by
    rw [← st.width,z.level,mul_pow,mul_pow]
    linear_combination h^2*z.circle
  have he₁ : r*h*√(n:ℝ) = √(1-t^2)*√B := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,hs,mul_pow,sq_sqrt hn'.le,sq_sqrt hc.le,sq_sqrt hb.le]
    field_simp
  have h₁ := point_factor hn z st (right_mem_Icc.mpr zero_le_one)
  rw [point_one hh.le,mul_one] at h₁
  have hx'' := point_factor hn z st hx
  have hs₁ : √(1+B*e)+√(1+B*e*x) = (h+point t h x)/t := by
    rw [eq_div_iff ht.ne']
    linarith only [h₁,hx'']
  have hx₀ := ht.trans_le (point_range z hx).1
  have he₂ : (t-l*point t h x)*(h+point t h x) = l*(r*h)^2*(1-x) := by
    have hu := point_sq z.start z.clip hx.1
    rw [hs,← st.width]
    linear_combination (h+point t h x)*z.level - l*hu
  rw [threshold,argument,U,radial_point z st hx,sqrt_mul hc.le,hs₁]
  field_simp
  rw [he₂]
  linear_combination l*r*h*(1-x)*he₁ - (1-x)*√B*r*√(1-t^2)*z.level

private lemma scaled_chance (hx : x ∈ Icc (0:ℝ) 1) :
    chance n l r t (point t h x) = cap (n-1) (argument n B e x) := by
  have hx' : point t h x ∈ unitI :=
    ⟨(ht_unit z).1.trans_le (point_range z hx).1,(point_range z hx).2.trans_lt z.stop⟩
  have hm : 3 < ((n-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by exact_mod_cast (show (1:ℝ) ≤ n by linarith)),Nat.cast_one]
    linarith
  rw [← scaled_threshold hn z st hx,chance,← prob_eq hn hx',prob,cap_eq hm,
    Nat.cast_sub (by exact_mod_cast (show (1:ℝ) ≤ n by linarith)),Nat.cast_one]

private lemma step_length (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    (1-t^2)*B/n * (v-u)/(2*t*√(1+B*e*v)) ≤ point t h v - point t h u := by
  have hp := st.start.trans_le (point_range z hv).1
  rw [mul_assoc,← point_factor hn z st hv,div_le_iff₀ (by positivity),← st.width]
  linarith only [point_sq z.start z.clip hu.1,point_sq z.start z.clip hv.1,
    sq_nonneg (point t h v-point t h u)]

omit hn in
private lemma scaled_weight (hv : v ∈ Icc (0:ℝ) 1) :
    weight d (point t h v) = weight d t * attenuation n B v := by
  rw [weight,radial_point z st hv,weight]
  ring

private lemma scaled_cell {C : ℝ} (hW : 1 ≤ weight d t)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v)
    (hC : 0 ≤ C) (hCl : C ≤ (1-P)*cap (n-1) (argument n B e u))
    (hCr : C ≤ P*(1/2-cap (n-1) (argument n B e v))) :
    weight d t * (hazard n t / (n*t^2)) * B/2 *
      ((v-u)*power n B v*envelope a C / √(1+B*e*v)) * tail n t ≤
    diagCell n d t a P l r (point t h u) (point t h v) *
      cellMass n d (point t h u) (point t h v) := by
  let y := point t h u
  let b := point t h v
  let D := min ((1-P)*chance n l r t y) (P*(1/2-chance n l r t b))
  have hcd : C ≤ D := by
    unfold D y b
    rw [scaled_chance hn z st hu,scaled_chance hn z st hv]
    exact le_min hCl hCr
  have ht := ht_unit z
  have hy := z.start.trans (point_range z hu).1
  have hb := (point_range z hv).2.trans z.stop.le
  have hb' := point_mono z.start z.clip huv
  have H := cell_lower hn z.scale hy hb hb'
  have hf := attenuation_range hn st hv
  have hw := zero_le_one.trans hW
  have he := env_pos z.sign hC
  have hw' : attenuation n B v ≤ weight d b := by
    unfold b
    rw [scaled_weight z st hv]
    exact le_mul_of_one_le_left hf.1.le hW
  have h₀ := mul_le_mul (le_min hf.2 hw') (env_mono z.sign hC hcd) he
    (le_min zero_le_one (hf.1.le.trans hw'))
  have hb₀ := (density_nonneg (by linarith : 3 < (n:ℝ)) (x := b)
    ⟨by unfold b; linarith,hb⟩)
  have hstep := step_length hn z st hu hv
  have hp := st.start
  have hx := radial ht
  have hh := ell_pos hn z st
  have hB := st.positive
  have hn' : 0 < (n:ℝ) := by linarith
  have hq := mass_pos hn ht
  have hd := mul_nonneg (hf.1.le.trans hw') hb₀
  have h₂ := (mul_le_mul_of_nonneg_left hstep hd).trans H
  have h₃ := mul_le_mul h₀ h₂ (mul_nonneg hd (div_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr huv)) (by positivity))) ((mul_nonneg hf.1.le he).trans h₀)
  refine le_trans (le_of_eq ?_) h₃
  unfold b power hazard
  rw [density_scale hf.1.le ht (radial_point z st hv),scaled_weight z st hv,
    show ((n:ℝ)+1)/2 = 2+((n:ℝ)-3)/2 by ring,rpow_add hf.1,Real.rpow_two]
  have hv₀ := hv.1
  field_simp

/-- A fixed, dimension-uniform lower sum. The supplied lower powers E
and cell correlations C can be constant over a parameter box. -/
def lowerSum (m : Mesh 0 1) (a B R : ℝ) (E C : ℕ → ℝ) :=
  ∑ i ∈ Finset.range m.size, (m.node (i+1)-m.node i)*E i*envelope a (C i) /
    √(1+B*R*m.node (i+1))

omit hn z st in
private lemma mesh_nodes (m : Mesh 0 1) {i : ℕ} (hi : i < m.size) :
    m.node i ∈ Icc (0:ℝ) 1 ∧ m.node (i+1) ∈ Icc (0:ℝ) 1 := by
  have hl := m.left.symm.le.trans (m.mono (Nat.zero_le i))
  have hr := (m.mono hi).trans m.right.le
  have hm := m.mono (Nat.le_succ i)
  exact ⟨⟨hl,hm.trans hr⟩,hl.trans hm,hr⟩

theorem scaled_diagonal (m : Mesh 0 1) {Rf hf R : ℝ} {E C : ℕ → ℝ}
    (hr : 1 ≤ Rf) (hr' : Rf ≤ weight d t) (hf₀ : 0 ≤ hf)
    (hf' : hf ≤ hazard n t / (n*t^2)) (hR : e ≤ R)
    (he : ∀ i < m.size, 0 ≤ E i ∧ E i ≤ power n B (m.node (i+1)))
    (hc : ∀ i < m.size, 0 ≤ C i ∧
      C i ≤ (1-P)*cap (n-1) (argument n B e (m.node i)) ∧
      C i ≤ P*(1/2-cap (n-1) (argument n B e (m.node (i+1))))) :
    Rf*hf*B/2 * lowerSum m a B R E C * tail n t ≤ J n d t h a P l r := by
  have hp := zero_le_one.trans hr
  have hq := mass_pos hn (ht_unit z)
  have hB := st.positive
  have h₁ := ell_pos hn z st
  have h₂ := h₁.trans_le hR
  refine le_trans ?_ (diagonal_sum hn z (mapped t h z.start z.clip m))
  unfold lowerSum Mesh.sum
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  obtain ⟨hu,hv⟩ := mesh_nodes m hi'
  have hdx := m.mono (Nat.le_succ i)
  obtain ⟨hc₀,hc₁,hc₂⟩ := hc i hi'
  refine le_trans ?_ (scaled_cell hn z st (hr.trans hr') hu hv hdx hc₀ hc₁ hc₂)
  have he₀ := (he i hi').1
  have hce := env_pos z.sign hc₀
  have hdx' := sub_nonneg.mpr hdx
  have hv₀ := hv.1
  have hw := hp.trans hr'
  have hh := hf₀.trans hf'
  have he₁ := he₀.trans (he i hi').2
  have he₂ := (he i hi').2
  gcongr

omit hn st z

private lemma log_lower (hx : 0 ≤ x) (hx' : x < 1) :
    -x-x^2/(2*(1-x)) ≤ log (1-x) := by
  let g := fun u : ℝ => log (1-u)+u+u^2/(2*(1-u))
  have hd (u : ℝ) (hu : u ∈ Icc 0 x) :
      HasDerivAt g (u^2/(2*(1-u)^2)) u := by
    have hp := sub_pos.mpr (hu.2.trans_lt hx')
    have hi := hasDerivAt_id' u
    have he := hi.const_sub 1
    refine (((he.log hp.ne').fun_add hi).fun_add
      ((hi.pow 2).fun_div (he.const_mul 2) (by positivity))).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hm : MonotoneOn g (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [(hd u (interior_subset hu)).deriv]
    positivity
  have he := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  rw [show g 0 = 0 by simp [g]] at he
  unfold g at he
  linarith only [he]

def slack (N y : ℝ) := (y/2+(1+1/N)*y^2/(4*(1-y/N)))/N

/-- Uniform lower factor E_b in the two frame tables. -/
def lowerPower (N y : ℝ) := exp (-y/2)*(1-slack N y)

lemma power_lower {N : ℝ} (hN : 0 < N) (hNn : N ≤ n) (hy : 0 ≤ x) (hx : x < N) :
    lowerPower N x ≤ (1-x/(n:ℝ))^(((n:ℝ)+1)/2) := by
  have hn' := hN.trans_le hNn
  have hp := sub_pos.mpr ((div_lt_one hn').mpr (hx.trans_le hNn))
  have hq := sub_pos.mpr ((div_lt_one hN).mpr hx)
  have hs : slack n x ≤ slack N x := by
    unfold slack
    gcongr
  have he : -x/2-slack n x ≤ (((n:ℝ)+1)/2)*log (1-x/n) := by
    convert mul_le_mul_of_nonneg_left
      (log_lower (div_nonneg hy hn'.le) (sub_pos.mp hp)) (by positivity : 0 ≤ ((n:ℝ)+1)/2) using 1
    unfold slack
    field_simp
    ring
  rw [lowerPower,Real.rpow_def_of_pos hp,mul_comm (log _)]
  calc
    _ ≤ exp (-x/2)*exp (-slack N x) :=
      mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (-slack N x)]) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith only [hs,he])

lemma power_cell {N : ℝ} (hN : 0 < N) (hNn : N ≤ n) (hb : B < N)
    (hb₀ : 0 ≤ B) (hx : x ∈ Icc (0:ℝ) 1) :
    lowerPower N (B*x) ≤ power n B x :=
  power_lower hN hNn (mul_nonneg hb₀ hx.1) ((mul_le_of_le_one_right hb₀ hx.2).trans_lt hb)

/-! Tilted-mean lower bound for the cap hazard. -/
private lemma mean_tilt {m : ℝ} (hm : 2 < m) (ht : t ∈ unitI) (ht₀ : 0 ≤ t) :
    SignedTangent.J 1 (m+1) t * q 1 m t ≤ SignedTangent.J 1 m t * q 1 (m+1) t := by
  have ht' : t ∈ band 1 := by simpa [band] using ht
  have hq := q_pos zero_lt_one hm ht'
  have hj := J_pos zero_lt_one hm ht'
  let μ := SignedTangent.J 1 m t / q 1 m t
  let c := √(1-μ^2)
  have hp : 0 ≤ μ := (div_pos hj hq).le
  have hf := f_cont 1 hm
  have hg := f_cont 1 (by linarith : 2 < m+1)
  have h₁ : Continuous (fun x => (x-μ)*f 1 (m+1) x) := by fun_prop
  have h₂ : Continuous (fun x => c*((x-μ)*f 1 m x)) := by fun_prop
  have hl : (∫ x in t..1, (x-μ)*f 1 (m+1) x) ≤ ∫ x in t..1, c*((x-μ)*f 1 m x) := by
    apply intervalIntegral.integral_mono_on ht.2.le (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
    intro x hx
    have hr := unit_sq (show x ∈ Icc (-1:ℝ) 1 from ⟨ht.1.le.trans hx.1,hx.2⟩)
    have he : f 1 (m+1) x = √(1-x^2)*f 1 m x := by
      unfold f rad
      rw [sqrt_eq_rpow,show (m+1-2)/2 = 1/2+(m-2)/2 by ring,
        Real.rpow_add_of_nonneg hr (by norm_num) (by linarith)]
    rw [he,mul_left_comm (x-μ)]
    have hfe : 0 ≤ f 1 m x := Real.rpow_nonneg hr _
    have hx₀ := ht₀.trans hx.1
    rcases le_total x μ with hu|hu
    · exact mul_le_mul_of_nonpos_right (sqrt_le_sqrt (sub_le_sub_left
        (pow_le_pow_left₀ hx₀ hu 2) _)) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hfe)
    exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (sub_le_sub_left
      (pow_le_pow_left₀ hp hu 2) _)) (mul_nonneg (sub_nonneg.mpr hu) hfe)
  have eval (k : ℝ) (hk : 2 < k) : (∫ x in t..1, (x-μ)*f 1 k x) =
      SignedTangent.J 1 k t - μ*q 1 k t := by
    have hc := f_cont 1 hk
    have he := J_integral zero_lt_one hk ht'
    rw [sqrt_one] at he
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub ((continuous_id'.fun_mul hc).intervalIntegrable _ _)
      ((continuous_const.fun_mul hc).intervalIntegrable _ _),he,intervalIntegral.integral_const_mul,
      q,sqrt_one]
  rw [intervalIntegral.integral_const_mul,eval m hm,eval (m+1) (by linarith),
    show μ*q 1 m t = SignedTangent.J 1 m t from div_mul_cancel₀ _ hq.ne',sub_self,mul_zero,
    sub_nonpos] at hl
  unfold μ at hl
  rw [div_mul_eq_mul_div,le_div_iff₀ hq] at hl
  exact hl

include hn

private lemma scale_R {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    √(n:ℝ) * R n n (√(n:ℝ)*x) = R 1 n x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hs := sqrt_pos.mpr hp
  have hf (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) :
      f n n (√(n:ℝ)*z) = (n:ℝ)^(((n:ℝ)-2)/2)*f 1 n z := by
    unfold f rad
    rw [mul_pow,sq_sqrt hp.le,show (n:ℝ)-n*z^2 = n*(1-z^2) by ring,
      mul_rpow hp.le (unit_sq hz)]
  have he : (∫ z in x..1, f n n (√(n:ℝ)*z)) = (n:ℝ)^(((n:ℝ)-2)/2)*q 1 n x := by
    rw [q,sqrt_one,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    exact fun z hz => hf z ⟨hx.1.trans hz.1,hz.2⟩
  rw [intervalIntegral.integral_comp_mul_left _ hs.ne',smul_eq_mul,mul_one] at he
  have hq : q n n (√(n:ℝ)*x) = √(n:ℝ)*((n:ℝ)^(((n:ℝ)-2)/2)*q 1 n x) := by
    rw [← he,mul_inv_cancel_left₀ hs.ne']; rfl
  rw [R,R,hq,SignedTangent.J,SignedTangent.J,hf x hx,rad,rad,mul_pow,sq_sqrt hp.le,
    show (n:ℝ)-n*x^2 = n*(1-x^2) by ring,← mul_div_assoc,← mul_assoc,← sq,sq_sqrt hp.le]
  have hpow := Real.rpow_pos_of_pos hp (((n:ℝ)-2)/2)
  field_simp

/-- A lower endpoint for the hazard from the tilted mean. -/
theorem hazard_lower {T K : ℝ} (ht : t ∈ unitI) (ht₀ : 0 ≤ t) (hT : T ∈ band n)
    (he : t = T/√(n:ℝ)) (hk : 1 < K) (hroot : H n T = K*L n T) :
    (p^2*K/(n*(K-1)))*t^2 ≤ hazard n t := by
  have hp : 0 < (n:ℝ) := by linarith
  have hs := sqrt_pos.mpr hp
  have hm : 2 < p := by linarith
  have ht' : t ∈ band 1 := by simpa [band] using ht
  have hq := q_pos zero_lt_one hm ht'
  have hj := J_pos zero_lt_one (by linarith : 2 < (n:ℝ)) ht'
  have hp' : 0 < p := by linarith
  have h₁ : 0 < K-1 := by linarith
  have h₂ := root_eq (by linarith : 3 < (n:ℝ)) hT hroot
  have h₃ : K*t*R 1 n t = n*(K-1)/p := by
    rw [← scale_R hn (Ioo_subset_Icc_self ht),he,mul_div_cancel₀ _ hs.ne']
    convert h₂ using 1
    field_simp
  rw [R,← mul_div_assoc,div_eq_div_iff hj.ne' hp'.ne'] at h₃
  have hh := mean_tilt hm ht ht₀
  rw [sub_add_cancel] at hh
  have hi := mul_le_mul_of_nonneg_right hh (mul_nonneg (mul_nonneg hp.le h₁.le) ht₀)
  have hq' := q_pos zero_lt_one (by linarith : 2 < (n:ℝ)) ht'
  rw [hazard,tail,max_eq_right ht.1.le,min_eq_right ht.2.le,dens]
  have hn' := norm₁ hn
  rw [show SignedTangent.J 1 p t = (1-t^2)*f 1 p t/p by rfl] at hi
  field_simp
  field_simp at hi
  apply le_of_mul_le_mul_left _ hq'
  linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg hp.le h₁.le),
    congrArg (fun y => p*t*q 1 p t*y) h₃]

/-- The dimension-independent mesh on `[0,1]` and the scalar comparisons
needed for a frame bound. The endpoint values in the two branches of C
are the only transverse cap probabilities. -/
structure Check (n : ℕ) (d t h l r a P K B e R penalty : ℝ) where
  mesh : Mesh 0 1
  C : ℕ → ℝ
  N : ℝ
  right : ℝ
  Rf : ℝ
  hf : ℝ
  Jf : ℝ
  Lc : ℝ
  Cf : ℝ
  Tf : ℝ
  base : B < N
  dim : N ≤ n
  ell : e ≤ right
  Rf_lo : 1 ≤ Rf
  Rf_hi : Rf ≤ weight d t
  hf_lo : 0 ≤ hf
  hf_hi : hf ≤ ((n:ℝ)-1)^2*K/(n^2*(K-1))
  left_sign : 0 ≤ l^2-r^2/((n:ℝ)-1)
  E_pos : ∀ i < mesh.size, 0 ≤ lowerPower N (B*mesh.node (i+1))
  corr : ∀ i < mesh.size, 0 ≤ C i ∧
    C i ≤ (1-P)*cap (n-1) (argument n B e (mesh.node i)) ∧
    C i ≤ P*(1/2-cap (n-1) (argument n B e (mesh.node (i+1))))
  benefit : Jf ≤ Rf*hf*B/2 * lowerSum mesh a B right
    (fun i => lowerPower N (B*mesh.node (i+1))) C
  clipping : Lbound n d t h ((((n:ℝ)-1)^2*K/(n*(K-1)))*t^2) ≤ Lc
  pair : Cbound n d t h r ≤ Cf
  trace : Tbound n d l r ((((n:ℝ)-1)^2*K/(n*(K-1)))*t^2) ≤ Tf
  balance : (1+a)*n*R ≤ n*Jf - ((1-P)*Tf+Cf+a*Lc)
  price : 1-P+a ≤ (1+a)*penalty

include z st
variable {K T R₀ penalty : ℝ}

theorem Check.intensity (c : Check n d t h l r a P K B e R₀ penalty)
    (hT : T ∈ band n) (he : t = T/√(n:ℝ)) (hk : 1 < K) (hroot : H n T = K*L n T)
    (hs : s ∈ Ioo (0:ℝ) 1) : SignedIntensity.Test n d t h a P l r s R₀ penalty := by
  have hh := hazard_lower hn (ht_unit z) z.start hT he hk hroot
  have hq := (mass_pos hn (ht_unit z)).le
  have hn' : 0 < (n:ℝ) := by linarith
  have ht := st.start
  have hf : c.hf ≤ hazard n t / (n*t^2) := by
    refine c.hf_hi.trans ?_
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ hh
    have hK : 0 < K-1 := by linarith
    field_simp
    exact le_rfl
  have hE (i : ℕ) (hi : i < c.mesh.size) :
      0 ≤ lowerPower c.N (B*c.mesh.node (i+1)) ∧
      lowerPower c.N (B*c.mesh.node (i+1)) ≤ power n B (c.mesh.node (i+1)) :=
    ⟨c.E_pos i hi,power_cell (st.positive.trans c.base) c.dim c.base st.positive.le
      (mesh_nodes c.mesh hi).2⟩
  have hj := scaled_diagonal hn z st c.mesh c.Rf_lo c.Rf_hi c.hf_lo hf c.ell hE c.corr
  exact of_budgets z.sign z.prob.2.le hq
    ((mul_le_mul_of_nonneg_right c.benefit hq).trans hj)
    ((clipping_budget hn z hh).trans (mul_le_mul_of_nonneg_right c.clipping hq))
    ((pair_budget hn z hs).trans (mul_le_mul_of_nonneg_right c.pair hq))
    ((trace_budget hn z c.left_sign hh).trans (mul_le_mul_of_nonneg_right c.trace hq))
    c.balance c.price

def Check.frame (c : Check n d t h l r a P K B e R₀ penalty) (hn : 6 < (n:ℝ))
    (z : Parameters d t h a P l r) (st : Strip n t h B e)
    (hT : T ∈ band n) (he : t = T/√(n:ℝ)) (hk : 1 < K) (hroot : H n T = K*L n T) :
    SignedFrame.Test n d t R₀ penalty :=
  ⟨a,P,h,l,r,z.sign,z.prob,z.clip,z.stop.le,z.circle,z.left,z.right,z.level,
    fun _ hs _ => c.intensity hn z st hT he hk hroot hs⟩

end SphericalCovering.SignedUniform
