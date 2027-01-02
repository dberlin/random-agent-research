module

public import ExteriorConeCurvature
public import ExteriorC14Tail
import all ExteriorC14
import all ExteriorC14Tail
import Mathlib.Analysis.Calculus.LHopital

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.MomentModel
open C14 Diagonal SignedTangent Real Set Filter Topology Finset

/-! Middle-interval moments. We use the same polynomial through degree 361
for the value and both divided differences. The alternating-series estimate
on the positive half-band does not apply on the left; instead, compare the
Taylor remainder with the one at −5 and sum a two-step majorant. -/

variable {n m j k d : ℕ} {x a K T : ℝ} {s : Strip}

private def err (n m j k : ℕ) (x : ℝ) := moment n x m j - series n m j k x

private lemma err_deriv (hn : 41 ≤ (n:ℝ)) (hj : j ≤ m) (hx : x ∈ band n) (k : ℕ) :
    HasDerivAt (err n m j (k+1)) (-factor n m * err n (m+2) (j+1) k x) x := by
  refine ((moment_deriv (by linarith) hx hj).sub (series_deriv n m j k x)).congr_deriv ?_
  rw [err,mul_sub]
  rfl

private lemma inside (hn : 41 ≤ (n:ℝ)) (hx : x ∈ Icc (-5:ℝ) 5) : x ∈ band n := by
  have h : 5 < √(n:ℝ) := Real.lt_sqrt_of_sq_lt (by linarith)
  exact ⟨by linarith [hx.1],hx.2.trans_lt h⟩

private lemma scaled (hn : 41 ≤ (n:ℝ)) (hj : j ≤ m) (hx : |x| ≤ 3.25)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |err n m j k (x*t)| ≤ (0.65:ℝ)^k * err n m j k (-5*t) := by
  have hi (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      -5*u ∈ Icc (-5:ℝ) 5 ∧ x*u ∈ Icc (-5:ℝ) 5 ∧ -5*u ≤ x*u := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    have h₃ := mul_le_mul_of_nonneg_right h₁ hu.1
    have h₄ := mul_le_mul_of_nonneg_right h₂ hu.1
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith [hu.1,hu.2]
  induction k generalizing t m j with
  | zero =>
    obtain ⟨ha,hb,hle⟩ := hi t ht
    have hd (u : ℝ) (hu : u ∈ Icc (-5:ℝ) 5) :=
      moment_deriv (by linarith : 3 < (n:ℝ)) (inside hn hu) hj
    simp only [err,series,range_zero,sum_empty,sub_zero,pow_zero,one_mul,
      abs_of_nonneg (moment_nonneg (by linarith) (inside hn hb) m j)]
    apply antitoneOn_of_deriv_nonpos (convex_Icc (-5:ℝ) 5)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_) ha hb hle
    rw [(hd u (interior_subset hu)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (factor_pos n m).le)
      (moment_nonneg (by linarith) (inside hn (interior_subset hu)) _ _)
  | succ k ih =>
    have hs := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
    have lin (c u : ℝ) : HasDerivAt (fun v => c*v) c u :=
      ((hasDerivAt_id' u).const_mul c).congr_deriv (mul_one _)
    apply C14.sub_bound (f := fun u => err n m j (k+1) (x*u))
      (g := fun u => 0.65^(k+1)*err n m j (k+1) (-5*u))
      (a := fun u => -factor n m * err n (m+2) (j+1) k (x*u) * x)
      (b := fun u => 0.65^(k+1)*(-factor n m * err n (m+2) (j+1) k (-5*u) * -5)) ht.1
      (fun u hu => (err_deriv hn hj (inside hn (hi u (hs hu)).2.1) k).comp u (lin x u))
      (fun u hu => ((err_deriv hn hj (inside hn (hi u (hs hu)).1) k).comp u
        (lin (-5) u)).const_mul _)
    · intro u hu
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos (factor_pos n m),pow_succ]
      have h := ih (show j+1 ≤ m+2 by omega) (hs hu)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h (factor_pos n m).le) hx
        (abs_nonneg _) (mul_nonneg (factor_pos n m).le ((abs_nonneg _).trans h))).trans_eq
          (by ring)
    simp [err,series,sum_range_succ',coef]

private lemma vanishes (hn : 41 ≤ (n:ℝ)) (hj : j ≤ m) (hx : |x| ≤ 3.25) :
    Tendsto (fun l => |err n m j l x|) atTop (𝓝 0) := by
  have hc (m j l : ℕ) : 0 ≤ coef n m j l * (-5:ℝ)^l := by
    induction l generalizing m j with
    | zero =>
      rw [coef,pow_zero,mul_one]
      exact moment_nonneg (by linarith) (inside hn ⟨by norm_num,by norm_num⟩) _ _
    | succ l ih =>
      rw [coef,pow_succ,show -factor n m * coef n (m+2) (j+1) l / ((l:ℝ)+1) *
          ((-5:ℝ)^l * -5) = (5*factor n m/((l:ℝ)+1))*(coef n (m+2) (j+1) l*(-5:ℝ)^l)
          by ring]
      exact mul_nonneg (by have := factor_pos n m; positivity) (ih _ _)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.65)
    (by norm_num)).mul_const (moment n (-5) m j)
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => abs_nonneg _) (fun l => ?_) ht
  have h := scaled hn hj hx l (right_mem_Icc.mpr zero_le_one)
  rw [mul_one,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Finset.sum_nonneg
    (fun i _ => hc m j i))) (by positivity))

set_option maxRecDepth 4000 in
private theorem numeric : C14.top 180 * 65^360 * 10^29 ≤ C14.bot 180 * 42^360 := by
  decide +kernel

private lemma even_bound (hn : 41 ≤ (n:ℝ)) (hd : d ≤ 29) (hj : j ≤ 29) :
    radius n (d+j) j 360 3.25 ≤ 1/10^29 := by
  have h := C14.radius_bound hn hd hj 180 (by norm_num : (0:ℝ) ≤ 2.1) le_rfl
  have hb : 0 < (C14.bot 180:ℝ) := by exact_mod_cast C14.bot_pos 180
  have hnum : (C14.top 180:ℝ) * 65^360 * 10^29 ≤ (C14.bot 180:ℝ) * 42^360 := by
    exact_mod_cast numeric
  calc
    _ = radius n (d+j) j (2*180) 2.1 * (65/42)^360 := by
      rw [radius,radius,show 2*180 = 360 by rfl,mul_assoc,← mul_pow]
      norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (65/42)^360)).trans (by
      rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact hnum)

private lemma ratio_bound (hn : 41 ≤ (n:ℝ)) (hd : d ≤ 29) (hj : j ≤ 29) (hk : 360 ≤ k) :
    |(ratio (invDim n) d j k:ℝ)| * 3.25^2 ≤ 1/2 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hd' : (d:ℝ) ≤ 29 := by exact_mod_cast hd
  have hj' : (j:ℝ) ≤ 29 := by exact_mod_cast hj
  have hk' : 360 ≤ (k:ℝ) := by exact_mod_cast hk
  unfold ratio invDim
  push_cast
  have ha : 0 ≤ 1+((d:ℝ)+k-1)*(1/(n:ℝ)) := by field_simp; linarith
  have hb : 1+((d:ℝ)+k-1)*(1/(n:ℝ)) ≤ ((k:ℝ)+69)/41 := by
    field_simp
    linarith only [hd',hn,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) k)]
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul hb (show (j:ℝ)+k+1 ≤ k+30 by linarith) (by positivity) (by positivity))
    (by positivity)) (sq_nonneg _)).trans ?_
  field_simp
  nlinarith only [hk',sq_nonneg ((k:ℝ)-360)]

private lemma halves (hn : 41 ≤ (n:ℝ)) (hd : d ≤ 29) (hj : j ≤ 29) (hk : 360 ≤ k) :
    2*radius n (d+j) j (k+2) 3.25 ≤ radius n (d+j) j k 3.25 := by
  rw [radius,coef_step (by linarith),abs_mul,pow_add]
  have h := mul_le_mul_of_nonneg_right (ratio_bound hn hd hj hk)
    (show 0 ≤ radius n (d+j) j k 3.25 by unfold radius; positivity)
  unfold radius at *
  linarith only [h]

private lemma factor_le (hn : 41 ≤ (n:ℝ)) (hm : m ≤ 29) : factor n m ≤ 2 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hm' : (m:ℝ) ≤ 29 := by exact_mod_cast hm
  unfold factor
  field_simp
  linarith

private lemma start (hn : 41 ≤ (n:ℝ)) (hd : d ≤ 28) (hj : j ≤ 28) (hm : d+j ≤ 29) :
    radius n (d+j) j 360 3.25 + radius n (d+j) j 361 3.25 ≤ 2/10^29 := by
  have he := even_bound hn (by omega : d ≤ 29) (by omega : j ≤ 29)
  have ho := even_bound hn (by omega : d+1 ≤ 29) (by omega : j+1 ≤ 29)
  rw [show d+1+(j+1) = d+j+2 by omega] at ho
  have hh := mul_le_mul (factor_le hn hm) ho (by unfold radius; positivity) (by norm_num)
  change radius n (d+j) j 360 3.25 + |coef n (d+j) j (360+1)| * 3.25^(360+1) ≤ _
  rw [coef,abs_div,abs_mul,abs_neg,abs_of_pos (factor_pos _ _),
    abs_of_pos (by positivity : 0 < ((360:ℕ):ℝ)+1),pow_succ]
  refine le_trans (b := 1/10^29 + 1/10^29) (add_le_add he ?_) (by norm_num)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hh
    (by norm_num : (0:ℝ) ≤ 3.25/361)).trans (by norm_num))
  unfold radius
  push_cast
  generalize (3.25:ℝ)^360 = z
  ring

/-- Two successive radii pay for the entire tail, with a factor two for
geometric decay. The potential drops by at least the next omitted term. -/
private lemma tail (hn : 41 ≤ (n:ℝ)) (hm : m ≤ 29) (hj : j ≤ m) (hd : m-j ≤ 28)
    (hj' : j ≤ 28) (hx : |x| ≤ 3.25) (hk : 360 ≤ k) :
    |err n m j k x| ≤ 4/10^29 := by
  let A := fun l => radius n m j l 3.25
  let B := fun l => 2*(A l+A (l+1))
  have pos (l : ℕ) : 0 ≤ A l := by unfold A radius; positivity
  have drop (l : ℕ) (hl : 360 ≤ l) : A l+B (l+1) ≤ B l := by
    have h := halves hn (by omega : m-j ≤ 29) (by omega : j ≤ 29) hl
    rw [Nat.sub_add_cancel hj] at h
    change 2*A (l+2) ≤ A l at h
    unfold B
    linarith only [h]
  have hstart : B k ≤ 4/10^29 := by
    induction k, hk using Nat.le_induction with
    | base =>
      have h := start hn hd hj' (by omega)
      rw [Nat.sub_add_cancel hj] at h
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
    | succ l hl ih => linarith only [drop l hl,pos l,ih]
  have hstep (l : ℕ) : |err n m j l x| ≤ A l+|err n m j (l+1) x| := by
    rw [show err n m j l x = coef n m j l*x^l + err n m j (l+1) x by
      rw [err,err,series,series,sum_range_succ]; ring]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)
  have hmove (l : ℕ) (hl : k ≤ l) : |err n m j k x|-B k ≤ |err n m j l x|-B l := by
    induction l, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ l hl ih => linarith only [ih,hstep l,drop l (hk.trans hl)]
  have hlim : |err n m j k x|-B k ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (vanishes hn hj hx)
    filter_upwards [eventually_ge_atTop k] with l hl
    exact (hmove l hl).trans (sub_le_self _ (mul_nonneg (by norm_num) (add_nonneg (pos _) (pos _))))
  linarith only [hlim,hstart]

/-- At a repeated node the second divided difference is half the second
derivative. Only differentiability of the first derivative at the node
is needed, not a bound on a third derivative. -/
lemma diffAt_deriv {f : ℝ → ℝ} (hd : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ f y)
    (hdd : DifferentiableAt ℝ (deriv f) a) :
    HasDerivAt (diffAt a f) (deriv (deriv f) a / 2) a := by
  let P := fun y => f y - f a - (y-a)*deriv f a
  let Q := fun y => (y-a)^2
  have hp (y : ℝ) (hy : DifferentiableAt ℝ f y) :
      HasDerivAt P (deriv f y - deriv f a) y := by
    exact ((hy.hasDerivAt.sub_const (f a)).sub
      (((hasDerivAt_id' y).sub_const a).mul_const (deriv f a))).congr_deriv (by ring)
  have hq (y : ℝ) : HasDerivAt Q (2*(y-a)) y := by
    simpa using! (((hasDerivAt_id' y).sub_const a).pow 2)
  have hn : ∀ᶠ y in 𝓝[≠] a, y ≠ a := self_mem_nhdsWithin
  have ht : Tendsto (fun y => P y/Q y) (𝓝[≠] a) (𝓝 (deriv (deriv f) a/2)) := by
    apply HasDerivAt.lhopital_zero_nhdsNE
      (f' := fun y => deriv f y - deriv f a) (g' := fun y => 2*(y-a))
      (hd.filter_mono nhdsWithin_le_nhds |>.mono hp) (Eventually.of_forall hq)
      (hn.mono fun _ hy => mul_ne_zero (by norm_num) (sub_ne_zero.mpr hy))
    · have h := (hp a hd.self_of_nhds).continuousAt.tendsto
      rw [show P a = 0 by simp [P]] at h
      exact h.mono_left nhdsWithin_le_nhds
    · have h := (hq a).continuousAt.tendsto
      rw [show Q a = 0 by simp [Q]] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine ((hasDerivAt_iff_tendsto_slope.mp hdd.hasDerivAt).div_const 2).congr' ?_
    filter_upwards with y
    rw [slope_def_field,div_div,mul_comm (y-a)]
  rw [hasDerivAt_iff_tendsto_slope]
  refine ht.congr' ?_
  filter_upwards [hn] with y hy
  simp [slope_def_field,diffAt,hy,P,Q]
  field_simp

local notation "I" => Icc (-2.25:ℝ) 3.25

private lemma middle_abs (hx : x ∈ I) : |x| ≤ 3.25 :=
  abs_le.mpr ⟨by linarith [hx.1],hx.2⟩

private lemma middle_band (hn : 41 ≤ (n:ℝ)) (hx : x ∈ I) : x ∈ band n :=
  inside hn ⟨by linarith [hx.1],by linarith [hx.2]⟩

private lemma secant {f g : ℝ → ℝ} {b : ℝ}
    (hd : ∀ y ∈ I, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y)
    (h : ∀ y ∈ I, |deriv f y - deriv g y| ≤ b) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    ∃ y ∈ I, |y-a| ≤ |x-a| ∧ diffAt a f x - diffAt a g x = deriv f y - deriv g y ∧
      |diffAt a f x - diffAt a g x| ≤ b := by
  have mean (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) :
      ∃ y ∈ Ioo u v, deriv f y - deriv g y = ((f v-g v)-(f u-g u))/(v-u) := by
    have hs := Icc_subset_Icc hu.1 hv.2
    have hh (y : ℝ) (hy : y ∈ Icc u v) :=
      (hd y (hs hy)).1.hasDerivAt.sub (hd y (hs hy)).2.hasDerivAt
    exact exists_hasDerivAt_eq_slope (fun y => f y-g y) (fun y => deriv f y-deriv g y) huv
      (fun y hy => (hh y hy).continuousAt.continuousWithinAt)
      (fun y hy => hh y (Ioo_subset_Icc_self hy))
  have claim : ∃ y ∈ uIcc a x, diffAt a f x - diffAt a g x = deriv f y - deriv g y := by
    simp only [diffAt,ite_eq_right hne]
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · obtain ⟨y,hy,he⟩ := mean x a hx ha hlt
      refine ⟨y,by rw [Set.uIcc_comm,uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hy,?_⟩
      rw [he,← sub_div,← neg_div_neg_eq,neg_sub x a]
      ring
    obtain ⟨y,hy,he⟩ := mean a x ha hx hlt
    refine ⟨y,by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hy,?_⟩
    rw [he]
    ring
  obtain ⟨y,hy,he⟩ := claim
  have hy' := uIcc_subset_Icc ha hx hy
  exact ⟨y,hy',abs_sub_left_of_mem_uIcc hy,he,he.symm ▸ h y hy'⟩

/-- Convert two uniform derivative error bounds into error estimates for
the two divided differences, including their values on the diagonal. -/
lemma divided_bounds {f g : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (ha : a ∈ I) (hx : x ∈ I)
    (hd : ∀ y ∈ I, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y)
    (hnear : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y)
    (hdd : ∀ y ∈ I, DifferentiableAt ℝ (deriv f) y ∧ DifferentiableAt ℝ (deriv g) y)
    (h₁ : ∀ y ∈ I, |deriv f y - deriv g y| ≤ ε)
    (h₂ : ∀ y ∈ I, |deriv (deriv f) y - deriv (deriv g) y| ≤ ε) :
    |diffAt a f x - diffAt a g x| ≤ ε ∧
    |diffAt a (diffAt a f) x - diffAt a (diffAt a g) x| ≤ ε := by
  by_cases hne : x = a
  · subst x
    have hf := diffAt_deriv (hnear.mono fun _ h => h.1) (hdd a ha).1
    have hg := diffAt_deriv (hnear.mono fun _ h => h.2) (hdd a ha).2
    have same (F : ℝ → ℝ) : diffAt a F a = deriv F a := by simp [diffAt]
    rw [same,same,same,same,hf.deriv,hg.deriv,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact ⟨h₁ a ha,by linarith only [h₂ a ha,hε]⟩
  obtain ⟨y,hy,hyx,he,hb⟩ := secant hd h₁ ha hx hne
  refine ⟨hb,?_⟩
  have h := (convex_Icc (-2.25:ℝ) 3.25).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => deriv f u - deriv g u)
    (f' := fun u => deriv (deriv f) u - deriv (deriv g) u)
    (fun u hu => ((hdd u hu).1.hasDerivAt.sub (hdd u hu).2.hasDerivAt).hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact h₂ u hu) ha hy
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  have step (F : ℝ → ℝ) : diffAt a (diffAt a F) x = (diffAt a F x - deriv F a)/(x-a) := by
    simp [diffAt,hne]
  rw [step,step,← sub_div,sub_sub_sub_comm,he,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
  exact h.trans (mul_le_mul_of_nonneg_left hyx hε)

/-- Common, unshifted C14 model for all three outputs. In particular the
same polynomial can be translated and synthetically divided twice, with no
small denominator in the error bound even at a repeated axis node. -/
theorem uniform (hs : s.Covers n K) (hm : m ≤ 25) (hj : j ≤ m)
    (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (-2.25:ℝ) 3.25) :
    let f := fun y => moment n y m j
    let p := series n m j 362
    let D := diffAt (axis n K T)
    |f x - p x| ≤ 1/10^24 ∧ |D f x - D p x| ≤ 1/10^24 ∧
      |D (D f) x - D (D p) x| ≤ 1/10^24 := by
  intro f p D
  have hn := hs.1
  obtain ⟨hb,hb'⟩ := Axis.speed_bounds hs
  have hu := hb'.trans (by cases s <;> norm_num [Axis.cut] : Axis.cut s ≤ 2.1)
  have ha : axis n K T ∈ I := ⟨(by norm_num : (-2.25:ℝ) ≤ 0).trans (axis_band hs hT).1,
    (mul_le_of_le_one_right hb hT.2).trans (hu.trans (by norm_num))⟩
  have hd (y : ℝ) (hy : y ∈ band n) : DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ p y :=
    ⟨(moment_deriv (by linarith) hy hj).differentiableAt,(series_deriv n m j 361 y).differentiableAt⟩
  have hd' (y : ℝ) (hy : y ∈ band n) :
      HasDerivAt (deriv f) (factor n m * factor n (m+2) * moment n y (m+4) (j+2)) y ∧
      HasDerivAt (deriv p) (factor n m * factor n (m+2) * series n (m+4) (j+2) 360 y) y := by
    constructor
    · have h := moment_deriv (by linarith : 3 < (n:ℝ)) hy (show j+1 ≤ m+2 by omega)
      refine ((h.const_mul (-factor n m)).congr_deriv ?_).congr_of_eventuallyEq ?_
      · unfold factor
        ring
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with u hu'
      exact (moment_deriv (by linarith) hu' hj).deriv
    refine (((series_deriv n (m+2) (j+1) 360 y).const_mul (-factor n m)).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun u => (series_deriv n m j 361 u).deriv)
  have hai := (axis_band hs hT).2
  refine ⟨(tail hn (by omega) hj (by omega) (by omega) (middle_abs hx)
    (by decide : 360 ≤ 362)).trans (by norm_num),divided_bounds (by norm_num) ha hx
      (fun y hy => hd y (middle_band hn hy))
      (by filter_upwards [Ioo_mem_nhds hai.1 hai.2] with y hy; exact hd y hy)
      (fun y hy => ⟨(hd' y (middle_band hn hy)).1.differentiableAt,
        (hd' y (middle_band hn hy)).2.differentiableAt⟩) ?_ ?_⟩
  · intro y hy
    have h := tail hn (by omega : m+2 ≤ 29) (by omega : j+1 ≤ m+2) (by omega) (by omega)
      (middle_abs hy) (by decide : 360 ≤ 361)
    have e := err_deriv hn hj (middle_band hn hy) 361
    rw [show deriv f y - deriv p y = -factor n m * err n (m+2) (j+1) 361 y from
      ((hd y (middle_band hn hy)).1.hasDerivAt.sub (hd y (middle_band hn hy)).2.hasDerivAt).unique e,
      abs_mul,abs_neg,abs_of_pos (factor_pos _ _)]
    exact (mul_le_mul (factor_le hn (by omega : m ≤ 29)) h (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  intro y hy
  obtain ⟨hf,hp⟩ := hd' y (middle_band hn hy)
  rw [hf.deriv,hp.deriv,← mul_sub,abs_mul,abs_of_pos (mul_pos (factor_pos _ _) (factor_pos _ _))]
  have h := tail hn (by omega : m+4 ≤ 29) (by omega : j+2 ≤ m+4) (by omega) (by omega)
    (middle_abs hy) le_rfl
  exact (mul_le_mul (mul_le_mul (factor_le hn (by omega : m ≤ 29))
    (factor_le hn (by omega : m+2 ≤ 29)) (factor_pos _ _).le (by norm_num)) h
      (abs_nonneg _) (by norm_num)).trans (by norm_num)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.MomentModel
