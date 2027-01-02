module

public import ExteriorC14
public import AngularRootDiffError
import ExteriorConeCellPrice
import all ExteriorC14
import all ExteriorConeMomentModel

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set SignedTangent ConeTransfer MeasureTheory Exterior Exterior.Diagonal Exterior.C14
open Exterior.C16.Cone Exterior.C16.Cone.MomentModel Finset

variable {m j k : ℕ} {x : ℝ}
local notation "I" => Icc (-3.5 : ℝ) 3.5

private lemma ref_band {u : ℝ} (hu : u ∈ Icc (-5:ℝ) 5) : u ∈ band (↑(46:ℕ):ℝ) :=
  MomentModel.inside (by norm_num) hu

/-- Comparing the quadratic denominator to a quarter of its value at the
origin controls both the weight and the two compact moment coordinates. -/
private lemma ref_moment (hm : m ≤ 37) (hj : j ≤ m) : moment 46 (-5) m j ≤ 10^65 := by
  have hn : 3 < (↑(46:ℕ):ℝ) := by norm_num
  have hb := ref_band (u := -5) ⟨le_rfl,by norm_num⟩
  have h₀ := ref_band (u := 0) ⟨by norm_num,by norm_num⟩
  have hi : IntegrableOn (angularKernel 46 0) (Ioi 0) :=
    Integrable.of_integral_ne_zero (mass_pos_ray hn h₀).ne'
  have h := Diagonal.integrable hn hb (f := fun z => z.2^j*z.1^(m-j)) (by fun_prop)
  have h' : IntegrableOn (fun y => y^j * angularZ 46 (-5) y^m * angularKernel 46 (-5) y)
      (Ioi 0) := h.congr_fun (fun y _ => by
    dsimp only
    rw [mul_pow,mul_assoc (y^j),← pow_add,Nat.add_sub_of_le hj]) measurableSet_Ioi
  refine le_trans (b := (14^37*4^23)*angularM 46 0) ?_ (by
    linarith only [Left.mass (n := 46) (by norm_num)])
  rw [moment,angularM,← integral_const_mul]
  apply integral_mono_ae h' (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  let v := 1 + (2*(-5)*y+y^2)/(46:ℝ)
  have hv : (1 + y^2/46)/4 ≤ v := by unfold v; linarith only [sq_nonneg (3*y-20)]
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hz : 0 ≤ angularZ 46 (-5) y := inv_nonneg.mpr (sqrt_nonneg _)
  have hcoords (a : ℝ) (ha : a^2 ≤ 14^2*v) : a * angularZ 46 (-5) y ≤ 14 := by
    rw [angularZ,Nat.cast_ofNat,← div_eq_mul_inv,div_le_iff₀ (sqrt_pos.mpr hv')]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hv'.le]
    exact ha
  have hz' : angularZ 46 (-5) y ≤ 14 := by
    simpa only [one_mul] using hcoords 1 (by linarith only [hv,sq_nonneg y])
  have hco := hcoords y (by linarith only [hv,sq_nonneg y])
  have hp : y^j * angularZ 46 (-5) y^m ≤ 14^37 := by
    have hprod := mul_le_mul (pow_le_pow_left₀ (mul_nonneg hy'.le hz) hco j)
      (pow_le_pow_left₀ hz hz' (m-j)) (by positivity) (by positivity)
    rw [mul_pow,mul_assoc (y^j),← pow_add,← pow_add,Nat.add_sub_of_le hj] at hprod
    exact hprod.trans (pow_le_pow_right₀ (by norm_num) hm)
  have hk : angularKernel 46 (-5) y ≤ 4^23*angularKernel 46 0 y := by
    simp only [angularKernel,Nat.cast_ofNat,mul_zero,zero_mul,zero_add]
    refine (rpow_le_rpow_of_nonpos (by positivity) hv (by norm_num : -(46:ℝ)/2 ≤ 0)).trans_eq ?_
    rw [show -(46:ℝ)/2 = -((23:ℕ):ℝ) by norm_num,rpow_neg (by positivity),
      rpow_neg (by positivity),rpow_natCast,rpow_natCast,div_pow,inv_div,div_eq_mul_inv]
  rw [mul_assoc (14^37)]
  exact mul_le_mul hp hk (by unfold angularKernel; push_cast; exact rpow_nonneg hv'.le _) (by norm_num)

/-- Control the remainder by its value on the negative reference ray.
Differentiation raises both moment indices but removes one Taylor term. -/
private lemma compare_ref (hx : x ∈ I) (hj : j ≤ m) (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    |err 46 m j k (x*t)| ≤ 0.7^k * err 46 m j k (-5*t) := by
  have hn : 41 ≤ (↑(46:ℕ):ℝ) := by norm_num
  have hi (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      -5*u ∈ Icc (-5:ℝ) 5 ∧ x*u ∈ Icc (-5:ℝ) 5 ∧ -5*u ≤ x*u := by
    have hl := mul_le_mul_of_nonneg_right hx.1 hu.1
    have hr := mul_le_mul_of_nonneg_right hx.2 hu.1
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith [hu.1,hu.2]
  induction k generalizing t m j with
  | zero =>
    obtain ⟨ha,hb,hle⟩ := hi t ht
    have hd (u : ℝ) (hu : u ∈ Icc (-5:ℝ) 5) := moment_deriv (by norm_num) (ref_band hu) hj
    simp only [err,series,range_zero,sum_empty,sub_zero,pow_zero,one_mul,
      abs_of_nonneg (moment_nonneg (by norm_num) (ref_band hb) m j)]
    apply antitoneOn_of_deriv_nonpos (convex_Icc (-5:ℝ) 5)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_) ha hb hle
    rw [(hd u (interior_subset hu)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (factor_pos 46 m).le)
      (moment_nonneg (by norm_num) (ref_band (interior_subset hu)) _ _)
  | succ k ih =>
    have hs := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
    have lin (c u : ℝ) : HasDerivAt (fun v => c*v) c u :=
      ((hasDerivAt_id' u).const_mul c).congr_deriv (mul_one _)
    apply C14.sub_bound (f := fun u => err 46 m j (k+1) (x*u))
      (g := fun u => 0.7^(k+1)*err 46 m j (k+1) (-5*u))
      (a := fun u => -factor 46 m * err 46 (m+2) (j+1) k (x*u) * x)
      (b := fun u => 0.7^(k+1)*(-factor 46 m * err 46 (m+2) (j+1) k (-5*u) * -5)) ht.1
      (fun u hu => (err_deriv hn hj (ref_band (hi u (hs hu)).2.1) k).comp u (lin x u))
      (fun u hu => ((err_deriv hn hj (ref_band (hi u (hs hu)).1) k).comp u
        (lin (-5) u)).const_mul _)
    · intro u hu
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos (factor_pos 46 m),pow_succ]
      have h := ih (show j+1 ≤ m+2 by omega) (hs hu)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h (factor_pos 46 m).le) (abs_le.mpr hx)
        (abs_nonneg _) (mul_nonneg (factor_pos 46 m).le ((abs_nonneg _).trans h))).trans_eq
          (by ring)
    simp [err,series,sum_range_succ',coef]

private lemma small (hx : x ∈ I) (hm : m ≤ 37) (hj : j ≤ m) (hk : 1120 ≤ k) :
    |err 46 m j k x| ≤ 1/10^102 := by
  have hc (m j l : ℕ) : 0 ≤ coef 46 m j l * (-5:ℝ)^l := by
    induction l generalizing m j with
    | zero =>
      rw [coef,pow_zero,mul_one]
      exact moment_nonneg (by norm_num) (ref_band ⟨by norm_num,by norm_num⟩) _ _
    | succ l ih =>
      rw [coef,pow_succ,show -factor 46 m * coef 46 (m+2) (j+1) l / ((l:ℝ)+1) *
          ((-5:ℝ)^l * -5) = (5*factor 46 m/((l:ℝ)+1))*(coef 46 (m+2) (j+1) l*(-5:ℝ)^l)
          by ring]
      exact mul_nonneg (by have := factor_pos 46 m; positivity) (ih _ _)
  have h := compare_ref hx hj k (right_mem_Icc.mpr zero_le_one)
  rw [mul_one,mul_one] at h
  have he : err 46 m j k (-5) ≤ 10^65 := (sub_le_self _ (Finset.sum_nonneg
    (fun i _ => hc m j i))).trans (ref_moment hm hj)
  refine h.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  have h₀ : (0.7:ℝ)^160 ≤ 1/10^24 := by norm_num
  have hp := pow_le_pow_left₀ (by positivity) h₀ 7
  rw [← pow_mul] at hp
  exact (mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.7)
    (by norm_num) hk).trans hp) (by positivity : (0:ℝ) ≤ 10^65)).trans (by norm_num)

private lemma factor_bound (hm : m ≤ 35) : factor 46 m ≤ 2 := by
  have hm' : (m:ℝ) ≤ 35 := by exact_mod_cast hm
  unfold factor
  push_cast
  linarith

private lemma second_tail (hj : j ≤ m) (hx : x ∈ I) :
    HasDerivAt (deriv (err 46 m j 1122))
      (-factor 46 m * (-factor 46 (m+2) * err 46 (m+4) (j+2) 1120 x)) x := by
  have hn : 41 ≤ (↑(46:ℕ):ℝ) := by norm_num
  have hb := ref_band (u := x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ((err_deriv hn (show j+1 ≤ m+2 by omega) hb 1120).const_mul
    (-factor 46 m)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hb.1 hb.2] with y hy
  exact (err_deriv hn hj hy 1121).deriv

/-- Absolute estimates, including negative arguments, for the common
1122-term model and its first two derivatives. -/
theorem middle_tail (hm : m ≤ 33) (hj : j ≤ m) (hx : x ∈ I) :
    let f := fun u => moment 46 u m j - series 46 m j 1122 u
    |f x| ≤ 1/10^100 ∧ |deriv f x| ≤ 1/10^100 ∧ |deriv (deriv f) x| ≤ 1/10^100 := by
  have hb := ref_band (u := x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h₁ := err_deriv (by norm_num) hj hb 1121
  have h₂ := second_tail hj hx
  change |err 46 m j 1122 x| ≤ _ ∧ |deriv (err 46 m j (1121+1)) x| ≤ _ ∧
    |deriv (deriv (err 46 m j 1122)) x| ≤ _
  rw [h₁.deriv,h₂.deriv]
  simp only [abs_mul,abs_neg,abs_of_pos (factor_pos _ _)]
  have hfac := factor_bound (by omega : m ≤ 35)
  refine ⟨(small hx (by omega) hj (by decide : 1120 ≤ 1122)).trans (by norm_num),?_,?_⟩
  · exact (mul_le_mul hfac (small hx (by omega : m+2 ≤ 37) (by omega : j+1 ≤ m+2)
      (by decide : 1120 ≤ 1121)) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hs := small hx (by omega : m+4 ≤ 37) (by omega : j+2 ≤ m+4) (le_refl 1120)
  have hv := mul_le_mul (factor_bound (by omega : m+2 ≤ 35)) hs (abs_nonneg _) (by norm_num)
  exact (mul_le_mul hfac hv (mul_nonneg (factor_pos _ _).le (abs_nonneg _))
    (by norm_num)).trans (by norm_num)

theorem middle_diff (hj : j ≤ m) (hx : x ∈ I) :
    let f := fun u => moment 46 u m j
    let g := series 46 m j 1122
    let delta := fun u => f u - g u
    DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ delta x ∧
      DifferentiableAt ℝ (deriv delta) x := by
  have hb := ref_band (u := x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hf := (moment_deriv (by norm_num) hb hj).differentiableAt
  have hg := (series_deriv 46 m j 1121 x).differentiableAt
  exact ⟨hf,hg,hf.sub hg,(second_tail hj hx).differentiableAt⟩

/-- The same Taylor polynomial approximates both repeated-node secants
without dividing an error bound by the node spacing. -/
theorem middle_divided {r : ℝ} (hm : m ≤ 33) (hj : j ≤ m)
    (hr : r ∈ I) (hx : x ∈ I) (hne : x ≠ r) :
    let f := fun u => moment 46 u m j
    let g := series 46 m j 1122
    DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ g r ∧
      |f x - g x| ≤ 1/10^100 ∧ |diffAt r f x - diffAt r g x| ≤ 1/10^100 ∧
      |diffAt r (diffAt r f) x - diffAt r (diffAt r g) x| ≤ 1/10^100 := by
  intro f g
  obtain ⟨hf,hg,_⟩ := middle_diff hj hr
  refine ⟨hf,hg,(middle_tail hm hj hx).1,?_⟩
  have hd (y : ℝ) (hy : y ∈ I) : DifferentiableAt ℝ (f-g) y := (middle_diff hj hy).2.2.1
  exact ⟨first_error hr hx hne hd (fun _ hy => (middle_tail hm hj hy).2.1),
    second_error hr hx hne hf hg hd (fun _ hy => (middle_diff hj hy).2.2.2)
      (fun _ hy => (middle_tail hm hj hy).2.2)⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell
