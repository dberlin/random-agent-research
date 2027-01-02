module

public import ExteriorConeMomentModel
public import ExteriorC16Guide
import all ExteriorC16Guide
import all ExteriorC14
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.GuideModel
open Real Set Filter Topology Finset Diagonal

variable {n j k : ℕ} {u x K T : ℝ} {s : Strip}

private lemma positive (hn : 41 ≤ (n:ℝ)) (hu : u ≤ 22) : 0 < 1-u/(n:ℝ) :=
  sub_pos.mpr ((div_lt_one (by linarith : 0 < (n:ℝ))).mpr (by linarith))

/-- A Taylor remainder in the squared argument is dominated by the full
function at twice that argument. Each integration gains a factor of two. -/
private lemma doubled (hn : 41 ≤ (n:ℝ)) (hu : 0 ≤ u) (hu' : u ≤ 11) (j k : ℕ) :
    |F n j u - P n j k u| ≤ (1/2)^k * F n j (2*u) := by
  have hp : 0 < (n:ℝ) := by linarith
  induction k generalizing j u with
  | zero =>
    simp only [P,range_zero,sum_empty,sub_zero,pow_zero,one_mul,F,
      abs_of_pos (Real.rpow_pos_of_pos (positive hn (by linarith : u ≤ 22)) _)]
    apply Real.rpow_le_rpow_of_nonpos (positive hn (by linarith : 2*u ≤ 22)) _
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hp.le) _
  | succ k ih =>
    have hb : 0 ≤ b n j := div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) hp.le
    apply C14.sub_bound (f := fun v => F n j v - P n j (k+1) v)
      (g := fun v => (1/2)^(k+1) * F n j (2*v))
      (a := fun v => b n j * F n (j+1) v - b n j * P n (j+1) k v)
      (b := fun v => (1/2)^(k+1) * (b n j * F n (j+1) (2*v) * 2)) hu
    · intro v hv
      exact (F_deriv j (positive hn (by linarith [hv.2]))).sub (P_deriv n j k v)
    · intro v hv
      have h : HasDerivAt (fun y : ℝ => 2*y) 2 v :=
        ((hasDerivAt_id' v).const_mul 2).congr_deriv (mul_one _)
      exact ((F_deriv j (positive hn (by linarith [hv.2] : 2*v ≤ 22))).comp v h).const_mul _
    · intro v hv
      rw [← mul_sub,abs_mul,abs_of_nonneg hb,pow_succ]
      exact (mul_le_mul_of_nonneg_left (ih hv.1 (hv.2.trans hu') (j+1)) hb).trans_eq (by ring)
    simp [F,P,sum_range_succ',a]

private lemma full_bound (hn : 41 ≤ (n:ℝ)) (hj : j ≤ 2) (hu : u ≤ 22) :
    F n j u ≤ 3^28 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hv := positive hn hu
  have ht : 0 < (n:ℝ)-u := by linarith
  have hq : 0 ≤ ((n:ℝ)-1)/2+j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [log_inv] at h
  have he : ((1-u/(n:ℝ))⁻¹-1)*(((n:ℝ)-1)/2+j) ≤ 28 := by
    rw [show (1-u/(n:ℝ))⁻¹-1 = u/(n-u) by field_simp; ring,
      div_mul_eq_mul_div,div_le_iff₀ ht]
    have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
    linarith [mul_le_mul_of_nonneg_right hu hq]
  rw [F,Real.rpow_def_of_pos hv]
  refine le_trans (b := exp 28) (Real.exp_le_exp.mpr ?_) ?_
  · linarith only [mul_le_mul_of_nonneg_right h hq,he]
  rw [show exp 28 = exp 1 ^ 28 by rw [← Real.exp_nat_mul]; norm_num]
  exact pow_le_pow_left₀ (exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) _

private lemma small_error (hn : 41 ≤ (n:ℝ)) (hj : j ≤ 2) (hk : 179 ≤ k)
    (hx : x^2 ≤ 11) : |F n j (x^2) - P n j k (x^2)| ≤ 1/10^28 := by
  refine (doubled hn (sq_nonneg x) hx j k).trans ?_
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk
  exact (mul_le_mul h (full_bound hn hj (by linarith : 2*x^2 ≤ 22))
    (Real.rpow_nonneg (positive hn (by linarith : 2*x^2 ≤ 22)).le _) (by positivity)).trans
      (by norm_num)

private lemma square_bound (hx : |x| ≤ 3.25) : x^2 ≤ 11 := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans (by norm_num)

/-- The same polynomial and its actual derivatives suffice on either side
of zero. The even series of order 362 has last nonzero degree at most 360. -/
theorem accuracy (hn : 41 ≤ (n:ℝ)) (hx : |x| ≤ 3.25) :
    |angularG₀ n x - Gseries n 362 x| ≤ 1/10^24 ∧
    |Gx n x - deriv (Gseries n 362) x| ≤ 1/10^24 ∧
    |deriv (Gx n) x - deriv (deriv (Gseries n 362)) x| ≤ 1/10^24 := by
  have hs := square_bound hx
  have h := positive hn (by linarith : x^2 ≤ 22)
  have h₀ := small_error hn (by decide : 0 ≤ 2) (by decide : 179 ≤ 181) hs
  have h₁ := small_error hn (by decide : 1 ≤ 2) (by decide : 179 ≤ 180) hs
  have h₂ := small_error hn (by decide : 2 ≤ 2) (le_refl 179) hs
  obtain ⟨hb,hb'⟩ := b_bounds hn (by decide : 0 ≤ 91)
  obtain ⟨hc,hc'⟩ := b_bounds hn (by decide : 1 ≤ 91)
  have hp : |2*x*b n 0| ≤ 20 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_pos two_pos]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx zero_le_two) hb' hb (by norm_num)).trans
      (by norm_num)
  have hq : 4*x^2*b n 0*b n 1 ≤ 400 :=
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
      hb' hb (by norm_num)) hc' hc (by norm_num)).trans (by norm_num)
  have hn' : 0 < (n:ℝ) := by linarith
  rw [show 362 = 2*(179+2) by decide,series_d hn',even_series hn',gx_eq]
  refine ⟨?_,?_,?_⟩
  · simpa only [F,Nat.cast_zero,sub_zero,angularG₀] using
      h₀.trans (by norm_num : (1:ℝ)/10^28 ≤ 1/10^24)
  · dsimp only
    rw [← mul_assoc,← mul_assoc,← mul_sub,abs_mul]
    exact (mul_le_mul hp h₁ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [(jet_deriv (F_deriv 1 h)).deriv,(jet_deriv (P_deriv n 1 179 (x^2))).deriv,
    jet,jet,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (4*x^2*b n 0*b n 1),abs_of_nonneg (by positivity : 0 ≤ 4*x^2*b n 0*b n 1),
    abs_of_nonneg (by positivity : 0 ≤ 2*b n 0)]
  exact (add_le_add (mul_le_mul (by linarith : 2*b n 0 ≤ 6) h₁ (abs_nonneg _) (by norm_num))
    (mul_le_mul hq h₂ (abs_nonneg _) (by norm_num))).trans (by norm_num)

local notation "I" => Icc (-2.25:ℝ) 3.25

/-- The value and both divided differences use one common even series.
This includes the repeated axis node and both endpoints of the interval. -/
theorem uniform (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ I) :
    let f := angularG₀ n
    let p := Gseries n 362
    let D := diffAt (axis n K T)
    |f x - p x| ≤ 1/10^24 ∧ |D f x - D p x| ≤ 1/10^24 ∧
      |D (D f) x - D (D p) x| ≤ 1/10^24 := by
  intro f p D
  have hsmall (y : ℝ) (hy : y ∈ I) : |y| ≤ 3.25 :=
    abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  have hpos (y : ℝ) (hy : y ∈ I) : 0 < 1-y^2/(n:ℝ) :=
    positive hs.1 ((square_bound (hsmall y hy)).trans (by norm_num))
  have near (y : ℝ) (hy : y ∈ I) : ∀ᶠ v in 𝓝 y, 0 < 1-v^2/(n:ℝ) :=
    (continuousAt_const.sub ((continuousAt_id.pow 2).div_const _)).eventually
      (eventually_gt_nhds (hpos y hy))
  obtain ⟨hb,hb'⟩ := Axis.speed_bounds hs
  have ha : axis n K T ∈ I := ⟨(by norm_num : (-2.25:ℝ) ≤ 0).trans (axis_band hs hT).1,
    (mul_le_of_le_one_right hb hT.2).trans (hb'.trans (by cases s <;> norm_num [Axis.cut]))⟩
  have hd (y : ℝ) (hy : 0 < 1-y^2/(n:ℝ)) : DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ p y :=
    ⟨(C16.G_deriv hy).differentiableAt,Gseries_diff n 362 y⟩
  have hdd (y : ℝ) (hy : y ∈ I) : HasDerivAt (deriv f) (deriv (Gx n) y) y :=
    (Gx_diff (hpos y hy)).hasDerivAt.congr_of_eventuallyEq
      ((near y hy).mono fun _ hv => (C16.G_deriv hv).deriv)
  refine ⟨(accuracy hs.1 (hsmall x hx)).1,MomentModel.divided_bounds (by norm_num) ha hx
    (fun y hy => hd y (hpos y hy)) ((near _ ha).mono hd)
    (fun y hy => ⟨(hdd y hy).differentiableAt,Gseries_diff₂ n 361 y⟩) ?_ ?_⟩
  · intro y hy
    rw [show deriv f y = Gx n y from (C16.G_deriv (hpos y hy)).deriv]
    exact (accuracy hs.1 (hsmall y hy)).2.1
  intro y hy
  rw [(hdd y hy).deriv]
  exact (accuracy hs.1 (hsmall y hy)).2.2

end SphericalCovering.AngularLoss.Exterior.C16.Cone.GuideModel
