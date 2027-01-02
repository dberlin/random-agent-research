module

public import ExteriorC16Guide
import all ExteriorC16Guide
import all ExteriorC14

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set Filter Topology Finset Exterior.C16
open Exterior.Diagonal (Gx)

variable {j k : ℕ} {u x : ℝ}

private lemma guide_pos (hu : u ≤ 25) : 0 < 1-u/((46:ℕ):ℝ) := by
  push_cast
  linarith

/-- Double the squared argument inside the analytic domain. Each step
of the shifted derivative recurrence then saves one factor of two. -/
private lemma doubled (hu : 0 ≤ u) (hu' : u ≤ 12.25) (j k : ℕ) :
    |F 46 j u - P 46 j k u| ≤ (1/2)^k * F 46 j (2*u) := by
  induction k generalizing j u with
  | zero =>
    simp only [P,range_zero,sum_empty,sub_zero,pow_zero,one_mul,F,
      abs_of_pos (rpow_pos_of_pos (guide_pos (by linarith : u ≤ 25)) _)]
    apply rpow_le_rpow_of_nonpos (guide_pos (by linarith : 2*u ≤ 25))
    · push_cast; linarith
    · push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  | succ k ih =>
    have hb : 0 ≤ b 46 j := by unfold b; push_cast; positivity
    apply Exterior.C14.sub_bound (f := fun v => F 46 j v - P 46 j (k+1) v)
      (g := fun v => (1/2)^(k+1) * F 46 j (2*v))
      (a := fun v => b 46 j * F 46 (j+1) v - b 46 j * P 46 (j+1) k v)
      (b := fun v => (1/2)^(k+1) * (b 46 j * F 46 (j+1) (2*v) * 2)) hu
    · intro v hv
      exact (F_deriv j (guide_pos (by linarith [hv.2]))).sub (P_deriv 46 j k v)
    · intro v hv
      have h : HasDerivAt (fun y : ℝ => 2*y) 2 v :=
        ((hasDerivAt_id' v).const_mul 2).congr_deriv (mul_one _)
      exact ((F_deriv j (guide_pos (by linarith [hv.2] : 2*v ≤ 25))).comp v h).const_mul _
    · intro v hv
      rw [← mul_sub,abs_mul,abs_of_nonneg hb,pow_succ]
      exact (mul_le_mul_of_nonneg_left (ih hv.1 (hv.2.trans hu') (j+1)) hb).trans_eq (by ring)
    simp [F,P,sum_range_succ',a]

private lemma shifted_tail (hj : j ≤ 2) (hk : 559 ≤ k) (hx : x^2 ≤ 12.25) :
    |F 46 j (x^2) - P 46 j k (x^2)| ≤ 1/10^105 := by
  have hp := guide_pos (by linarith : 2*x^2 ≤ 25)
  have h : F 46 j (2*x^2) ≤ 3^25 := by
    have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
    unfold F
    refine (rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/3) (by push_cast; linarith)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).trans ?_
    refine (rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/3) (by norm_num)
      (show -((25:ℕ):ℝ) ≤ -(((46:ℕ):ℝ)-1)/2-j by push_cast; linarith)).trans ?_
    rw [rpow_neg (by norm_num : (0:ℝ) ≤ 1/3),rpow_natCast]
    norm_num
  refine (doubled (sq_nonneg x) hx j k).trans ((mul_le_mul
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk) h
    (rpow_nonneg hp.le _) (by positivity)).trans ?_)
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (by decide +kernel : 3^25 * 10^105 ≤ 2^559)

lemma guide_derivatives (h : 0 < 1-x^2/((46:ℕ):ℝ)) :
    let f := fun u => angularG₀ 46 u - Gseries 46 1122 u
    HasDerivAt f (Gx 46 x - deriv (Gseries 46 1122) x) x ∧
    HasDerivAt (deriv f) (deriv (Gx 46) x - deriv (deriv (Gseries 46 1122)) x) x := by
  intro f
  have near : ∀ᶠ u in 𝓝 x, 0 < 1-u^2/((46:ℕ):ℝ) :=
    (continuousAt_const.sub ((continuousAt_id.pow 2).div_const _)).eventually (eventually_gt_nhds h)
  have hd {v : ℝ} (hv : 0 < 1-v^2/((46:ℕ):ℝ)) :
      HasDerivAt f (Gx 46 v - deriv (Gseries 46 1122) v) v :=
    (G_deriv hv).sub (Gseries_diff 46 1122 v).hasDerivAt
  refine ⟨hd h,?_⟩
  apply ((Gx_diff h).hasDerivAt.sub (Gseries_diff₂ 46 1121 x).hasDerivAt).congr_of_eventuallyEq
  exact near.mono fun _ hv => (hd hv).deriv

/-- The jet of the actual guide remainder, including at the origin and
both endpoints. Order 1122 is exclusive and the last even power is 1120. -/
theorem guide_tail (hx : x ∈ Icc (-3.5:ℝ) 3.5) :
    let f := fun u => angularG₀ 46 u - Gseries 46 1122 u
    |f x| ≤ 1/10^100 ∧ |deriv f x| ≤ 1/10^100 ∧ |deriv (deriv f) x| ≤ 1/10^100 := by
  intro f
  have hx' : |x| ≤ 3.5 := abs_le.mpr hx
  have hs : x^2 ≤ 12.25 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg x) hx' 2).trans (by norm_num)
  have h := guide_pos (by linarith : x^2 ≤ 25)
  obtain ⟨hd,hdd⟩ := guide_derivatives h
  have h₀ := shifted_tail (by decide : 0 ≤ 2) (by decide : 559 ≤ 561) hs
  have h₁ := shifted_tail (by decide : 1 ≤ 2) (by decide : 559 ≤ 560) hs
  have h₂ := shifted_tail (by decide : 2 ≤ 2) (le_refl 559) hs
  have hn : 0 < ((46:ℕ):ℝ) := by norm_num
  have hp : |2*x*b 46 0| ≤ 7 := by
    rw [abs_mul,abs_mul,abs_of_pos two_pos]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx' zero_le_two) (by norm_num [b] : |b 46 0| ≤ 1)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hq : |4*x^2*b 46 0*b 46 1| ≤ 49 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg x)]
    norm_num [b]
    linarith
  rw [hd.deriv,hdd.deriv]
  unfold f
  rw [show 1122 = 2*(559+2) by decide,series_d hn,even_series hn,gx_eq]
  refine ⟨?_,?_,?_⟩
  · simpa only [F,Nat.cast_zero,sub_zero,angularG₀] using
      h₀.trans (by norm_num : (1:ℝ)/10^105 ≤ 1/10^100)
  · dsimp only
    rw [← mul_assoc,← mul_assoc,← mul_sub,abs_mul]
    exact (mul_le_mul hp h₁ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [(jet_deriv (F_deriv 1 h)).deriv,(jet_deriv (P_deriv 46 1 559 (x^2))).deriv,
    jet,jet,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (4*x^2*b 46 0*b 46 1)]
  exact (add_le_add (mul_le_mul (by norm_num [b] : |2*b 46 0| ≤ 1) h₁ (abs_nonneg _) (by norm_num))
    (mul_le_mul hq h₂ (abs_nonneg _) (by norm_num))).trans (by norm_num)

end SphericalCovering.AngularLoss.AngularRoot.Cell
