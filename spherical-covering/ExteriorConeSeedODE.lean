module

public import ExteriorConeHornerSeeds
public import ExteriorConeStability
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
open Real Set Filter Topology

local notation "I" => Icc (-2.25:ℝ) 3.25
variable {τ α z : ℝ} {e r : ℝ → ℝ}

private lemma arg_bound (hz : z ∈ I) : |z| ≤ 3.25 :=
  abs_le.mpr ⟨by linarith only [hz.1], hz.2⟩

private lemma square_bound (hz : z ∈ I) : z^2 ≤ 3.25^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (arg_bound hz) _

private lemma radial_bound (ht : τ ∈ Icc (0:ℝ) (1/41)) (hz : z ∈ I) :
    0.74 ≤ 1-τ*z^2 := by
  linarith only [mul_le_mul ht.2 (square_bound hz) (sq_nonneg z) (by norm_num)]

private lemma radial_deriv (τ z : ℝ) :
    HasDerivAt (fun y : ℝ => 1-τ*y^2) (-(2*τ*z)) z := by
  refine ((((hasDerivAt_id' z).pow 2).const_mul τ).const_sub 1).congr_deriv ?_
  norm_num
  ring

/-- A normalized primitive of the homogeneous coefficient. The logarithmic
formula is used only for positive reciprocal dimension. -/
private lemma primitive (ht : τ ∈ Icc (0:ℝ) (1/41)) (hα : α ∈ Icc (0:ℝ) 1) :
    ∃ P : ℝ → ℝ, P 0 = 0 ∧ ∀ z ∈ I,
      HasDerivAt P (α*z/(1-τ*z^2)) z ∧ 0 ≤ P z ∧ P z ≤ 7.5 := by
  rcases ht.1.eq_or_lt with h | h
  · subst τ
    refine ⟨fun y => α*(y^2/2), by simp, fun z hz => ⟨?_, ?_, ?_⟩⟩
    · refine ((((hasDerivAt_id' z).pow 2).div_const 2).const_mul α).congr_deriv ?_
      norm_num
    · exact mul_nonneg hα.1 (by positivity)
    exact (mul_le_of_le_one_left (by positivity) hα.2).trans (by linarith only [square_bound hz])
  refine ⟨fun y => α*(-log (1-τ*y^2)/(2*τ)), by simp, fun z hz => ?_⟩
  have hp : 0 < 1-τ*z^2 := by linarith only [radial_bound ht hz]
  have hn := neg_nonneg.mpr (log_nonpos hp.le (sub_le_self _ (mul_nonneg h.le (sq_nonneg z))))
  have hb := div_nonneg hn (by positivity : 0 ≤ 2*τ)
  refine ⟨?_, mul_nonneg hα.1 hb, (mul_le_of_le_one_left hb hα.2).trans ?_⟩
  · refine (((((radial_deriv τ z).log hp.ne').neg).div_const (2*τ)).const_mul α).congr_deriv ?_
    field_simp
  rw [div_le_iff₀ (by positivity : 0 < 2*τ)]
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  refine hl.trans ?_
  rw [show (1-τ*z^2)⁻¹-1 = τ*z^2/(1-τ*z^2) by field_simp; ring, div_le_iff₀ hp]
  have hu : z^2 ≤ 15*(1-τ*z^2) := by linarith only [square_bound hz, radial_bound ht hz]
  linarith only [mul_le_mul_of_nonneg_left hu h.le]

private lemma growth {p : ℝ} (hp : p ≤ 7.5) : exp p ≤ 1900 := by
  rw [← sq_le_sq₀ (exp_pos p).le (by norm_num : (0:ℝ) ≤ 1900), ← exp_nat_mul]
  refine (exp_le_exp.mpr (show (↑(2:ℕ):ℝ)*p ≤ ↑(15:ℕ)*1 by norm_num; linarith)).trans ?_
  rw [exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos 1).le (by linarith only [exp_one_lt_d9] : exp 1 ≤ 2.72) 15).trans
    (by norm_num)

/-- The weighted error has derivative bounded by the residual on the whole
interval, so a single mean value estimate handles both directions from zero. -/
private lemma value_bound (ht : τ ∈ Icc (0:ℝ) (1/41)) (hα : α ∈ Icc (0:ℝ) 1)
    (he : ∀ z ∈ I, DifferentiableAt ℝ e z)
    (hode : ∀ z ∈ I, (1-τ*z^2)*deriv e z = α*z*e z+r z)
    (h₀ : |e 0| ≤ 2/10^20) (h₁ : ∀ z ∈ I, |r z| ≤ 1/10^22) (hz : z ∈ I) :
    |e z| ≤ 4/10^17 := by
  obtain ⟨P,hP₀,hP⟩ := primitive ht hα
  have hd (y : ℝ) (hy : y ∈ I) : HasDerivAt (fun u => exp (-P u)*e u)
      (exp (-P y)*(r y/(1-τ*y^2))) y := by
    have hp : 0 < 1-τ*y^2 := by linarith only [radial_bound ht hy]
    refine (((hP y hy).1.neg.exp).fun_mul (he y hy).hasDerivAt).congr_deriv ?_
    have hq := (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans (hode y hy))
    rw [Pi.neg_apply, mul_assoc, ← mul_add, neg_mul, div_mul_eq_mul_div, hq, add_div,
      neg_add_cancel_left]
  have hb (y : ℝ) (hy : y ∈ I) : ‖exp (-P y)*(r y/(1-τ*y^2))‖ ≤ 2/10^22 := by
    have hp : 0 < 1-τ*y^2 := by linarith only [radial_bound ht hy]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr
      (hP y hy).2.1))).trans ?_
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith only [h₁ y hy, radial_bound ht hy]
  have hm := (convex_Icc (-2.25:ℝ) 3.25).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hd y hy).hasDerivWithinAt) hb (by norm_num : (0:ℝ) ∈ I) hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hP₀, neg_zero, exp_zero, one_mul, sub_zero] at hm
  have hu := (abs_sub_abs_le_abs_sub (exp (-P z)*e z) (e 0)).trans hm
  rw [abs_mul, abs_of_pos (exp_pos _), exp_neg, inv_mul_eq_div] at hu
  have hv : |e z|/exp (P z) ≤ 2/10^20 + 2/10^22*3.25 := by
    linarith only [hu, h₀, arg_bound hz]
  exact ((div_le_iff₀ (exp_pos _)).mp hv).trans
    ((mul_le_mul_of_nonneg_left (growth (hP z hz).2.2) (by norm_num)).trans (by norm_num))

private lemma second_equation (ht : τ ∈ Icc (0:ℝ) (1/41)) (hz : z ∈ I)
    (he : DifferentiableAt ℝ e z) (hr : DifferentiableAt ℝ r z)
    (hode : ∀ᶠ y in 𝓝 z, (1-τ*y^2)*deriv e y = α*y*e y+r y) :
    DifferentiableAt ℝ (deriv e) z ∧
    (1-τ*z^2)*deriv (deriv e) z = α*e z + (α+2*τ)*z*deriv e z + deriv r z := by
  have hp : 0 < 1-τ*z^2 := by linarith only [radial_bound ht hz]
  have hd := radial_deriv τ z
  have hn := (((hasDerivAt_id' z).const_mul α).fun_mul he.hasDerivAt).add hr.hasDerivAt
  have hq : DifferentiableAt ℝ (deriv e) z := by
    apply ((hn.fun_div hd hp.ne').congr_of_eventuallyEq (f₁ := deriv e) ?_).differentiableAt
    filter_upwards [hode, hd.continuousAt.eventually (lt_mem_nhds hp)] with y hy hy'
    exact (eq_div_iff (ne_of_gt hy')).mpr ((mul_comm _ _).trans hy)
  have h := (hd.fun_mul hq.hasDerivAt).unique (hn.congr_of_eventuallyEq hode)
  exact ⟨hq, by linarith only [h]⟩

/-- Transfer a uniform radial ODE residual and initial error to the Hermite
norm, including the repeated-node case. -/
theorem ode_error {a x : ℝ} (ht : τ ∈ Icc (0:ℝ) (1/41)) (hα : α ∈ Icc (0:ℝ) 1)
    (ha : a ∈ I) (hx : x ∈ I)
    (he : ∀ z ∈ I, ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ e y)
    (hr : ∀ z ∈ I, DifferentiableAt ℝ r z)
    (hode : ∀ z ∈ I, ∀ᶠ y in 𝓝 z, (1-τ*y^2)*deriv e y = α*y*e y+r y)
    (h₀ : |e 0| ≤ 2/10^20) (h₁ : ∀ z ∈ I, |r z| ≤ 1/10^22)
    (h₂ : ∀ z ∈ I, |deriv r z| ≤ 1/10^17) :
    (hermite a x e).norm ≤ 0.98/10^14 := by
  have hd (z : ℝ) (hz : z ∈ I) := (he z hz).self_of_nhds
  have hq (z : ℝ) (hz : z ∈ I) := (hode z hz).self_of_nhds
  have hv (z : ℝ) (hz : z ∈ I) := value_bound ht hα hd hq h₀ h₁ hz
  have first (z : ℝ) (hz : z ∈ I) : |deriv e z| ≤ 2/10^16 := by
    have h := (congrArg abs (hq z hz)).le.trans (abs_add_le _ _)
    rw [abs_mul, abs_of_pos (by linarith only [radial_bound ht hz] : 0 < 1-τ*z^2),
      abs_mul, abs_mul, abs_of_nonneg hα.1] at h
    have hu := (mul_le_of_le_one_left (abs_nonneg z) hα.2).trans (arg_bound hz)
    linarith only [h, mul_le_mul hu (hv z hz) (abs_nonneg _) (by norm_num), h₁ z hz,
      mul_le_mul_of_nonneg_right (radial_bound ht hz) (abs_nonneg (deriv e z))]
  have hj (z : ℝ) (hz : z ∈ I) := second_equation ht hz (hd z hz) (hr z hz) (hode z hz)
  have second (z : ℝ) (hz : z ∈ I) : |deriv (deriv e) z| ≤ 2/10^15 := by
    have h := (congrArg abs (hj z hz).2).le.trans ((abs_add_le _ _).trans
      (add_le_add_left (abs_add_le _ _) _))
    rw [abs_mul, abs_of_pos (by linarith only [radial_bound ht hz] : 0 < 1-τ*z^2),
      abs_mul, abs_of_nonneg hα.1, abs_mul, abs_mul,
      abs_of_nonneg (by linarith only [hα.1, ht.1] : 0 ≤ α+2*τ)] at h
    have hu := mul_le_mul (show α+2*τ ≤ 1.05 by linarith only [hα.2, ht.2]) (arg_bound hz)
      (abs_nonneg _) (by norm_num)
    linarith only [h, (mul_le_of_le_one_left (abs_nonneg _) hα.2).trans (hv z hz),
      mul_le_mul hu (first z hz) (abs_nonneg _) (by norm_num), h₂ z hz,
      mul_le_mul_of_nonneg_right (radial_bound ht hz) (abs_nonneg (deriv (deriv e) z))]
  rw [Hermite.norm_le_iff]
  refine ⟨(hv a ha).trans (by norm_num), (first a ha).trans (by norm_num), ?_⟩
  have h := MomentModel.divided_bounds (f := e) (g := fun _ => 0) (ε := 2/10^15)
    (by norm_num) ha hx (fun y hy => ⟨hd y hy, differentiableAt_const _⟩)
    ((he a ha).mono fun _ hy => ⟨hy, differentiableAt_const _⟩)
    (fun y hy => ⟨(hj y hy).1, by simp⟩)
    (fun y hy => by simp; linarith only [first y hy])
    (fun y hy => by simpa using second y hy)
  have hz : diffAt a (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by
    funext y
    simp [diffAt]
  simpa only [hermite, hz, sub_zero] using h.2.trans (by norm_num : (2:ℝ)/10^15 ≤ 16*(0.98/10^14))

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
