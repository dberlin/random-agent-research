module

public import AngularPolar
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# First moments on rays of the orthant

Integrating a second Gaussian in one auxiliary variable turns the radial
second moment into the first. In the other order the same integral is a
dilation of the orthant. This gives the same scalar for every Gram, even
without an invertible change of variables to Euclidean polar coordinates.
-/

@[expose] public section

namespace SphericalCovering.AngularLoss

open Finset MeasureTheory Filter Topology

noncomputable section

variable {n : ℕ} {K d a : ℝ} {D : Operator (Fin n)}

/-- Radius relative to the angular normalization `W`. -/
def radialFactor (D : Operator (Fin n)) (d a K : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (gramQuadratic D d a x / (n*K))

/-- The first moment of the normalized radius, expressed without the Gram. -/
def radialScale (n : ℕ) : ℝ :=
  (∫ t : ℝ, (Real.sqrt (1 + 2*t^2/n) ^ (n+2))⁻¹) / Real.sqrt Real.pi

private theorem radial_sq (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) (x : Fin n → ℝ) :
    radialFactor D d a K x ^ 2 = gramQuadratic D d a x / (n*K) := by
  have h := hM x
  rw [Fintype.card_fin] at h
  exact Real.sq_sqrt (div_nonneg (nonneg_of_mul_nonneg_right
    ((mul_nonneg hK.le (sq_nonneg _)).trans h) hn) (mul_pos hn hK).le)

private theorem radial_dilate {f : (Fin n → ℝ) → ℝ} {r : ℝ} (hr : 0 < r) :
    (Integrable f (orthant (Fin n)) → Integrable (fun x => f (r • x)) (orthant (Fin n))) ∧
    (∫ x, f (r • x) ∂orthant (Fin n)) = (r^n)⁻¹ * ∫ x, f x ∂orthant (Fin n) := by
  let s := Set.Ici (0 : Fin n → ℝ)
  have hs : MeasurableSet s := measurableSet_Ici
  have he : (fun x => s.indicator f (r • x)) = s.indicator (fun x => f (r • x)) := by
    funext x
    have hiff : r • x ∈ s ↔ x ∈ s :=
      ⟨fun h i => nonneg_of_mul_nonneg_right (h i) hr, fun h i => mul_nonneg hr.le (h i)⟩
    simp only [Set.indicator, hiff]
  constructor
  · intro hf
    apply (integrable_indicator_iff hs).mp
    rw [← he]
    exact ((integrable_indicator_iff hs).mpr hf).comp_smul hr.ne'
  · have h := Measure.integral_comp_smul_of_nonneg volume (s.indicator f) r (hR := hr.le)
    rw [he, integral_indicator hs, integral_indicator hs, Module.finrank_pi,
      Fintype.card_fin, smul_eq_mul] at h
    exact h

theorem radial_second (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) {F : (Fin n → ℝ) → ℝ} (hf : Measurable F) (hp : ∀ x, 0 ≤ F x)
    (hray : ∀ (r : ℝ), 0 < r → ∀ x, F (r • x) = F x)
    (hi : Integrable (fun x => F x * density (gram D d a) K x) (orthant (Fin n))) :
    let g := fun x => F x * density (gram D d a) K x
    Integrable (fun x => radialFactor D d a K x ^ 2 * g x) (orthant (Fin n)) ∧
    (∫ x, radialFactor D d a K x ^ 2 * g x ∂orthant (Fin n)) =
      ∫ x, g x ∂orthant (Fin n) := by
  obtain ⟨hi₂, h₂⟩ := orthant_radial_moment hM hn hK hf hp hray hi
  dsimp only
  simp only [radial_sq hM hn hK, div_mul_eq_mul_div, integral_div, h₂,
    mul_div_cancel_left₀ _ (mul_pos hn hK).ne', and_true]
  exact hi₂.div_const _

private theorem radial_kernel {r : ℝ} (hr : 0 ≤ r) (b : ℝ) :
    Integrable (fun t : ℝ => r^2 * b * Real.exp (-(r^2) * t^2)) ∧
    (∫ t : ℝ, r^2 * b * Real.exp (-(r^2) * t^2)) = Real.sqrt Real.pi * (r * b) := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  refine ⟨(integrable_exp_neg_mul_sq (sq_pos_of_pos h)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_gaussian, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq h.le]
  field_simp

/-- Radial independence for a nonnegative statistic constant along rays. -/
theorem orthant_radial_first_moment (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) {F : (Fin n → ℝ) → ℝ} (hf : Measurable F) (hp : ∀ x, 0 ≤ F x)
    (hray : ∀ (r : ℝ), 0 < r → ∀ x, F (r • x) = F x)
    (hi : Integrable (fun x => F x * density (gram D d a) K x) (orthant (Fin n))) :
    let g := fun x => F x * density (gram D d a) K x
    Integrable (fun x => radialFactor D d a K x * g x) (orthant (Fin n)) ∧
    (∫ x, radialFactor D d a K x * g x ∂orthant (Fin n)) =
      radialScale n * ∫ x, g x ∂orthant (Fin n) := by
  let R := radialFactor D d a K
  let ρ := density (gram D d a) K
  let g := fun x => F x * ρ x
  let J := fun x => R x ^ 2 * g x
  let A := fun x (t : ℝ) => J x * Real.exp (-(R x ^ 2) * t^2)
  have hR : Continuous R := ((gramQuadratic_continuous D d a).div_const _).sqrt
  have hR₀ (x) : 0 ≤ R x := Real.sqrt_nonneg _
  have hρ := density_law hM (gram_continuous D d a) hK (by simpa using hn) D
  have hg : Measurable g := hf.mul hρ.cont.measurable
  have hg₀ (x) : 0 ≤ g x := mul_nonneg (hp x) (hρ.pos x).le
  obtain ⟨hi₂, h₂⟩ := radial_second hM hn hK hf hp hray hi
  have hi₁ : Integrable (fun x => R x * g x) (orthant (Fin n)) := by
    refine (hi.add hi₂).mono' (hR.measurable.mul hg).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hR₀ x) (hg₀ x))]
    change R x * g x ≤ g x + R x ^ 2 * g x
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (R x - 1)]) (hg₀ x)
  have hA : Integrable (Function.uncurry A) ((orthant (Fin n)).prod volume) := by
    have hm : Measurable (Function.uncurry A) := by
      unfold Function.uncurry A J
      fun_prop
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun x => (radial_kernel (hR₀ x) (g x)).1, ?_⟩
    refine (hi₁.const_mul (Real.sqrt Real.pi)).congr (Eventually.of_forall fun x => ?_)
    refine (radial_kernel (hR₀ x) (g x)).2.symm.trans (integral_congr_ae ?_)
    filter_upwards with t
    exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hg₀ x))
      (Real.exp_pos _).le)).symm
  have hx (t : ℝ) : (∫ x, A x t ∂orthant (Fin n)) =
      (Real.sqrt (1 + 2*t^2/n) ^ (n+2))⁻¹ * ∫ x, g x ∂orthant (Fin n) := by
    let r := Real.sqrt (1 + 2*t^2/n)
    have hr : 0 < r := by unfold r; positivity
    have hr₂ : r^2 = 1 + 2*t^2/n := Real.sq_sqrt (by positivity)
    have he (x) : ρ (r • x) = ρ x * Real.exp (-(R x ^ 2) * t^2) := by
      change Real.exp (-gramQuadratic D d a (r • x) / (2*K)) / _ =
        Real.exp (-gramQuadratic D d a x / (2*K)) / _ * _
      rw [div_mul_eq_mul_div, ← Real.exp_add, gramQuadratic_smul, hr₂, radial_sq hM hn hK]
      congr 2
      field_simp
      ring
    have hj (x) : J (r • x) = r^2 * A x t := by
      unfold A J g R
      rw [hray r hr, he, radial_sq hM hn hK, gramQuadratic_smul, radial_sq hM hn hK x]
      ring
    have h := (radial_dilate (f := J) hr).2
    simp only [hj, integral_const_mul] at h
    change _ = (r ^ (n+2))⁻¹ * _
    apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
    rw [h, pow_add, show (∫ x, J x ∂orthant (Fin n)) = ∫ x, g x ∂orthant (Fin n) from h₂]
    field_simp
  refine ⟨hi₁, ?_⟩
  let : SFinite (orthant (Fin n)) := by unfold orthant; infer_instance
  have h := integral_integral_swap (f := A) hA
  have ht (x) : (∫ t, A x t) = Real.sqrt Real.pi * (R x * g x) :=
    (radial_kernel (hR₀ x) (g x)).2
  simp only [ht, hx, integral_const_mul, integral_mul_const] at h
  unfold radialScale
  rw [div_mul_eq_mul_div, eq_div_iff (Real.sqrt_pos.mpr Real.pi_pos).ne', mul_comm]
  exact h

theorem radialFactor_mean (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) :
    let ρ := density (gram D d a) K
    Integrable (fun x => radialFactor D d a K x * ρ x) (orthant (Fin n)) ∧
    (∫ x, radialFactor D d a K x * ρ x ∂orthant (Fin n)) = radialScale n := by
  have h := density_law hM (gram_continuous D d a) hK (by simpa using hn) D
  simpa only [one_mul, h.prob, mul_one] using orthant_radial_first_moment hM hn hK
    (F := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ _ _ => rfl)
    (by simpa only [one_mul] using h.finite)

private theorem radial_contact {A B : ℝ}
    (h : ∀ r : ℝ, 0 < r → r ^ (n+1) * (A + ((1-r^2)*n/2) * B) ≤ A) :
    n * B = ((n : ℝ)+1) * A := by
  have hm : IsLocalMax (fun r : ℝ => r ^ (n+1) * (A + ((1-r^2)*n/2) * B)) 1 := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with r hr
    simpa only [one_pow, sub_self, zero_mul, zero_div, add_zero, one_mul] using h r hr
  have hδ := ((((hasDerivAt_id' (1 : ℝ)).fun_pow 2).const_sub 1).mul_const (n : ℝ)).div_const 2
  have hd := hm.hasDerivAt_eq_zero (((hasDerivAt_id' (1 : ℝ)).fun_pow (n+1)).mul
    ((hδ.mul_const B).const_add A))
  simp only [one_pow, mul_one, Nat.cast_ofNat, sub_self, zero_mul, zero_div, add_zero, one_mul,
    Nat.cast_add, Nat.cast_one] at hd
  linarith only [hd]

/-- Applying the dilation tangent to the first moment gives the third moment
recursion `n E[R³] = (n+1) E[R]`, where `R` is the normalized radius. -/
theorem radial_third (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) :
    let R := radialFactor D d a K
    let ρ := density (gram D d a) K
    Integrable (fun x => R x ^ 2 * (R x * ρ x)) (orthant (Fin n)) ∧
    n * (∫ x, R x ^ 2 * (R x * ρ x) ∂orthant (Fin n)) =
      ((n : ℝ)+1) * radialScale n := by
  let R := radialFactor D d a K
  let ρ := density (gram D d a) K
  let f := fun x => R x * ρ x
  let g := fun x => R x ^ 2 * f x
  have hR : Continuous R := ((gramQuadratic_continuous D d a).div_const _).sqrt
  have hρ := density_law hM (gram_continuous D d a) hK (by simpa using hn) D
  have hf (x) : 0 ≤ f x := mul_nonneg (Real.sqrt_nonneg _) (hρ.pos x).le
  have ht (r : ℝ) (hr : 0 < r) (x) :
      r * (f x + ((1-r^2)*n/2) * g x) ≤ f (r • x) := by
    let z := ((1-r^2)*n/2) * R x ^ 2
    have he : Real.exp z * ρ x = ρ (r • x) := by
      change Real.exp z * (Real.exp (-gramQuadratic D d a x / (2*K)) / _) =
        Real.exp (-gramQuadratic D d a (r • x) / (2*K)) / _
      unfold z R
      rw [← mul_div_assoc, ← Real.exp_add, gramQuadratic_smul, radial_sq hM hn hK]
      congr 2
      field_simp
      ring
    have hrx : R (r • x) = r * R x := by
      unfold R radialFactor
      rw [gramQuadratic_smul, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (mul_nonneg hr.le (hf x))
    unfold g f
    rw [hrx, ← he]
    unfold z f at h
    linarith only [h]
  obtain ⟨hi, hv⟩ := radialFactor_mean hM hn hK
  have hg : Integrable g (orthant (Fin n)) := by
    have hr : (0 : ℝ) < 1/2 := by norm_num
    refine (((radial_dilate hr).1 hi).const_mul (6/(n : ℝ))).mono'
      ((hR.pow 2).mul (hR.mul hρ.cont)).aestronglyMeasurable ?_
    filter_upwards with x
    have hx : 0 ≤ g x := mul_nonneg (sq_nonneg _) (hf x)
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    change g x ≤ 6 / (n : ℝ) * f ((1/2 : ℝ) • x)
    rw [div_mul_eq_mul_div, le_div_iff₀ hn]
    linarith only [ht _ hr x, hf x, mul_nonneg hn.le hx]
  refine ⟨hg, ?_⟩
  rw [← hv]
  apply radial_contact
  intro r hr
  obtain ⟨hi', he⟩ := radial_dilate (f := f) hr
  have hh := integral_mono ((hi.add (hg.const_mul ((1-r^2)*n/2))).const_mul r)
    (hi' hi) (ht r hr)
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul, integral_add hi (hg.const_mul ((1-r^2)*n/2)), integral_const_mul,
    he] at hh
  rw [pow_succ, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hr.le n)).trans_eq
    (mul_inv_cancel_left₀ (pow_ne_zero n hr.ne') _)

/-- Both radial bounds needed for the centroid comparison. -/
theorem radialScale_bounds (hn : 0 < (n : ℝ)) : 1 - 1/(n : ℝ) ≤ radialScale n ∧
    radialScale n ≤ 1 := by
  have hm : Signed (gram (0 : Operator (Fin n)) 1 0) 1 :=
    regular_signed zero_le_one (by simp)
  let R := radialFactor (0 : Operator (Fin n)) 1 0 1
  let ρ := density (gram (0 : Operator (Fin n)) 1 0) 1
  have h := density_law hm (gram_continuous 0 1 0) zero_lt_one (by simpa using hn) 0
  obtain ⟨hi, hv⟩ := radialFactor_mean hm hn zero_lt_one
  obtain ⟨hi₃, hv₃⟩ := radial_third hm hn zero_lt_one
  have h₂ := radial_second hm hn zero_lt_one (F := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ _ _ => rfl) (by simpa only [one_mul] using h.finite)
  simp only [one_mul, h.prob] at h₂
  obtain ⟨hi₂, hv₂⟩ := h₂
  have hu := integral_mono (hi.const_mul 2) (h.finite.add hi₂) (fun x => by
    change 2 * (R x * ρ x) ≤ ρ x + R x ^ 2 * ρ x
    linarith only [mul_nonneg (sq_nonneg (R x - 1)) (show 0 ≤ ρ x from (h.pos x).le)])
  have hl := integral_mono (hi₂.const_mul 2) (hi.add hi₃) (fun x => by
    change 2 * (R x ^ 2 * ρ x) ≤ R x * ρ x + R x ^ 2 * (R x * ρ x)
    linarith only [mul_nonneg (sq_nonneg (R x - 1)) (show 0 ≤ R x * ρ x from
      mul_nonneg (Real.sqrt_nonneg _) (h.pos x).le)])
  simp only [Pi.add_apply] at hu hl
  rw [integral_const_mul, integral_add h.finite hi₂, h.prob, hv, hv₂] at hu
  rw [integral_const_mul, integral_add hi hi₃, hv, hv₂] at hl
  constructor
  · have hu' : radialScale n ≤ 1 := by linarith only [hu]
    rw [sub_le_comm, le_div_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hl hn.le, hv₃, hu']
  · linarith only [hu]

theorem radial_smul_angularW (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    radialFactor D d a K x • angularW D d a K x = x := by
  by_cases hz : x = 0
  · simp [hz, angularW]
  have hq := angularW_quadratic hM hn hK hx hz
  rw [angularW, gramQuadratic_smul] at hq
  have hp : 0 ≤ gramQuadratic D d a x := by
    have hm := hM x
    rw [Fintype.card_fin] at hm
    exact nonneg_of_mul_nonneg_right ((mul_nonneg hK.le (sq_nonneg _)).trans hm) hn
  have hne : gramQuadratic D d a x ≠ 0 := fun he =>
    (mul_pos hn hK).ne' (hq.symm.trans (by rw [he, mul_zero]))
  rw [angularW, smul_smul, radialFactor, Real.sqrt_div hp, div_mul_div_cancel₀
    (Real.sqrt_pos.mpr (mul_pos hn hK)).ne', div_self (Real.sqrt_pos.mpr
      (hp.lt_of_ne hne.symm)).ne', one_smul]

/-- Positive homogeneous observables of degree one pick up `radialScale n`. -/
theorem angularW_first_moment (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) {H : (Fin n → ℝ) → ℝ} (hc : Continuous H) (hp : ∀ x, 0 ≤ H x)
    (hh : ∀ (r : ℝ), 0 ≤ r → ∀ x, H (r • x) = r * H x) :
    let ρ := density (gram D d a) K
    Integrable (fun x => H (angularW D d a K x) * ρ x) (orthant (Fin n)) ∧
    Integrable (fun x => H x * ρ x) (orthant (Fin n)) ∧
    (∫ x, H x * ρ x ∂orthant (Fin n)) =
      radialScale n * ∫ x, H (angularW D d a K x) * ρ x ∂orthant (Fin n) := by
  let W := angularW D d a K
  let ρ := density (gram D d a) K
  let F := fun x => H (W x)
  have hf : Measurable F := hc.measurable.comp
    ((measurable_const.div (gramQuadratic_continuous D d a).sqrt.measurable).smul measurable_id)
  have hρ := density_law hM (gram_continuous D d a) hK (by simpa using hn) D
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (n : ℝ)).bddAbove_image hc.continuousOn
  have hi : Integrable (fun x => F x * ρ x) (orthant (Fin n)) := by
    refine (hρ.finite.const_mul C).mono' (hf.mul hρ.cont.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp _) (hρ.pos x).le)]
    apply mul_le_mul_of_nonneg_right _ (hρ.pos x).le
    exact hC ⟨W x, Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; exact angularW_norm_le hM hn hK hx), rfl⟩
  obtain ⟨hi₁, he⟩ := orthant_radial_first_moment hM hn hK hf (fun x => hp (W x))
    (fun r hr x => congrArg H (angularW_smul D d a K hr x)) hi
  have h : (fun x => radialFactor D d a K x * (F x * ρ x)) =ᵐ[orthant (Fin n)]
      (fun x => H x * ρ x) := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
    unfold F W
    rw [← mul_assoc, ← hh (radialFactor D d a K x) (Real.sqrt_nonneg _),
      radial_smul_angularW hM hn hK hx]
  exact ⟨hi, hi₁.congr h, (integral_congr_ae h.symm).trans he⟩

/-- The angular centroid of the actual normalized orthant law. -/
def angularMean (D : Operator (Fin n)) (d a K : ℝ) (i : Fin n) : ℝ :=
  ∫ x, angularW D d a K x i * density (gram D d a) K x ∂orthant (Fin n)

/-- Absolute row moment; the operator may be different from the one in the Gram. -/
def angularAbsMean (D : Operator (Fin n)) (d a K : ℝ) (L : Operator (Fin n)) (i : Fin n) : ℝ :=
  ∫ x, |L (angularW D d a K x) i| * density (gram D d a) K x ∂orthant (Fin n)

theorem angularW_abs_mean (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ)) (hK : 0 < K)
    (L : Operator (Fin n)) (i : Fin n) :
    (∫ x, |L x i| * density (gram D d a) K x ∂orthant (Fin n)) =
      radialScale n * angularAbsMean D d a K L i := by
  exact (angularW_first_moment hM hn hK (H := fun x => |L x i|)
    ((continuous_apply i).comp L.continuous_of_finiteDimensional).abs
    (fun _ => abs_nonneg _) (by
      intro r hr x; rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr])).2.2

theorem angularW_coordinate_mean (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) (i : Fin n) :
    let ρ := density (gram D d a) K
    Integrable (fun x => ρ x * x i) (orthant (Fin n)) ∧
    (∫ x, ρ x * x i ∂orthant (Fin n)) = radialScale n * angularMean D d a K i := by
  let ρ := density (gram D d a) K
  obtain ⟨_, hi, he⟩ := angularW_first_moment hM hn hK (H := fun x => |x i|)
    (continuous_apply i).abs (fun _ => abs_nonneg _) (by
      intro r hr x; rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr])
  have h : (fun x => |x i| * ρ x) =ᵐ[orthant (Fin n)] (fun x => ρ x * x i) := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
    rw [abs_of_nonneg (hx i), mul_comm]
  refine ⟨hi.congr h, (integral_congr_ae h.symm).trans (he.trans ?_)⟩
  unfold angularMean
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
  rw [abs_of_nonneg (show 0 ≤ angularW D d a K x i from
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hx i))]

theorem angularW_vector_mean (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) :
    (∫ x, density (gram D d a) K x • x ∂orthant (Fin n)) =
      radialScale n • angularMean D d a K := by
  funext i
  rw [eval_integral (f := fun x => density (gram D d a) K x • x)
    (fun j => (angularW_coordinate_mean hM hn hK j).1)]
  exact (angularW_coordinate_mean hM hn hK i).2

/-- Permuting coordinates preserves both the orthant and the regular density. -/
theorem regular_density_perm (d a K : ℝ) (σ : Equiv.Perm (Fin n))
    (f : (Fin n → ℝ) → ℝ) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    (∫ x, τ x * f (fun i => x (σ i)) ∂orthant (Fin n)) =
      ∫ x, τ x * f x ∂orthant (Fin n) := by
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm
  have ht (x : Fin n → ℝ) (r : Fin n) : T x r = x (σ r) := by
    simp [T, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have he : T ⁻¹' Set.Ici 0 = Set.Ici 0 := by
    ext x
    change 0 ≤ T x ↔ 0 ≤ x
    constructor
    · intro h i
      simpa only [ht, Equiv.apply_symm_apply, Pi.zero_apply] using h (σ.symm i)
    · intro h i
      rw [ht]
      exact h (σ i)
  have hq (x : Fin n → ℝ) : gramQuadratic 0 d a (T x) = gramQuadratic 0 d a x := by
    simp only [gramQuadratic, gram, LinearMap.zero_apply, ht, Equiv.sum_comp σ x]
    exact Equiv.sum_comp σ (fun i => x i * (0 + d * x i + a * ∑ j, x j))
  have hp : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  let τ := density (gram (0 : Operator (Fin n)) d a) K
  have hτ (x) : τ (T x) = τ x := by
    change Real.exp (-gramQuadratic 0 d a (T x) / (2*K)) / _ =
      Real.exp (-gramQuadratic 0 d a x / (2*K)) / _
    rw [hq]
  dsimp only [orthant]
  rw [← hp.setIntegral_preimage_emb T.measurableEmbedding (fun x => τ x * f x) (Set.Ici 0), he]
  apply integral_congr_ae
  filter_upwards with x
  rw [hτ, show T x = fun i => x (σ i) from funext (ht x)]

theorem regular_coordinate_mean_eq (d a K : ℝ) (i j : Fin n) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    (∫ x, τ x * x i ∂orthant (Fin n)) = ∫ x, τ x * x j ∂orthant (Fin n) := by
  simpa only [Equiv.swap_apply_right] using
    regular_density_perm d a K (Equiv.swap i j) (fun x => x j)

/-- The actual vector mean is constant, independently of any chosen
description of the angular centroid. -/
theorem regular_vector_mean_eq (hM : Signed (gram (0 : Operator (Fin n)) d a) K)
    (hn : 0 < (n : ℝ)) (hK : 0 < K) (i j : Fin n) :
    let m := ∫ x, density (gram (0 : Operator (Fin n)) d a) K x • x ∂orthant (Fin n)
    m i = m j := by
  have he := eval_integral (f := fun x => density (gram (0 : Operator (Fin n)) d a) K x • x)
    (fun k => (angularW_coordinate_mean hM hn hK k).1)
  exact (he i).trans ((regular_coordinate_mean_eq d a K i j).trans (he j).symm)

/-- A coordinate description of the first moments suffices to recover the
whole regular vector expectation from their average. -/
theorem regular_mean_of_coordinates (hM : Signed (gram (0 : Operator (Fin n)) d a) K)
    (hn : 0 < (n : ℝ)) (hK : 0 < K) {σ S₀ : ℝ} {b₀ : Fin n → ℝ}
    (hb : ∀ i, (∫ x, density (gram (0 : Operator (Fin n)) d a) K x * x i
      ∂orthant (Fin n)) = σ * b₀ i) (hs : n * S₀ = ∑ i, b₀ i) :
    (∫ x, density (gram (0 : Operator (Fin n)) d a) K x • x ∂orthant (Fin n)) =
      (σ * S₀) • (1 : Fin n → ℝ) := by
  funext i
  rw [eval_integral (f := fun x => density (gram (0 : Operator (Fin n)) d a) K x • x)
    (fun j => (angularW_coordinate_mean hM hn hK j).1)]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  apply mul_left_cancel₀ hn.ne'
  rw [mul_left_comm _ σ, hs, Finset.mul_sum]
  have he := sum_congr (s₁ := (univ : Finset (Fin n))) rfl
    (fun j _ => (regular_coordinate_mean_eq d a K i j).trans (hb j))
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using he

theorem regular_mean_of_angularMean (hM : Signed (gram (0 : Operator (Fin n)) d a) K)
    (hn : 0 < (n : ℝ)) (hK : 0 < K) {S₀ : ℝ}
    (hs : n * S₀ = ∑ i : Fin n, angularMean 0 d a K i) :
    (∫ x, density (gram (0 : Operator (Fin n)) d a) K x • x ∂orthant (Fin n)) =
      (radialScale n * S₀) • (1 : Fin n → ℝ) :=
  regular_mean_of_coordinates hM hn hK (fun i => (angularW_coordinate_mean hM hn hK i).2) hs

end

end SphericalCovering.AngularLoss
