module

public import AngularPolar
public import ChartGaussian
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace SphericalCovering.AngularLoss

open MeasureTheory Finset Module

noncomputable section

variable {n : ℕ} {Q : (Fin n → ℝ) → ℝ} {K : ℝ}

local notation "gauss" => SphericalCovering.density

/-- The whole line and the positive ray share the very same transverse coordinates. -/
def rayRatio (Q : (Fin n → ℝ) → ℝ) (i : Fin n) (w : Fin n → ℝ) :=
  (∫ y : ℝ, gauss Q (Function.update w i y)) /
    (∫ y in Set.Ioi (0 : ℝ), gauss Q (Function.update w i y))

def rayMean (Q : (Fin n → ℝ) → ℝ) (i : Fin n) :=
  (∫ w in positiveCone n, rayRatio Q i w * gauss Q w) /
    (∫ w in positiveCone n, gauss Q w)

theorem measurable_rayRatio (hc : Continuous Q) (i : Fin n) : Measurable (rayRatio Q i) := by
  have hg : Continuous (gauss Q) := by unfold SphericalCovering.density; fun_prop
  have h : StronglyMeasurable (Function.uncurry fun w y => gauss Q (Function.update w i y)) :=
    (hg.comp (continuous_fst.update i continuous_snd)).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume)).measurable.div
    (h.integral_prod_right (ν := volume.restrict (Set.Ioi 0))).measurable

private theorem ray_fubini {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {g : ℝ × α → ℝ} (hi : Integrable g (volume.prod μ)) (hp : ∀ z, 0 < g z)
    {r : α → ℝ} (hr : ∀ x, r x = (∫ t, g (t,x)) / (∫ t in Set.Ioi (0 : ℝ), g (t,x)))
    {f : ℝ × α → ℝ} (hf : Measurable f) (he : ∀ t x, f (t,x) = r x * g (t,x)) :
    let ν := (volume : Measure ℝ).restrict (Set.Ioi 0)
    Integrable f (ν.prod μ) ∧ (∫ z, f z ∂ν.prod μ) = ∫ z, g z ∂volume.prod μ := by
  intro ν
  have h : ∀ᵐ x ∂μ, (∫ t, f (t,x) ∂ν) = ∫ t, g (t,x) := by
    filter_upwards [hi.prod_left_ae] with x hx
    have hpos : 0 < ∫ t in Set.Ioi (0 : ℝ), g (t,x) := by
      apply (setIntegral_pos_iff_support_of_nonneg_ae (f := fun t => g (t,x))
        (Filter.Eventually.of_forall (fun _ => (hp _).le)) hx.integrableOn).mpr
      have hs : Function.support (fun t => g (t,x)) = Set.univ :=
        Set.eq_univ_of_forall fun _ => (hp _).ne'
      rw [hs, Set.univ_inter]
      exact isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩
    simp only [he, integral_const_mul, hr, ν, div_mul_cancel₀ _ hpos.ne']
  have hf' : Integrable f (ν.prod μ) := by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hi.prod_left_ae] with x hx
      simp only [he]
      exact (hx.integrableOn (s := Set.Ioi 0)).const_mul _
    · refine hi.integral_prod_right.congr ?_
      filter_upwards [h] with x hx
      rw [← hx]
      apply integral_congr_ae
      filter_upwards with t
      have hn : 0 ≤ r x := by
        rw [hr]
        exact div_nonneg (integral_nonneg fun _ => (hp _).le) (integral_nonneg fun _ => (hp _).le)
      rw [Real.norm_eq_abs, he, abs_of_nonneg (mul_nonneg hn (hp _).le)]
  exact ⟨hf', by rw [integral_prod_symm _ hf', integral_prod_symm _ hi]; exact integral_congr_ae h⟩

/-- The conditional ratio is integrable, and replacing the half-line by the line
costs exactly this factor, not a ratio of unconditional marginal densities. -/
theorem rayRatio_integral (hc : Continuous Q) (hi : Integrable (gauss Q)) (i : Fin n) :
    IntegrableOn (fun w => rayRatio Q i w * gauss Q w) (positiveCone n) ∧
    (∫ w in positiveCone n, rayRatio Q i w * gauss Q w) = ∫ w in freedCone i, gauss Q w := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
    have hm := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
    have ei (z : ℝ × (Fin m → ℝ)) : e z i = z.1 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have ej (z : ℝ × (Fin m → ℝ)) (j : Fin m) : e z (i.succAbove j) = z.2 j := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hfree (z : ℝ × (Fin m → ℝ)) : e z ∈ freedCone i ↔ z.2 ∈ positiveCone m := by
      constructor
      · intro h j
        rw [← ej z j]
        exact h _ (i.succAbove_ne j)
      · intro h j hj
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [ej]
        exact h k
    have ha : e ⁻¹' freedCone i = Set.univ ×ˢ positiveCone m := by
      ext z; simp only [Set.mem_preimage, hfree, Set.mem_prod, Set.mem_univ, true_and]
    have hb : e ⁻¹' positiveCone (m+1) = Set.Ioi 0 ×ˢ positiveCone m := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, ← ei z, ← hfree z]
      exact ⟨fun h => ⟨h i, fun j _ => h j⟩, fun h j => by
        by_cases hj : j = i
        · exact hj.symm ▸ h.1
        · exact h.2 j hj⟩
    have hu (x : Fin m → ℝ) (s t : ℝ) : Function.update (e (s,x)) i t = e (t,x) := by
      funext j
      by_cases hj : j = i
      · simp [hj, ei]
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [Function.update_of_ne hj, ej, ej]
    let f := fun w => rayRatio Q i w * gauss Q w
    have hg : Continuous (gauss Q) := by unfold SphericalCovering.density; fun_prop
    have hf : Measurable f := (measurable_rayRatio hc i).mul hg.measurable
    have hi' := (hm.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (hi.integrableOn (s := freedCone i))
    rw [ha, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi'
    have h := ray_fubini (g := gauss Q ∘ e) hi' (fun _ => Real.exp_pos _)
      (r := fun x => rayRatio Q i (e (0,x))) (fun x => by simp only [rayRatio, hu, Function.comp_apply])
      (hf.comp e.measurable) (fun t x => by simp only [Function.comp_apply, f, rayRatio, hu])
    change IntegrableOn f _ ∧ (∫ w in positiveCone (m+1), f w) = _
    rw [← hm.integrableOn_comp_preimage e.measurableEmbedding,
      ← hm.setIntegral_preimage_emb e.measurableEmbedding f,
      ← hm.setIntegral_preimage_emb e.measurableEmbedding (gauss Q), ha, hb,
      IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_univ]
    exact h

theorem rayMean_sum (hc : Continuous Q) (hi : Integrable (gauss Q)) :
    (∑ i, rayMean Q i) = price Q := by
  simp only [rayMean, (rayRatio_integral hc hi _).2, ← Finset.sum_div, freed_price hi]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem rayMean_gap (B : Basis (Fin n) ℝ E) (hn : 1 < n) (hK : 0 < K) (hKn : K < n)
    (c f₀ : ℝ) :
    (∑ i, (c * rayMean (basisForm B) i - f₀)) - (∑ i, (c * rayMean (regularForm n K) i - f₀)) =
      c * (price (basisForm B) - regularPrice n K) := by
  let := Module.Finite.of_basis B
  have hc : Continuous (basisForm B) := B.equivFun.symm.continuous_of_finiteDimensional.norm.pow 2
  have hr : Continuous (regularForm n K) := by unfold regularForm; fun_prop
  rw [sum_sub_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    rayMean_sum hc (basis_integrable B), rayMean_sum hr (regular_integrable hn hK hKn),
    sub_sub_sub_cancel_right, mul_sub, regularPrice]

/-- `Z^n` after integrating out the common radial scale. -/
def angularKernel (n : ℕ) (x y : ℝ) : ℝ :=
  (1 + (2*x*y + y^2) / (n : ℝ)) ^ (-(n : ℝ) / 2)

def angularM (n : ℕ) (x : ℝ) := ∫ y in Set.Ioi (0 : ℝ), angularKernel n x y

def angularG₀ (n : ℕ) (x : ℝ) : ℝ :=
  (1 - x^2 / (n : ℝ)) ^ (-((n : ℝ) - 1) / 2)

private theorem kernel_zero_integrable (hn : 1 < n) : Integrable (angularKernel n 0) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have h := (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
    (r := n) (by simpa using hn')).comp_smul (inv_ne_zero (Real.sqrt_pos.mpr hp).ne')
  convert h using 1
  funext y
  rw [angularKernel, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hp.le]
  congr 2
  ring

theorem angularM_zero_pos (hn : 1 < n) : 0 < angularM n 0 := by
  have hp (y : ℝ) : 0 < angularKernel n 0 y := by
    simp only [angularKernel, mul_zero, zero_mul, zero_add]
    positivity
  apply (setIntegral_pos_iff_support_of_nonneg_ae (f := angularKernel n 0)
    (Filter.Eventually.of_forall fun y => (hp y).le) (kernel_zero_integrable hn).integrableOn).mpr
  rw [show Function.support (angularKernel n 0) = Set.univ from
    Set.eq_univ_of_forall fun y => (hp y).ne', Set.univ_inter]
  exact isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩

/-- Completing the square on the freed ray, including the Jacobian. -/
theorem angularKernel_whole (hn : 1 < n) {x : ℝ} (hx : x^2 < n) :
    (∫ y, angularKernel n x y) = 2 * angularM n 0 * angularG₀ n x := by
  have hp : (0 : ℝ) < n := (sq_nonneg x).trans_lt hx
  let u := 1 - x^2 / (n : ℝ)
  have hu : 0 < u := sub_pos.mpr ((div_lt_one hp).mpr hx)
  have h0 : (∫ y, angularKernel n 0 y) = 2 * angularM n 0 := by
    have hsym := integral_comp_neg_Ioi 0 (angularKernel n 0)
    simp only [neg_zero, angularKernel, neg_sq, mul_zero, zero_mul, zero_add] at hsym
    rw [← integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi (kernel_zero_integrable hn),
      Set.compl_Ioi, two_mul]
    simp only [angularM, angularKernel, mul_zero, zero_mul, zero_add, hsym]
  have he (y : ℝ) : angularKernel n x y =
      u ^ (-(n : ℝ)/2) * angularKernel n 0 ((y+x) / Real.sqrt u) := by
    simp only [angularKernel, mul_zero, zero_mul, zero_add]
    rw [← Real.mul_rpow hu.le (by positivity)]
    congr 1
    rw [div_pow, Real.sq_sqrt hu.le, mul_add, mul_one, ← mul_div_assoc,
      mul_div_cancel₀ _ hu.ne']
    unfold u
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_add_right_eq_self (fun y => angularKernel n 0 (y / Real.sqrt u)),
    Measure.integral_comp_div, abs_of_nonneg (Real.sqrt_nonneg _), smul_eq_mul, h0,
    Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hu, mul_comm, angularG₀]
  rw [show -(n : ℝ)/2 + 1/2 = -((n : ℝ)-1)/2 by ring]

/-- The radial integral at unit quadratic form. -/
def radialConstant (n : ℕ) :=
  ∫ r in Set.Ioi (0 : ℝ), r^(n-1) * Real.exp (-(1/2 : ℝ)*r^2)

theorem radialConstant_pos (n : ℕ) : 0 < radialConstant n := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1/2 by norm_num)
    (s := ((n-1 : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (n-1)])
  simp only [Real.rpow_natCast] at hi
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).mpr
  · refine lt_of_lt_of_le (isOpen_Ioi.measure_pos volume
      (show (Set.Ioi (0 : ℝ)).Nonempty from ⟨1, zero_lt_one⟩)) (measure_mono ?_)
    intro y hy
    have : 0 < y := hy
    exact ⟨ne_of_gt (by dsimp; positivity), hy⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have : 0 < y := hy
    positivity

theorem radialGaussian_integral (hn : 1 < n) {q : ℝ} (hq : 0 < q) :
    (∫ r in Set.Ioi (0 : ℝ), r^(n-1) * Real.exp (-(r^2*q)/2)) =
      radialConstant n * q ^ (-(n : ℝ)/2) := by
  let s := Real.sqrt q
  have hs : 0 < s := Real.sqrt_pos.mpr hq
  have he (r : ℝ) : s^(n-1) * (r^(n-1) * Real.exp (-(r^2*q)/2)) =
      (s*r)^(n-1) * Real.exp (-(1/2 : ℝ)*(s*r)^2) := by
    rw [mul_pow, mul_pow, show s^2 = q from Real.sq_sqrt hq.le, ← mul_assoc]
    congr 2
    ring
  have h := integral_comp_mul_left_Ioi'
    (fun r : ℝ => r^(n-1) * Real.exp (-(1/2 : ℝ)*r^2)) 0 hs
  simp only [← he, integral_const_mul, mul_zero, smul_eq_mul] at h
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
  have hq' : q ^ (-(n : ℝ)/2) = (s^n)⁻¹ := by
    rw [neg_div, Real.rpow_neg hq.le, show (n : ℝ)/2 = 1/2*(n : ℝ) by ring,
      Real.rpow_mul_natCast hq.le, ← Real.sqrt_eq_rpow]
  rw [hq', ← div_eq_mul_inv, eq_div_iff (pow_ne_zero n hs.ne'), mul_comm]
  exact h

/-- The conditional ray ratio *after* radial averaging. The Gaussian ray ratio
at an individual transverse point need not itself be homogeneous. -/
def radialRayRatio (n : ℕ) (x : ℝ) :=
  let f := fun y : ℝ => ∫ r in Set.Ioi (0 : ℝ), r^(n-1) *
    Real.exp (-(r^2*(1 + (2*x*y + y^2) / (n : ℝ)))/2)
  (∫ y, f y) / (∫ y in Set.Ioi (0 : ℝ), f y)

theorem radialRayRatio_eq (hn : 1 < n) {x : ℝ} (hx : x^2 < n) (L₀ : ℝ) :
    L₀ / (2 * angularM n 0) * radialRayRatio n x = L₀ * angularG₀ n x / angularM n x := by
  have hp : (0 : ℝ) < n := (sq_nonneg x).trans_lt hx
  have hq (y : ℝ) : 0 < 1 + (2*x*y + y^2) / (n : ℝ) := by
    field_simp
    nlinarith [sq_nonneg (x+y)]
  unfold radialRayRatio
  dsimp only
  simp only [radialGaussian_integral hn (hq _), integral_const_mul]
  change _ * (radialConstant n * (∫ y, angularKernel n x y) /
    (radialConstant n * angularM n x)) = _
  rw [mul_div_mul_left _ _ (radialConstant_pos n).ne', angularKernel_whole hn hx,
    ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (mul_pos two_pos (angularM_zero_pos hn)).ne']

/-- With the normalization of `radialRayRatio_eq`, the centering constant cancels
and the sign of the comparison is unchanged. -/
theorem angularRay_price_gap (B : Basis (Fin n) ℝ E) (hn : 1 < n) (hK : 0 < K) (hKn : K < n)
    {L₀ : ℝ} (hL : 0 < L₀) (f₀ : ℝ) :
    let c := L₀ / (2 * angularM n 0)
    0 < c ∧
      (∑ i, (c * rayMean (basisForm B) i - f₀)) - (∑ i, (c * rayMean (regularForm n K) i - f₀)) =
        c * (price (basisForm B) - regularPrice n K) :=
  ⟨div_pos hL (mul_pos two_pos (angularM_zero_pos hn)), rayMean_gap B hn hK hKn _ f₀⟩

end
end SphericalCovering.AngularLoss
