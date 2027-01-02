module

public import AngularEntropy
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Orthant equipartition and angular rescaling

The tangent inequality for the exponential gives a polynomial minorant for
an exactly constant integral after dilation. Differentiating this polynomial
at its point of contact avoids differentiating under the integral sign.
-/

@[expose] public section

namespace SphericalCovering.AngularLoss

open Finset MeasureTheory Filter Topology

noncomputable section

variable {n : ℕ} {K d a : ℝ} {D : Operator (Fin n)}

private theorem dilate_orthant {f : (Fin n → ℝ) → ℝ} {r : ℝ} (hr : 0 < r) :
    (Integrable f (orthant (Fin n)) → Integrable (fun x => f (r • x)) (orthant (Fin n))) ∧
    r ^ n * (∫ x, f (r • x) ∂orthant (Fin n)) = ∫ x, f x ∂orthant (Fin n) := by
  let s := Set.Ici (0 : Fin n → ℝ)
  have hs : MeasurableSet s := measurableSet_Ici
  have he : (fun x => s.indicator f (r • x)) = s.indicator (fun x => f (r • x)) := by
    funext x
    have hiff : r • x ∈ s ↔ x ∈ s := by
      constructor
      · exact fun h i => nonneg_of_mul_nonneg_right (h i) hr
      · exact fun h i => mul_nonneg hr.le (h i)
    simp only [Set.indicator, hiff]
  constructor
  · intro hf
    apply (integrable_indicator_iff hs).mp
    rw [← he]
    exact ((integrable_indicator_iff hs).mpr hf).comp_smul hr.ne'
  · have h := Measure.integral_comp_smul_of_nonneg volume (s.indicator f) r (hR := hr.le)
    rw [he, integral_indicator hs, integral_indicator hs, Module.finrank_pi,
      Fintype.card_fin, smul_eq_mul] at h
    exact (congrArg (r ^ n * ·) h).trans (mul_inv_cancel_left₀ (pow_ne_zero n hr.ne') _)

private theorem contact {A B : ℝ} (hK : 0 < K)
    (h : ∀ r : ℝ, 0 < r → r ^ n * (A + (1-r^2) * (B / (2*K))) ≤ A) :
    B = n * K * A := by
  have hm : IsLocalMax (fun r : ℝ => r ^ n * (A + (1-r^2) * (B / (2*K)))) 1 := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with r hr
    simpa only [one_pow, sub_self, zero_mul, add_zero, one_mul] using h r hr
  have hd := hm.hasDerivAt_eq_zero (((hasDerivAt_id' (1 : ℝ)).fun_pow n).mul
    (((((hasDerivAt_id' (1 : ℝ)).fun_pow 2).const_sub 1).mul_const (B / (2*K))).const_add A))
  simp only [one_pow, mul_one, Nat.cast_ofNat, sub_self, zero_mul, add_zero, one_mul] at hd
  field_simp at hd
  linarith only [hd]

/-- The quadratic form of the actual Gram, without a factor of `1/(2K)`. -/
def gramQuadratic (D : Operator (Fin n)) (d a : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * gram D d a x i

theorem gramQuadratic_smul (D : Operator (Fin n)) (d a r : ℝ) (x : Fin n → ℝ) :
    gramQuadratic D d a (r • x) = r ^ 2 * gramQuadratic D d a x := by
  unfold gramQuadratic
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [gram, map_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem gramQuadratic_continuous (D : Operator (Fin n)) (d a : ℝ) :
    Continuous (gramQuadratic D d a) :=
  continuous_finsetSum univ fun i _ =>
    (continuous_apply i).mul ((continuous_apply i).comp (gram_continuous D d a))

private theorem density_tangent (hm : 0 < mass (gram D d a) K) (r : ℝ) (x : Fin n → ℝ) :
    let ρ := density (gram D d a) K
    ρ x + (1-r^2) * (gramQuadratic D d a x * ρ x / (2*K)) ≤ ρ (r • x) := by
  let Q := gramQuadratic D d a
  let ρ := density (gram D d a) K
  have hp : 0 < ρ x := div_pos (Real.exp_pos _) hm
  have he : Real.exp ((1-r^2)*Q x/(2*K)) * ρ x = ρ (r • x) := by
    change Real.exp _ * (Real.exp (-Q x / (2*K)) / _) = Real.exp (-Q (r • x) / (2*K)) / _
    rw [← mul_div_assoc, ← Real.exp_add, show Q (r • x) = r^2 * Q x from
      gramQuadratic_smul D d a r x]
    congr 2
    ring
  change ρ x + (1-r^2) * (Q x * ρ x / (2*K)) ≤ ρ (r • x)
  rw [← he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp ((1-r^2)*Q x/(2*K))) hp.le)
  ring

private theorem quadratic_nonneg (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) (x : Fin n → ℝ) : 0 ≤ gramQuadratic D d a x := by
  have h := hM x
  rw [Fintype.card_fin] at h
  exact nonneg_of_mul_nonneg_right ((mul_nonneg hK.le (sq_nonneg _)).trans h) hn

/-- Equipartition holds even after multiplying by a nonnegative statistic
constant along rays. The signed inequality suffices on the orthant, so no
lower eigenvalue estimate or nonsingularity hypothesis is needed. -/
theorem orthant_radial_moment (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) {F : (Fin n → ℝ) → ℝ} (hf : Measurable F) (hp : ∀ x, 0 ≤ F x)
    (hray : ∀ (r : ℝ), 0 < r → ∀ x, F (r • x) = F x)
    (hi : Integrable (fun x => F x * density (gram D d a) K x) (orthant (Fin n))) :
    let ρ := density (gram D d a) K
    Integrable (fun x => gramQuadratic D d a x * (F x * ρ x)) (orthant (Fin n)) ∧
    (∫ x, gramQuadratic D d a x * (F x * ρ x) ∂orthant (Fin n)) =
      n * K * ∫ x, F x * ρ x ∂orthant (Fin n) := by
  let ρ := density (gram D d a) K
  let f := fun x => F x * ρ x
  let g := fun x => gramQuadratic D d a x * f x
  have hn' : 0 < (Fintype.card (Fin n) : ℝ) := by simpa using hn
  have hm := mass_pos hM (gram_continuous D d a) hK hn'
  have hρ := density_law hM (gram_continuous D d a) hK hn' D
  have ht (r : ℝ) (hr : 0 < r) (x) : f x + (1-r^2) * (g x / (2*K)) ≤ f (r • x) := by
    unfold g f
    rw [hray r hr]
    unfold ρ
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (density_tangent hm r x) (hp x))
    ring
  have hg : Integrable g (orthant (Fin n)) := by
    have hhalf : (0 : ℝ) < 1/2 := by norm_num
    refine (((dilate_orthant hhalf).1 hi).const_mul (4*K)).mono'
      (((gramQuadratic_continuous D d a).measurable.mul (hf.mul hρ.cont.measurable)).aestronglyMeasurable) ?_
    filter_upwards with x
    have hfx : 0 ≤ f x := mul_nonneg (hp x) (hρ.pos x).le
    have hgx : 0 ≤ g x := mul_nonneg (quadratic_nonneg hM hn hK x) hfx
    rw [Real.norm_eq_abs, abs_of_nonneg hgx]
    change g x ≤ 4*K * f ((1/2 : ℝ) • x)
    have hb := ht _ hhalf x
    field_simp at hb
    linarith only [hb, mul_nonneg hK.le hfx, hgx]
  refine ⟨hg, contact hK fun r hr => ?_⟩
  obtain ⟨hir', her⟩ := dilate_orthant (f := fun x => F x * ρ x) hr
  have hir := hir' hi
  have h := integral_mono (hi.add ((hg.div_const (2*K)).const_mul (1-r^2))) hir (ht r hr)
  simp only [Pi.add_apply] at h
  rw [integral_add hi ((hg.div_const (2*K)).const_mul (1-r^2)), integral_const_mul,
    integral_div] at h
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg hr.le n)).trans_eq her

/-- In particular the orthant Gaussian satisfies `E[wᵀGw] = nK`. -/
theorem orthant_equipartition (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) :
    (∫ x, gramQuadratic D d a x * density (gram D d a) K x ∂orthant (Fin n)) = n * K := by
  have h := density_law hM (gram_continuous D d a) hK (by simpa using hn) D
  simpa only [one_mul, h.prob, mul_one] using (orthant_radial_moment hM hn hK
    (F := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ _ _ => rfl)
    (by simpa only [one_mul] using h.finite)).2

/-- Positive definiteness gives (M) at some positive temperature by compactness.
The temperature used for this auxiliary estimate need not be the one of interest. -/
private theorem signed_at_some_temperature (hn : 0 < (n : ℝ))
    (hG : ∀ x ≠ 0, 0 < gramQuadratic D d a x) :
    ∃ T : ℝ, 0 < T ∧ Signed (gram D d a) T := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by exact_mod_cast hn)
  let R := fun x : Fin n → ℝ => gramQuadratic D d a x / (1 + (∑ i, x i)^2)
  have hc : Continuous R := (gramQuadratic_continuous D d a).div
    (continuous_const.add ((continuous_finsetSum univ fun i _ => continuous_apply i).pow 2))
    (fun x => by positivity)
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hpos : 0 < R u := div_pos (hG u (by
    intro he; simp [he] at hu)) (by positivity)
  refine ⟨n * R u, mul_pos hn hpos, fun x => ?_⟩
  rw [Fintype.card_fin, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hn.le
  by_cases hx : x = 0
  · simp [hx]
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ Metric.sphere 0 1 := by
    unfold y
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hb : R u * (∑ i, y i)^2 ≤ gramQuadratic D d a y := by
    have h : R u ≤ R y := hmin hy
    have h' := (le_div_iff₀ (show 0 < 1 + (∑ i, y i)^2 by positivity)).mp h
    linarith only [h', hpos]
  simp only [y, gramQuadratic_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_pow] at hb
  rw [mul_left_comm] at hb
  exact le_of_mul_le_mul_left hb (sq_pos_of_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)))

/-- Equipartition for every positive definite Gram at arbitrary positive
temperature, without assuming the signed inequality at that temperature. -/
theorem orthant_equipartition_of_posDef (hn : 0 < (n : ℝ)) (hK : 0 < K)
    (hG : ∀ x ≠ 0, 0 < gramQuadratic D d a x) :
    (∫ x, gramQuadratic D d a x * density (gram D d a) K x ∂orthant (Fin n)) = n * K := by
  obtain ⟨T, ht, hM⟩ := signed_at_some_temperature hn hG
  let r := Real.sqrt (T / K)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos ht hK)
  have hr2 : r^2 = T / K := Real.sq_sqrt (div_pos ht hK).le
  let G := gram D d a
  have hw (x : Fin n → ℝ) : weight G T (r • x) = weight G K x := by
    change Real.exp (-gramQuadratic D d a (r • x) / (2*T)) =
      Real.exp (-gramQuadratic D d a x / (2*K))
    rw [gramQuadratic_smul, hr2]
    congr 1
    field_simp
  have hm : r^n * mass G K = mass G T := by
    simpa only [mass, hw] using (dilate_orthant (f := weight G T) hr).2
  have hd (x : Fin n → ℝ) : r^n * density G T (r • x) = density G K x := by
    rw [density, density, hw, ← hm, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero n hr.ne')]
  have h := (dilate_orthant (f := fun x => gramQuadratic D d a x * density G T x) hr).2
  rw [orthant_equipartition hM hn ht, ← integral_const_mul] at h
  have he (x : Fin n → ℝ) :
      r^n * (gramQuadratic D d a (r • x) * density G T (r • x)) =
        r^2 * (gramQuadratic D d a x * density G K x) := by
    rw [mul_left_comm, hd, gramQuadratic_smul, mul_assoc]
  simp only [he, integral_const_mul, hr2] at h
  change (∫ x, gramQuadratic D d a x * density G K x ∂orthant (Fin n)) = _
  exact mul_left_cancel₀ (div_pos ht hK).ne' (h.trans (by field_simp))

/-- The angular coordinate `W = √(nK) w / √(wᵀGw)`, extended by zero at the origin. -/
def angularW (D : Operator (Fin n)) (d a K : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (Real.sqrt (n*K) / Real.sqrt (gramQuadratic D d a x)) • x

theorem angularW_smul (D : Operator (Fin n)) (d a K : ℝ) {r : ℝ} (hr : 0 < r)
    (x : Fin n → ℝ) : angularW D d a K (r • x) = angularW D d a K x := by
  unfold angularW
  rw [gramQuadratic_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le, smul_smul,
    ← div_div, div_mul_eq_mul_div, div_mul_cancel₀ _ hr.ne']

private theorem sum_bound (hM : Signed (gram D d a) K) (hK : 0 < K)
    {x : Fin n → ℝ} (hx : 0 ≤ x) (i : Fin n) :
    K * x i ^ 2 ≤ n * gramQuadratic D d a x := by
  have h := hM x
  rw [Fintype.card_fin] at h
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i)
    (single_le_sum (f := x) (fun j _ => hx j) (mem_univ i)) 2) hK.le).trans h

theorem angularW_quadratic (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) {x : Fin n → ℝ} (hx : 0 ≤ x) (hx' : x ≠ 0) :
    gramQuadratic D d a (angularW D d a K x) = n*K := by
  have hq := quadratic_nonneg hM hn hK x
  have hne : gramQuadratic D d a x ≠ 0 := by
    intro hz
    apply hx'
    funext i
    have h := sum_bound hM hK hx i
    rw [hz, mul_zero] at h
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h hK) (sq_nonneg _))
  rw [angularW, gramQuadratic_smul, div_pow, Real.sq_sqrt (mul_pos hn hK).le,
    Real.sq_sqrt hq, div_mul_cancel₀ _ hne]

theorem angularW_norm_le (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) {x : Fin n → ℝ} (hx : 0 ≤ x) : ‖angularW D d a K x‖ ≤ n := by
  by_cases hz : x = 0
  · simp [hz, angularW]
  have hw : 0 ≤ angularW D d a K x :=
    fun i => mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hx i)
  apply (pi_norm_le_iff_of_nonneg hn.le).mpr
  intro i
  have h := sum_bound hM hK hw i
  rw [angularW_quadratic hM hn hK hx hz] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (hw i)]
  apply le_of_sq_le_sq _ hn.le
  exact le_of_mul_le_mul_left (h.trans_eq (by ring)) hK

/-- Transfer any continuous nonnegative homogeneous quadratic statistic from
the Gaussian coordinates to the rescaled angular coordinates. -/
theorem angularW_moment (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) {H : (Fin n → ℝ) → ℝ} (hc : Continuous H) (hp : ∀ x, 0 ≤ H x)
    (hh : ∀ (r : ℝ) x, H (r • x) = r^2 * H x) :
    let ρ := density (gram D d a) K
    Integrable (fun x => H (angularW D d a K x) * ρ x) (orthant (Fin n)) ∧
    (∫ x, H (angularW D d a K x) * ρ x ∂orthant (Fin n)) =
      ∫ x, H x * ρ x ∂orthant (Fin n) := by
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
  have h := (orthant_radial_moment hM hn hK hf (fun x => hp (W x))
    (fun r hr x => congrArg H (angularW_smul D d a K hr x)) hi).2
  refine ⟨hi, mul_left_cancel₀ (mul_pos hn hK).ne' ?_⟩
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
  have he : gramQuadratic D d a x * F x = n*K * H x := by
    unfold F W
    by_cases hz : x = 0
    · have h0 : H 0 = 0 := by simpa using hh 0 x
      simp [hz, angularW, h0]
    have hq := angularW_quadratic hM hn hK hx hz
    rw [angularW, gramQuadratic_smul] at hq
    rw [angularW, hh, mul_left_comm, ← mul_assoc, hq]
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * ρ x) he).trans (mul_assoc _ _ _))

/-- The operator in the observable need not be the one in the Gram:
this also gives the regular-reference identity using `D = 0`. -/
theorem angularW_energy (hM : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) (L : Operator (Fin n)) :
    (∫ x, deformationSq L (angularW D d a K x) * density (gram D d a) K x
      ∂orthant (Fin n)) = energy (gram D d a) K L := by
  have hh (r : ℝ) (x : Fin n → ℝ) :
      deformationSq L (r • x) = r^2 * deformationSq L x := by
    simp only [deformationSq, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  exact (angularW_moment hM hn hK (deformationSq_continuous L)
    (deformationSq_nonneg L) hh).2.trans
      (density_law hM (gram_continuous D d a) hK (by simpa using hn) L).value

end

end SphericalCovering.AngularLoss
