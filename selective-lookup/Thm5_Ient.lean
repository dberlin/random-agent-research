module

public import Theorem5Statement

/-! # Theorem 5: the entropy deficit `I` -/

@[expose] public section

namespace SelectiveLookup

open Real Finset Set Filter Topology

theorem Ient_eq_binEntropy (z : ℝ) : Ient z = log 2 - binEntropy ((1 + z) / 2) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Ient, negMulLog_def]
  have h1 : (1 - (1 + z) / 2) = (1 - z) / 2 := by ring
  rw [h1]
  rcases eq_or_ne (1 + z) 0 with h | h
  · have h2 : 1 - z = 2 := by linarith
    simp [h, h2]
  rcases eq_or_ne (1 - z) 0 with h' | h'
  · have h2 : 1 + z = 2 := by linarith
    simp [h', h2]
  · rw [log_div h two_ne_zero, log_div h' two_ne_zero]
    ring

theorem continuous_Ient : Continuous Ient := by
  have : Ient = fun z => log 2 - binEntropy ((1 + z) / 2) := funext Ient_eq_binEntropy
  rw [this]
  fun_prop

theorem Ient_nonneg (z : ℝ) : 0 ≤ Ient z := by
  rw [Ient_eq_binEntropy]
  linarith [binEntropy_le_log_two (p := (1 + z) / 2)]

theorem Ient_le_log_two {z : ℝ} (h0 : -1 ≤ z) (h1 : z ≤ 1) : Ient z ≤ log 2 := by
  rw [Ient_eq_binEntropy]
  linarith [binEntropy_nonneg (p := (1 + z) / 2) (by linarith) (by linarith)]

@[simp] theorem Ient_zero : Ient 0 = 0 := by simp [Ient]

@[simp] theorem Ient_one : Ient 1 = log 2 := by
  unfold Ient
  norm_num

theorem Ient_neg (z : ℝ) : Ient (-z) = Ient z := by
  unfold Ient
  rw [show 1 + -z = 1 - z by ring, show 1 - -z = 1 + z by ring]
  ring

theorem Ient_abs (z : ℝ) : Ient |z| = Ient z := by
  rcases abs_cases z with h | h <;> rw [h.1]
  exact Ient_neg z

theorem convexOn_Ient : ConvexOn ℝ (Icc (-1) 1) Ient := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have h := strictConcave_binEntropy.concaveOn.2 (x := (1 + x) / 2) (y := (1 + y) / 2)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : (1 + (a * x + b * y)) / 2 = a * ((1 + x) / 2) + b * ((1 + y) / 2) := by
    linear_combination (-(1 : ℝ) / 2) * hab
  rw [Ient_eq_binEntropy, Ient_eq_binEntropy, Ient_eq_binEntropy, e]
  have : a * log 2 + b * log 2 = log 2 := by rw [← add_mul, hab, one_mul]
  linarith

/-- Convexity and `I(0) = 0`: scaling a vector scales its cost at least as much. -/
theorem Ient_scale_le {z lam : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Ient (lam * z) ≤ lam * Ient z := by
  have h := convexOn_Ient.2 (x := z) (y := 0) ⟨by linarith, hz1⟩ ⟨by norm_num, by norm_num⟩
    h0 (sub_nonneg.mpr h1) (by ring)
  simpa using h

theorem hasStrictDerivAt_Ient {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasStrictDerivAt Ient (artanh z) z := by
  have h1 : (1 + z) ≠ 0 := by linarith [hz.1]
  have h2 : (1 - z) ≠ 0 := by linarith [hz.2]
  have a1 : HasStrictDerivAt (fun y : ℝ => 1 + y) 1 z := (hasStrictDerivAt_id z).const_add 1
  have a2 : HasStrictDerivAt (fun y : ℝ => 1 - y) (-1) z := (hasStrictDerivAt_id z).const_sub 1
  have b1 := a1.mul (a1.log h1)
  have b2 := a2.mul (a2.log h2)
  have key : HasStrictDerivAt Ient
      ((1 * log (1 + z) + (1 + z) * (1 / (1 + z)) +
        (-1 * log (1 - z) + (1 - z) * (-1 / (1 - z)))) / 2) z := (b1.add b2).div_const 2
  convert key using 1
  rw [artanh_eq_half_log ⟨hz.1.le, hz.2.le⟩, log_div h1 h2]
  field_simp
  ring

theorem hasDerivAt_Ient {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) : HasDerivAt Ient (artanh z) z :=
  (hasStrictDerivAt_Ient hz).hasDerivAt

theorem strictMonoOn_Ient : StrictMonoOn Ient (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_Ient.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_Ient ⟨by linarith [hx.1], hx.2⟩).deriv]
  exact artanh_pos hx

theorem tanh_nonneg' {v : ℝ} (hv : 0 ≤ v) : 0 ≤ tanh v := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr hv) (cosh_pos v).le

theorem Ient_tanh (v : ℝ) : Ient (tanh v) = v * tanh v - log (cosh v) := by
  have hc := cosh_pos v
  have e1 : 1 + tanh v = exp v / cosh v := by
    rw [tanh_eq_sinh_div_cosh, ← cosh_add_sinh]
    field_simp
  have e2 : 1 - tanh v = exp (-v) / cosh v := by
    rw [tanh_eq_sinh_div_cosh, ← cosh_sub_sinh]
    field_simp
  have l1 : log (1 + tanh v) = v - log (cosh v) := by
    rw [e1, log_div (exp_pos v).ne' hc.ne', log_exp]
  have l2 : log (1 - tanh v) = -v - log (cosh v) := by
    rw [e2, log_div (exp_pos _).ne' hc.ne', log_exp]
  unfold Ient
  rw [l1, l2]
  ring

/-- A positive derivative makes the function larger just to the right. -/
theorem eventually_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' a : ℝ} (h : HasDerivAt f f' a)
    (hf' : 0 < f') : ∀ᶠ x in 𝓝[>] a, f a < f x := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hf')
  have h2 : ∀ᶠ x in 𝓝[>] a, 0 < slope f a x :=
    h1.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  filter_upwards [h2, self_mem_nhdsWithin] with x hx hxa
  rw [slope_def_field] at hx
  have := (div_pos_iff_of_pos_right (sub_pos.mpr hxa)).mp hx
  linarith

variable {I A : Type*} [Fintype A]

theorem continuous_Jcost : Continuous (Jcost : (A → ℝ) → ℝ) :=
  continuous_finsetSum _ fun a _ => continuous_Ient.comp (continuous_apply a)

theorem Jcost_nonneg (z : A → ℝ) : 0 ≤ Jcost z := sum_nonneg fun a _ => Ient_nonneg (z a)

theorem continuous_rowMean (p : I → A → ℝ) (i : I) : Continuous fun z : A → ℝ => rowMean p z i :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_apply a)

theorem rowMean_nonneg {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {z : A → ℝ} (hz : ∀ a, 0 ≤ z a)
    (i : I) : 0 ≤ rowMean p z i := sum_nonneg fun a _ => mul_nonneg (hp i a) (hz a)

theorem rowMean_mono {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {z z' : A → ℝ}
    (hz : ∀ a, z a ≤ z' a) (i : I) : rowMean p z i ≤ rowMean p z' i :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hz a) (hp i a)

theorem rowMean_le_one {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) (hsum : ∀ i, ∑ a, p i a = 1)
    {z : A → ℝ} (hz : ∀ a, z a ≤ 1) (i : I) : rowMean p z i ≤ 1 := by
  rw [← hsum i]
  exact sum_le_sum fun a _ => mul_le_of_le_one_right (hp i a) (hz a)

end SelectiveLookup
