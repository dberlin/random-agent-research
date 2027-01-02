module

public import ScalarLogConcave
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

namespace SphericalCovering.AngularLoss

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

private def tail (ν : Measure ℝ) (x : ℝ) := ν {z | x < |z|}

private theorem compare {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z) (x : ℝ)
    (h : ∀ t : ℝ, 0 < t → ν {z | t < f z} ≤ tail ν x * ν {z | t < g z}) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂ν) ≤ tail ν x * ∫⁻ z, ENNReal.ofReal (g z) ∂ν := by
  rw [lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall hf₀) hf.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall hg₀) hg.aemeasurable,
    ← lintegral_const_mul' _ _ (show tail ν x ≠ ⊤ from measure_ne_top _ _)]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t ht)

private theorem tail_lt_one : ∃ a : ℝ, 0 ≤ a ∧ tail ν a < 1 := by
  by_contra! h
  have he : ∀ᵐ z ∂ν, ∀ n : ℕ, (n : ℝ) < |z| := by
    apply ae_all_iff.mpr
    intro n
    apply ae_iff.mpr
    exact (prob_compl_eq_zero_iff (s := {z : ℝ | (n : ℝ) < |z|})
      (measurableSet_lt measurable_const continuous_id.abs.measurable)).mpr
      (le_antisymm prob_le_one (h n (by positivity)))
  obtain ⟨z, hz⟩ := he.exists
  obtain ⟨n, hn⟩ := exists_nat_gt |z|
  exact hn.not_ge (hz n).le

private theorem first_moment
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → tail ν (x+y) ≤ tail ν x * tail ν y) :
    Integrable (fun z : ℝ => |z|) ν := by
  obtain ⟨a, ha, ha'⟩ := tail_lt_one (ν := ν)
  let f (n : ℕ) (z : ℝ) := min |z| (n : ℝ)
  have hf (n) : Measurable (f n) := by unfold f; fun_prop
  have hp (n z) : 0 ≤ f n z := le_min (abs_nonneg _) (by positivity)
  have bound (n : ℕ) : (∫ z, f n z ∂ν) ≤ a / (1 - (tail ν a).toReal) := by
    let g (z : ℝ) := min (max (|z| - a) 0) (n : ℝ)
    have hg : Measurable g := by unfold g; fun_prop
    have hg₀ (z) : 0 ≤ g z := le_min (le_max_right _ _) (by positivity)
    have hi : Integrable (f n) ν := Integrable.of_bound (hf n).aestronglyMeasurable n
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hp n z)]; exact min_le_right _ _)
    have hj : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable n
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ z)]; exact min_le_right _ _)
    have hc := compare (ν := ν) hg (hf n) hg₀ (hp n) a (by
      intro t ht
      by_cases hn : t < (n : ℝ)
      · simpa only [g, f, lt_min_iff, hn, and_true, lt_max_iff, ht.not_gt, or_false,
          lt_sub_iff_add_lt, add_comm t a, tail] using h a t ha ht.le
      · simp [g, f, lt_min_iff, hn])
    have hb := (ENNReal.toReal_le_toReal ((hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hg₀)).mp hj.hasFiniteIntegral).ne
      (ENNReal.mul_ne_top ha'.ne_top ((hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall (hp n))).mp hi.hasFiniteIntegral).ne)).mpr hc
    rw [ENNReal.toReal_mul, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hg₀) hj.aestronglyMeasurable,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hp n)) hi.aestronglyMeasurable] at hb
    have hu := integral_mono hi ((integrable_const a).add hj) (fun z => by
      change min |z| (n : ℝ) ≤ a + min (max (|z| - a) 0) (n : ℝ)
      rw [← min_add_add_left]
      exact le_min ((min_le_left _ _).trans (by linarith [le_max_left (|z| - a) 0]))
        ((min_le_right _ _).trans (by linarith)))
    simp only [Pi.add_apply, integral_add (integrable_const a) hj, integral_const] at hu
    simp only [probReal_univ, one_smul] at hu
    apply (le_div_iff₀ (sub_pos.mpr (show (tail ν a).toReal < 1 by
      simpa [tail] using (ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.one_ne_top).mpr ha'))).mpr
    linarith
  refine ⟨continuous_id.abs.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall abs_nonneg)).mpr ?_⟩
  have eq (z : ℝ) : ENNReal.ofReal |z| = ⨆ n, ENNReal.ofReal (f n z) := by
    obtain ⟨n, hn⟩ := exists_nat_gt |z|
    exact le_antisymm (le_iSup_of_le n (by simp [f, min_eq_left hn.le]))
      (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  simp_rw [eq]
  rw [lintegral_iSup (fun n => (hf n).ennreal_ofReal) (fun i j hij z =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij)))]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := a / (1 - (tail ν a).toReal)))
  have hi : Integrable (f n) ν := Integrable.of_bound (hf n).aestronglyMeasurable n
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hp n z)]; exact min_le_right _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hp n))]
  exact ENNReal.ofReal_le_ofReal (bound n)

private theorem excess_integral (u : ℝ) (hu : 0 ≤ u) (k : ℕ) (hk : k ≠ 0) :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (max (u-x) 0 ^ k)) =
      ENNReal.ofReal (u^(k+1) / (k+1 : ℝ)) := by
  have he : (∫ x in Ioc 0 u, (u-x)^k) = u^(k+1) / (k+1 : ℝ) := by
    rw [← intervalIntegral.integral_of_le hu,
      intervalIntegral.integral_comp_sub_left (fun x => x^k), sub_self, sub_zero, integral_pow]
    simp
  rw [← he, ofReal_integral_eq_lintegral_ofReal
    ((show Continuous (fun x : ℝ => (u-x)^k) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => pow_nonneg (sub_nonneg.mpr hx.2) _),
    ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro x
  by_cases hx : x ≤ u
  · simp [indicator, hx]
  · simp [indicator, hx, max_eq_right (sub_nonpos.mpr (le_of_not_ge hx)), zero_pow hk]

private theorem tail_mul
    (htail : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ν.real {z | x+y < |z|} ≤
      ν.real {z | x < |z|} * ν.real {z | y < |z|})
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : tail ν (x+y) ≤ tail ν x * tail ν y := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  exact htail x y hx hy

private def excess (ν : Measure ℝ) (k : ℕ) (x : ℝ) :=
  ∫⁻ z, ENNReal.ofReal (max (|z|-x) 0 ^ k) ∂ν

private theorem excess_le
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → tail ν (x+y) ≤ tail ν x * tail ν y)
    (k : ℕ) (hn : k ≠ 0) (x : ℝ) (hx : 0 ≤ x) :
    excess ν k x ≤ tail ν x * ∫⁻ z, ENNReal.ofReal (|z|^k) ∂ν := by
  apply compare (f := fun z => max (|z|-x) 0 ^ k) (g := fun z => |z|^k)
    (by fun_prop) (by fun_prop) (fun z => by positivity) (fun z => by positivity)
  intro t ht
  let y := t ^ (k : ℝ)⁻¹
  have hy : 0 < y := Real.rpow_pos_of_pos ht _
  have he (b : ℝ) (hb : 0 ≤ b) : t < b^k ↔ y < b := by
    rw [← pow_lt_pow_iff_left₀ hy.le hb hn, Real.rpow_inv_natCast_pow ht.le hn]
  simpa only [he _ (le_max_right _ _), he _ (abs_nonneg _), lt_max_iff, hy.not_gt,
    or_false, lt_sub_iff_add_lt, add_comm y x, tail] using h x y hx hy.le

private theorem integrate_excess (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (k : ℕ) (hn : k ≠ 0) (x : ℝ) :
    (∫⁻ y in Ioi (0 : ℝ), excess ν k (x+y)) =
      excess ν (k+1) x * ENNReal.ofReal ((k+1 : ℝ)⁻¹) := by
  unfold excess
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop),
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [← ENNReal.ofReal_mul (pow_nonneg (le_max_right _ _) _), ← div_eq_mul_inv,
    ← excess_integral _ (le_max_right _ _) k hn]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have : 0 < y := hy
  dsimp only
  have e : max (|z| - (x+y)) 0 = max (max (|z|-x) 0 - y) 0 := by
    rcases le_total x |z| with hx | hx
    · rw [max_eq_left (sub_nonneg.mpr hx), sub_sub]
    · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_right (by linarith : |z| - (x+y) ≤ 0),
        max_eq_right (by linarith : 0 - y ≤ 0)]
  rw [e]

private theorem excess_zero (ν : Measure ℝ) (k : ℕ) :
    excess ν k 0 = ∫⁻ z, ENNReal.ofReal (|z|^k) ∂ν := by
  simp [excess]

/-- Submultiplicative absolute tails suffice for the factorial moment bound. -/
theorem moments_of_tail (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (htail : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ν.real {z | x+y < |z|} ≤
      ν.real {z | x < |z|} * ν.real {z | y < |z|}) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun z : ℝ => |z|^k) ν ∧
      (∫ z, |z|^k ∂ν) ≤ (k.factorial : ℝ) * (∫ z, |z| ∂ν)^k := by
  have h := tail_mul htail
  have hi := first_moment h
  induction k, hk using Nat.le_induction with
  | base => simpa using hi
  | succ k hk ih =>
    have hn : k ≠ 0 := by omega
    have hp (j : ℕ) : 0 ≤ᵐ[ν] (fun z : ℝ => |z|^j) :=
      Eventually.of_forall fun z => pow_nonneg (abs_nonneg _) _
    have hb := lintegral_mono_ae ((ae_restrict_mem (μ := volume)
      (measurableSet_Ioi (a := (0 : ℝ)))).mono (fun x hx => excess_le h k hn x (le_of_lt hx)))
    have he := integrate_excess ν k hn 0
    simp only [zero_add, excess_zero] at he
    rw [he,
      lintegral_mul_const' _ _ ((hasFiniteIntegral_iff_ofReal (hp k)).mp ih.1.hasFiniteIntegral).ne,
      show (∫⁻ x in Ioi (0 : ℝ), tail ν x) = ENNReal.ofReal (∫ z, |z| ∂ν) from
        ((lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall abs_nonneg)
          continuous_id.abs.measurable.aemeasurable).symm.trans
          (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall abs_nonneg)).symm),
      ← ofReal_integral_eq_lintegral_ofReal ih.1 (hp k)] at hb
    have ht : 0 < (k : ℝ) + 1 := by positivity
    have hf : (∫⁻ z, ENNReal.ofReal (|z|^(k+1)) ∂ν) < ⊤ := by
      by_contra! he
      rw [top_unique he, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (inv_pos.mpr ht)).ne'] at hb
      exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (top_unique hb)
    have hj : Integrable (fun z : ℝ => |z|^(k+1)) ν :=
      ⟨(continuous_id.abs.pow _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hp _)).mpr hf⟩
    refine ⟨hj, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hj (hp _), ← ENNReal.ofReal_mul
      (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _), ← ENNReal.ofReal_mul
      (integral_nonneg fun _ => abs_nonneg _), ← div_eq_mul_inv] at hb
    have hm : 0 ≤ ∫ z, |z| ∂ν := integral_nonneg fun _ => abs_nonneg _
    have hu := (div_le_iff₀ ht).mp ((ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hm (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _))).mp hb)
    refine hu.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih.2 hm) ht.le).trans_eq ?_)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

private theorem integrate_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    (∫⁻ y in Ioi (0 : ℝ), tail ν (x+y)) = excess ν 1 x := by
  simp only [excess, pow_one]
  rw [lintegral_eq_lintegral_meas_lt ν
    (Eventually.of_forall fun z => le_max_right (|z|-x) 0) (by fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have : 0 < y := hy
  simp only [tail, lt_max_iff, this.not_gt, or_false, lt_sub_iff_add_lt, add_comm y x]

/-- Integrating the quadratic excess bound twice compares the fourth moment
directly with the second, without estimating the first moment. -/
theorem fourth_of_tail (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (htail : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ν.real {z | x+y < |z|} ≤
      ν.real {z | x < |z|} * ν.real {z | y < |z|}) :
    Integrable (fun z : ℝ => |z|^4) ν ∧
      (∫ z, |z|^4 ∂ν) ≤ 6 * (∫ z, |z|^2 ∂ν)^2 := by
  have hi := (moments_of_tail ν htail 2 (by decide)).1
  have hj := (moments_of_tail ν htail 4 (by decide)).1
  refine ⟨hj, ?_⟩
  have hp (j : ℕ) : 0 ≤ᵐ[ν] (fun z : ℝ => |z|^j) :=
    Eventually.of_forall fun z => pow_nonneg (abs_nonneg _) _
  have hf := ((hasFiniteIntegral_iff_ofReal (hp 2)).mp hi.hasFiniteIntegral).ne
  have ae := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  have h (x : ℝ) (hx : 0 < x) := lintegral_mono_ae (ae.mono fun y hy =>
    excess_le (tail_mul htail) 2 (by decide) (x+y) (add_nonneg hx.le (le_of_lt hy)))
  simp_rw [integrate_excess ν 2 (by decide), lintegral_mul_const' _ _ hf, integrate_tail] at h
  have hb := lintegral_mono_ae (ae.mono fun x hx => h x hx)
  have he (k : ℕ) (hk : k ≠ 0) := integrate_excess ν k hk 0
  simp only [zero_add, excess_zero] at he
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const' _ _ hf,
    he 3 (by decide), he 1 (by decide), ← ofReal_integral_eq_lintegral_ofReal hi (hp 2),
    ← ofReal_integral_eq_lintegral_ofReal hj (hp 4)] at hb
  have h₂ : 0 ≤ ∫ z, |z|^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have h₄ : 0 ≤ ∫ z, |z|^4 ∂ν := integral_nonneg fun _ => by positivity
  have hr := ENNReal.toReal_mono (by finiteness) hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal h₂, ENNReal.toReal_ofReal h₄] at hr
  norm_num at hr ⊢
  linarith only [hr]

end

end SphericalCovering.AngularLoss
