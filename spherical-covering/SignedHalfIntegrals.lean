module

public import SignedExponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedExponential
open Real MeasureTheory Filter Set Topology

variable {R d : ℝ}

private lemma decay (h : 0 < R) (n : ℕ) :
    Tendsto (fun x => x^n * exp (-R*x)) atTop (𝓝 0) := by
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop h)).div_const (R^n)
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards with x
  simp only [Function.comp_apply,id_eq,mul_pow,neg_mul]
  field_simp

private lemma tail {f F : ℝ → ℝ} (d : ℝ) (hf : Continuous f) (hd : ∀ x, HasDerivAt F (f x) x)
    (hp : ∀ x, 0 ≤ x → 0 ≤ f x) (ht : Tendsto F atTop (𝓝 0)) :
    IntegrableOn f (Ici d) ∧ (∫ x in Ici d, f x) = -F d := by
  have hi : IntegrableOn f (Ici d) := by
    rw [← Icc_union_Ioi_eq_Ici (le_max_left d 0)]
    exact hf.integrableOn_Icc.union (integrableOn_Ioi_deriv_of_nonneg
      (hd _).continuousAt.continuousWithinAt (fun x _ => hd x)
      (fun x hx => hp x ((le_max_right d 0).trans (le_of_lt hx))) ht)
  refine ⟨hi,?_⟩
  rw [integral_Ici_eq_integral_Ioi,integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ => hd x) (hi.mono_set Ioi_subset_Ici_self) ht,zero_sub]

lemma zero_tail (h : 0 < R) (d : ℝ) : IntegrableOn (fun x => exp (-R*x)) (Ici d) ∧
    (∫ x in Ici d, exp (-R*x)) = exp (-R*d)/R := by
  have he : Tendsto (fun x => exp (-R*x)) atTop (𝓝 0) := by simpa using decay h 0
  simpa only [neg_neg] using tail (F := fun x => -(exp (-R*x)/R))
    (f := fun x => exp (-R*x)) d (by fun_prop) (fun x => by
      convert ((((hasDerivAt_id' x).const_mul (-R)).exp).div_const R).neg using 1
      field_simp) (fun x _ => (exp_pos _).le) (by simpa using (he.div_const R).neg)

lemma second_tail (h : 0 < R) (d : ℝ) :
    IntegrableOn (fun x => x^2 * exp (-R*x)) (Ici d) ∧
    (∫ x in Ici d, x^2 * exp (-R*x)) = ((R*d)^2+2*R*d+2)*exp (-R*d)/R^3 := by
  let F := fun x => -(((R*x)^2+2*R*x+2)*exp (-R*x)/R^3)
  have ht : Tendsto F atTop (𝓝 0) := by
    have h₀ := ((((decay h 2).const_mul (R^2)).add ((decay h 1).const_mul (2*R))).add
      ((decay h 0).const_mul 2)).div_const (R^3)
    have h₁ := h₀.neg
    simp only [mul_zero,add_zero,zero_div,neg_zero] at h₁
    apply h₁.congr'
    filter_upwards with x
    unfold F; ring
  have hd (x : ℝ) : HasDerivAt F (x^2*exp (-R*x)) x := by
    have hx := hasDerivAt_id' x
    convert (((((((hx.const_mul R).pow 2).add (hx.const_mul (2*R))).add_const 2).mul
      (hx.const_mul (-R)).exp).div_const (R^3)).neg) using 1
    simp only [Pi.add_apply,Pi.pow_apply]
    field_simp; ring
  simpa only [F,neg_neg] using tail d (by fun_prop) hd (by intros; positivity) ht

lemma third_tail (h : 0 < R) (d : ℝ) :
    IntegrableOn (fun x => x^3 * exp (-R*x)) (Ici d) ∧
    (∫ x in Ici d, x^3 * exp (-R*x)) =
      ((R*d)^3+3*(R*d)^2+6*R*d+6)*exp (-R*d)/R^4 := by
  let F := fun x => -(((R*x)^3+3*(R*x)^2+6*R*x+6)*exp (-R*x)/R^4)
  have ht : Tendsto F atTop (𝓝 0) := by
    have h₀ := (((((decay h 3).const_mul (R^3)).add ((decay h 2).const_mul (3*R^2))).add
      ((decay h 1).const_mul (6*R))).add ((decay h 0).const_mul 6)).div_const (R^4)
    have h₁ := h₀.neg
    simp only [mul_zero,add_zero,zero_div,neg_zero] at h₁
    apply h₁.congr'
    filter_upwards with x
    unfold F; ring
  have hd (x : ℝ) : HasDerivAt F (x^3*exp (-R*x)) x := by
    have hx := hasDerivAt_id' x
    have g := (((hx.const_mul R).pow 3).add (((hx.const_mul R).pow 2).const_mul 3)).add
      (hx.const_mul (6*R))
    convert ((((g.add_const 6).mul (hx.const_mul (-R)).exp).div_const (R^4)).neg) using 1
    simp only [Pi.add_apply,Pi.pow_apply]
    field_simp; ring
  simpa only [F,neg_neg] using tail d (by fun_prop) hd (by intros; positivity) ht

lemma abs_tail (h : 0 < R) (d : ℝ) : IntegrableOn (fun x => |x|^3 * exp (-R*x)) (Ici d) := by
  have ht : Integrable (fun x => x^3 * exp (-R*x)) (volume.restrict (Ici d)) := (third_tail h d).1
  simpa only [IntegrableOn,abs_mul,abs_pow,abs_of_pos (exp_pos _)] using ht.abs

private lemma abs_eq (h : 0 < R) (hd : d ≤ 0) :
    (∫ x in Ici d, |x|^3 * exp (-R*x)) = 12/R^4 - ∫ x in Ici d, x^3 * exp (-R*x) := by
  rw [eq_sub_iff_add_eq,← integral_add (abs_tail h d) (third_tail h d).1]
  let f := fun x => |x|^3 * exp (-R*x) + x^3 * exp (-R*x)
  have hi : IntegrableOn f (Ici d) := (abs_tail h d).add (third_tail h d).1
  have h₁ : (∫ x in Icc d 0, f x) = 0 := by
    have hz : (∫ x in Icc d 0, f x) = ∫ _x in Icc d 0, (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      unfold f; rw [abs_of_nonpos hx.2]; ring
    simpa using hz
  have h₂ : (∫ x in Ioi 0, f x) = 2*(∫ x in Ici 0, x^3 * exp (-R*x)) := by
    rw [integral_Ici_eq_integral_Ioi,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    unfold f; rw [abs_of_pos hx]; ring
  change (∫ x in Ici d, f x) = _
  have hdj : Disjoint (Icc d 0) (Ioi 0) := Set.disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy
  rw [← Icc_union_Ioi_eq_Ici hd,setIntegral_union hdj measurableSet_Ioi
    (hi.mono_set Icc_subset_Ici_self) (hi.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hd))),
    h₁,h₂,(third_tail h 0).2]
  simp; ring

/-- The calibrated exponential on a half-line has conditional second moment
one. Its third absolute moment uses both sides of the origin when d < 0. -/
theorem calibrated (d : ℝ) (hd : d ∈ Ico (-1:ℝ) 1) :
    let R := 2 / (√(2-d^2)-d)
    IntegrableOn (fun x => (x^2-1)*exp (-R*x)) (Ici d) ∧
    IntegrableOn (fun x => (|x|^3-2.67)*exp (-R*x)) (Ici d) ∧
    (∫ x in Ici d, (x^2-1)*exp (-R*x)) = 0 ∧
    (∫ x in Ici d, (|x|^3-2.67)*exp (-R*x)) ≤ 0 := by
  intro R
  have hs : 1 ≤ 2-d^2 := by nlinarith [hd.1,hd.2]
  have hr : 0 < √(2-d^2)-d := sub_pos.mpr (hd.2.trans_le (one_le_sqrt.mpr hs))
  have hp : 0 < R := by unfold R; positivity
  have hq : (R*d)^2+2*R*d+2 = R^2 := by
    unfold R
    field_simp
    nlinarith [sq_sqrt (show 0 ≤ 2-d^2 by linarith)]
  have ht : √(1+(-R*d-1)^2) = R := by
    rw [show 1+(-R*d-1)^2 = R^2 by linarith only [hq],sqrt_sq hp.le]
  obtain ⟨h₀,e₀⟩ := zero_tail hp d
  obtain ⟨h₂,e₂⟩ := second_tail hp d
  have h₃ := abs_tail hp d
  simp only [sub_mul,one_mul]
  refine ⟨h₂.sub h₀,h₃.sub (h₀.const_mul _),?_,?_⟩
  · rw [integral_sub h₂ h₀,e₂,e₀,hq]; field_simp; ring
  rw [integral_sub h₃ (h₀.const_mul _),integral_const_mul,e₀]
  apply le_of_mul_le_mul_right _ (show 0 < R^4 by positivity)
  rcases le_total 0 d with h|h
  · have hc := nonpos (y := -R*d) (by nlinarith)
    rw [ht] at hc
    rw [setIntegral_congr_fun measurableSet_Ici (g := fun x => x^3 * exp (-R*x))
      (fun x hx => by rw [abs_of_nonneg (h.trans hx)]), (third_tail hp d).2]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hc (exp_pos (-(R*d))).le]
  · have hc := nonneg (y := -R*d) (by nlinarith)
    rw [ht] at hc
    rw [abs_eq hp h,(third_tail hp d).2]
    have hb := mul_le_mul_of_nonneg_right hc (exp_pos (-R*d)).le
    have he : exp (-(-R*d))*exp (-R*d) = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
    field_simp
    simp only [neg_mul] at hb he
    linarith only [hb,he]

end SphericalCovering.SignedExponential
