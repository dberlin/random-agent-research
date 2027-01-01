module

public import FaceCubicAffine

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open Real Set MeasureTheory

lemma third_difference {A B c : ℝ} (ha : 0 < A) (hab : A ≤ B) (hb : B < 1)
    (hc : 0 ≤ c) (he : c*B ≤ √(1-B^2))
    (hm : (∫ x, x*density B (-c) x) = ∫ x, x*density A c x) :
    (∫ x, x^3*(density B (-c) x-density A c x)) ≤
      0.04*B^3*((∫ x, density B (-c) x)+(∫ x, density A c x)) := by
  obtain ⟨ht,h₀⟩ := support_bounds ha hab hb he hm
  obtain ⟨h₁,h₂⟩ := affine_upper ha hab ht
  have hp := ha.trans_le hab
  let k := slopeMean (A/B)/B
  have hk : 0 ≤ k := div_nonneg (slopeMean_nonneg ⟨div_nonneg ha.le hp.le,(div_le_one hp).mpr hab⟩) hp.le
  have hd := density_integrable hb (-c)
  have hd' := density_integrable (hab.trans_lt hb) c
  have hu := affine_integrable B (-k)
  have hu' := affine_integrable A k
  have hg : Integrable (fun x => x^3*affine B (-k) x) volume := weighted_indicator (by fun_prop)
  have hg' : Integrable (fun x => x^3*affine A k x) volume := weighted_indicator (by fun_prop)
  have hf := weighted_indicator (density_continuous hb (-c))
  have hf' := weighted_indicator (density_continuous (hab.trans_lt hb) c)
  refine le_trans (compare_third (g := fun x => affine B (-k) x-affine A k x) ?_
    (centered_affine_crossing hc hk hab hb) ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · intro x hx
    have hA : x ∉ Ioc (0:ℝ) A := fun h => hx.not_gt h.1
    have hB : x ∉ Ioc (0:ℝ) B := fun h => hx.not_gt h.1
    simp [density,affine,hA,hB]
  · split_ifs <;> positivity
  · simp only [mul_sub]; exact hd.2.sub hd'.2
  · simp only [mul_sub]; exact hu.2.sub hu'.2
  · simp only [mul_sub]; exact hf.sub hf'
  · simp only [mul_sub]; exact hg.sub hg'
  · simp only [mul_sub]
    rw [integral_sub hd.2 hd'.2,integral_sub hu.2 hu'.2,hm,h₁,sub_self,sub_self]
  simp only [mul_sub]
  rw [integral_sub hg hg']
  refine h₂.trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 0.04*B^3 by positivity)]

theorem cubic_adverse {A B c u : ℝ} (ha : 0 < A) (hab : A ≤ B) (hb : B < 1)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (he : c*B ≤ √(1-B^2))
    (hm : (∫ x, x*density B (-c) x) = ∫ x, x*density A c x) :
    -(∫ x, skew (u*x)*(density B (-c) x-density A c x)) ≤
      0.017*u^3*((∫ x, density B (-c) x)+(∫ x, density A c x)) := by
  have hp := ha.trans_le hab
  have hi := density_integrable hb (-c)
  have hj := density_integrable (hab.trans_lt hb) c
  have hh := third_difference ha hab hb hc he hm
  have h₀ : 0 ≤ (∫ x, density B (-c) x)+(∫ x, density A c x) :=
    (show 0 ≤ B*(1+A/B)^2/2 by positivity).trans (support_bounds ha hab hb he hm).2
  have hs : Integrable (fun x => skew (u*x)*(density B (-c) x-density A c x)) volume := by
    have hcont : Continuous (fun x => skew (u*x)) := by unfold skew; fun_prop (disch := intros; positivity)
    refine (hi.1.sub hj.1).bdd_mul hcont.aestronglyMeasurable (c := 1/2) (.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_le]
    have ht := skew_le_half (-(u*t))
    rw [skew_odd] at ht
    exact ⟨by linarith only [ht],skew_le_half _⟩
  refine le_trans (whole_cubic_loss ha hu ?_ (reflection_crossing hc hab hb he) ?_ ?_ hs ?_) ?_
  · intro x hx
    have hA : x ∉ Ioc (0:ℝ) A := fun h => hx.not_gt h.1
    have hB : x ∉ Ioc (0:ℝ) B := fun h => hx.not_gt h.1
    simp [density,hA,hB]
  · simp only [mul_sub]; exact hi.2.sub hj.2
  · simp only [mul_sub]; rw [integral_sub hi.2 hj.2,hm,sub_self]
  · simp only [mul_sub]
    exact (weighted_indicator (density_continuous hb (-c))).sub (weighted_indicator (density_continuous (hab.trans_lt hb) c))
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*u^3/(3*π))).trans ?_
  have hh' := (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 4/(3*π)*0.04)
    (pow_le_one₀ hp.le hb.le (n := 3))).trans cubic_constant.le
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh' (pow_nonneg hu 3)) h₀
  convert ht using 1
  ring

end PachSelection.Orthant.Needle
