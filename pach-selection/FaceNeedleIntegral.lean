module

public import FaceNeedleDensity

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open Set Real MeasureTheory

variable {A B c : ℝ}

lemma root_positive {x : ℝ} (hB : B < 1) (hx : x ∈ Icc (0:ℝ) B) : 0 < √(1-x^2) := by
  apply Real.sqrt_pos.mpr; nlinarith only [hx.1,hx.2.trans_lt hB]

lemma density_continuous (hB : B < 1) (c : ℝ) :
    ContinuousOn (fun x : ℝ => 1+c*x/√(1-x^2)) (Icc 0 B) := by
  exact continuousOn_const.add ((continuousOn_const.mul (continuousOn_id' _)).div
    (show ContinuousOn (fun x : ℝ => √(1-x^2)) (Icc 0 B) by fun_prop)
    (fun _ hx => (root_positive hB hx).ne'))

lemma density_integrable (hB : B < 1) (c : ℝ) : Integrable (density B c) volume ∧
    Integrable (fun x => x*density B c x) volume := by
  have he : (fun x => x*density B c x) = (Ioc 0 B).indicator (fun x => x*(1+c*x/√(1-x^2))) := by
    funext x; by_cases h : x ∈ Ioc (0:ℝ) B <;> simp [density,h]
  rw [he,density,integrable_indicator_iff measurableSet_Ioc,integrable_indicator_iff measurableSet_Ioc]
  have hc := density_continuous hB c
  exact ⟨hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
    ((continuousOn_id' _).mul hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self⟩

lemma density_area (hB : B < 1) (h₀ : 0 ≤ B) (c : ℝ) :
    (∫ x, density B c x) = B+c*(1-√(1-B^2)) := by
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) B) : HasDerivAt (fun x => x-c*√(1-x^2))
      (1+c*t/√(1-t^2)) t := by
    have hp := root_positive hB ht
    have hs := (Real.sqrt_pos.mp hp).ne'
    convert (hasDerivAt_id' t).sub (((((hasDerivAt_id' t).pow 2).const_sub 1).sqrt hs).const_mul c) using 1
    norm_num; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := B)
    (fun x hx => hd x (by rwa [uIcc_of_le h₀] at hx))
    ((density_continuous hB c).intervalIntegrable_of_Icc h₀)
  rw [density,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le h₀,h]
  norm_num; ring

lemma support_bound (hc : 0 ≤ c) (hA : 0 ≤ A) (ha : A < 1) (hB : 0 ≤ B) (hb : B < 1)
    (hm : (∫ x, x*density B (-c) x) = ∫ x, x*density A c x) :
    2*c*B^3/3 ≤ B^2-A^2 := by
  have hf : (fun x => x*density B (-c) x) ≤ᵐ[volume] fun x => x*affine B (-c) x := by
    filter_upwards with x
    by_cases h : x ∈ Ioc (0:ℝ) B
    · rw [density,affine,indicator_of_mem h,indicator_of_mem h,neg_mul,neg_div]
      have hh : √(1-x^2) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [sq_nonneg x]⟩
      have he : c*x ≤ c*x/√(1-x^2) := by
        rw [le_div_iff₀ (root_pos hb h)]
        exact mul_le_of_le_one_right (mul_nonneg hc h.1.le) hh
      exact mul_le_mul_of_nonneg_left (by linarith only [he]) h.1.le
    simp [density,affine,h]
  have hg : (fun x => x*affine A 0 x) ≤ᵐ[volume] fun x => x*density A c x := by
    filter_upwards with x
    by_cases h : x ∈ Ioc (0:ℝ) A
    · rw [density,affine,indicator_of_mem h,indicator_of_mem h,zero_mul,add_zero]
      have hx := h.1
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hx.le
    simp [density,affine,h]
  have hp := (integral_mono_ae (affine_integrable A 0).2 (density_integrable ha c).2 hg).trans
    (hm.symm.trans_le (integral_mono_ae (density_integrable hb (-c)).2 (affine_integrable B (-c)).2 hf))
  rw [affine_moment hA,affine_moment hB] at hp
  linarith only [hp]

end PachSelection.Orthant.Needle
