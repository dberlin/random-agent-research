module

public import FaceCutFavorable
public import FaceNeedleAdverse

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open Set Real MeasureTheory Needle

lemma sin_half {b : ℝ} (hb : 0 < b) (hb' : b < π/2) : 0 < sin b ∧ sin b < 1 := by
  have h₁ := sin_pos_of_pos_of_lt_pi hb (by linarith only [hb',pi_pos])
  have h₂ := cos_pos_of_mem_Ioo (show b ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hb,pi_pos],hb'⟩)
  exact ⟨h₁,by nlinarith only [Real.sin_sq_add_cos_sq b,sq_pos_of_pos h₂]⟩

lemma sine_root {b : ℝ} (hb : 0 ≤ b) (hb' : b < π/2) : √(1-(sin b)^2) = cos b := by
  have h₂ := cos_pos_of_mem_Ioo (show b ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hb,pi_pos],hb'⟩)
  rw [show 1-(sin b)^2 = (cos b)^2 by linarith only [Real.sin_sq_add_cos_sq b],sqrt_sq h₂.le]

lemma trig_as_density {b A : ℝ} (hb : 0 < b) (hb' : b < π/2) (B : ℝ) (ha : 0 < A) (g : ℝ → ℝ) :
    (∫ t in (0:ℝ)..b, trig A B t*g (sin t)) = A*(∫ x, g x*Needle.density (sin b) (B/A) x) := by
  let w := fun x : ℝ => 1+(B/A)*x/√(1-x^2)
  have he : (fun x => g x*Needle.density (sin b) (B/A) x) =
      (Ioc 0 (sin b)).indicator (fun x => g x*w x) := by
    funext x; by_cases h : x ∈ Ioc (0:ℝ) (sin b) <;> simp [Needle.density,h,w]
  have hc (t : ℝ) (ht : t ∈ Icc 0 b) : 0 < cos t := by
    apply cos_pos_of_mem_Ioo; constructor <;> linarith only [ht.1,ht.2,hb',pi_pos]
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := b) (f := sin) (f' := cos) (g := fun x => g x*w x)
    continuous_sin.continuousOn (fun t _ => hasDerivAt_sin t) (fun t ht => by
      have h₁ := ht.1
      have h₂ := ht.2
      simp only [min_eq_left hb.le,max_eq_right hb.le] at h₁ h₂
      exact (hc t ⟨by linarith only [h₁],by linarith only [h₂]⟩).le)
  rw [sin_zero] at hs
  rw [he,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (sin_half hb hb').1.le,
    ← hs,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hb.le] at ht
  have hp := hc t ht
  change trig A B t*g (sin t) = A*((g (sin t)*w (sin t))*cos t)
  rw [trig,show w (sin t) = 1+(B/A)*sin t/cos t by unfold w; rw [sine_root ht.1 (ht.2.trans_lt hb')]]
  field_simp

variable {α β A B : ℝ}

lemma Centered.sine_substitution (w : Centered α β A B) (ha : 0 < A) (hb : B < 0)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in -α..β, trig A B t*g (sin t)) = A*((∫ x, g (-x)*Needle.density (sin α) (-B/A) x)+
      ∫ x, g x*Needle.density (sin β) (B/A) x) := by
  obtain ⟨hab,hπ⟩ := w.adverse_order ha hb
  have he (t : ℝ) : trig A B (-t)*g (sin (-t)) = trig A (-B) t*g (-(sin t)) := by
    rw [trig,trig,cos_neg,sin_neg]; ring
  rw [split_arc α β (f := fun t => trig A B t*g (sin t)) ((trig_continuous A B).mul (hg.comp continuous_sin))]
  simp only [he]
  rw [trig_as_density w.left (hab.trans_lt hπ) (-B) ha (fun x => g (-x)),
    trig_as_density w.right hπ B ha g,mul_add]

lemma Centered.negative_centering (w : Centered α β A B) (ha : 0 < A) (hb : B < 0) :
    (∫ x, x*Needle.density (sin β) (B/A) x) = ∫ x, x*Needle.density (sin α) (-B/A) x := by
  have h := (w.sine_substitution ha hb continuous_id').symm.trans w.mean
  simp only [neg_mul,integral_neg] at h
  exact eq_of_sub_eq_zero (by linarith only [(mul_eq_zero.mp h).resolve_left ha.ne'])

end PachSelection.Orthant.Localization
