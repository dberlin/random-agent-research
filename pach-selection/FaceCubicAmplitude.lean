module

public import FaceCubicSine

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open Real Set MeasureTheory Needle

lemma amplitude {a b D : ℝ} (h : ∀ z : ℝ, (a+b*z)^2 ≤ D^2*(1+z^2)) : a^2+b^2 ≤ D^2 := by
  by_cases ha : a = 0
  · subst a
    rw [zero_pow (by decide : 2 ≠ 0),zero_add]
    by_contra! hh
    have hp := sub_pos.mpr hh
    have he := h (1+D^2/(b^2-D^2))
    rw [zero_add,mul_pow] at he
    have hx : (b^2-D^2)*(1+D^2/(b^2-D^2))^2 ≤ D^2 := by linarith only [he]
    have hl : 1 ≤ 1+D^2/(b^2-D^2) := le_add_of_nonneg_right (div_nonneg (sq_nonneg D) hp.le)
    have hk := mul_le_mul_of_nonneg_left (show 1+D^2/(b^2-D^2) ≤ (1+D^2/(b^2-D^2))^2 by
      nlinarith only [hl]) hp.le
    rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne'] at hk
    linarith only [hk,hx,hp]
  have hh := h (b/a)
  field_simp at hh
  exact (div_le_div_iff_of_pos_right (sq_pos_of_ne_zero ha)).mp hh

lemma Chart.amplitude_le {p q : Plane} (C : Chart p q) {L : Plane →L[ℝ] ℝ} {c a b D : ℝ}
    (hx : ∀ t, coordinate L c (line p q t) = trig a b (C.turn t)) (hd : ∀ z, |coordinate L c z| ≤ D) :
    a^2+b^2 ≤ D^2 := by
  apply amplitude
  intro z
  let t := C.center+C.scale*z
  have he : C.z t = z := by unfold Chart.z t; rw [add_sub_cancel_left,mul_div_cancel_left₀ _ C.scale_pos.ne']
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hd (line p q t)) 2
  rw [sq_abs,hx,C.trig_eq,he,div_pow,sq_sqrt (by positivity)] at hh
  exact (div_le_iff₀ (by positivity : 0 < 1+z^2)).mp hh

lemma cubic_sines {α β A B u d : ℝ} (ha : 0 < α) (hb : 0 < β) (he : α+β < π)
    (hu : 0 ≤ u) (hd : 0.017*u^3 ≤ d) (hn : ∀ θ ∈ Icc (-α) β, 0 ≤ trig A B θ)
    (hm : (∫ θ in -α..β, trig A B θ*sin θ) = 0) :
    (∫ θ in -α..β, trig A B θ*short d u (sin θ)) ≤ 0 := by
  have w : Centered α β A B := ⟨ha,hb,he,hn,hm⟩
  rcases w.zero.1.eq_or_lt with h|h
  · have hb' := w.zero.2 h.symm
    rw [← h,hb']; simp [trig]
  rcases lt_or_ge B 0 with ht|ht
  · exact w.cubic h ht hu hd
  exact w.favorable_short h ht hu (le_trans (by positivity) hd)

lemma signed_sines {α β A B u d : ℝ} (ha : 0 < α) (hb : 0 < β) (he : α+β < π)
    (hd : 0.017*|u|^3 ≤ d) (hn : ∀ θ ∈ Icc (-α) β, 0 ≤ trig A B θ)
    (hm : (∫ θ in -α..β, trig A B θ*sin θ) = 0) :
    (∫ θ in -α..β, trig A B θ*short d u (sin θ)) ≤ 0 := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h] at hd; exact cubic_sines ha hb he h hd hn hm
  rw [abs_of_nonpos h] at hd
  have h₁ (x : ℝ) : trig A (-B) x = trig A B (-x) := by rw [trig,trig,cos_neg,sin_neg]; ring
  have h₂ (x : ℝ) (hx : x ∈ Icc (-β) α) : 0 ≤ trig A (-B) x := by
    rw [h₁]; exact hn _ ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have h₃ : (∫ x in -β..α, trig A (-B) x*sin x) = 0 := by
    have e : (fun x => trig A (-B) x*sin x) = fun x => -(trig A B (-x)*sin (-x)) := by
      funext x; rw [h₁,sin_neg]; ring
    rw [e,intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg (fun x => trig A B x*sin x),
      neg_neg,hm,neg_zero]
  have hh := cubic_sines hb ha (by linarith only [he]) (neg_nonneg.mpr h) hd h₂ h₃
  have eq : (fun x => trig A (-B) x*short d (-u) (sin x)) =
      fun x => trig A B (-x)*short d u (sin (-x)) := by
    funext x; rw [h₁,sin_neg,short,short,neg_mul,mul_neg]
  rw [eq,intervalIntegral.integral_comp_neg (fun x => trig A B x*short d u (sin x)),neg_neg] at hh
  exact hh

end PachSelection.Orthant.Localization
