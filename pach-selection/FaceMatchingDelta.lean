module

public import FaceMatchingStep

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching

/-- For definiteness alone, the interval argument has a much shorter
certificate. Two strips in h suffice, and the half-gap need not be tiled. -/
lemma delta_strip {h d a A H J : ℝ} (hh : 0 ≤ h) (hh' : h ≤ H) (hd : 0 ≤ d) (hd' : d ≤ 0.51)
    (ha : a = -h+d/2) (hA : A = -h-d/2) (hH : H ≤ 0.375)
    {p q r u : ℝ} (hp : |p| ≤ 0.25) (hq : |q| ≤ 0.25) (hs : h ≤ p+q) (hr : |r|+|u| ≤ 2*J) :
    (1-(max H 0.255)^2)*(1-(H+0.255)^2) - 4*(1+H^2)*0.25^2 - 0.03125 -
        2*(1+0.255^2)*J^2-0.51*J^2 ≤
      delta a A (p+r/2) (p-r/2) (q+u/2) (q-u/2) := by
  have hm : 0 ≤ H := hh.trans hh'
  have ha' : a^2 ≤ (max H 0.255)^2 := by
    rw [sq_le_sq,abs_of_nonneg (show (0:ℝ) ≤ max H 0.255 by positivity),abs_le]
    constructor <;> linarith only [ha,hh,hh',hd,hd',le_max_left H 0.255,le_max_right H 0.255]
  have hA' : A^2 ≤ (H+0.255)^2 := by
    rw [sq_le_sq,abs_of_nonneg (show (0:ℝ) ≤ H+0.255 by positivity),abs_le]
    constructor <;> linarith only [hA,hh,hh',hd,hd']
  have hmax : max H 0.255 ≤ 0.375 := max_le hH (by norm_num)
  have h₁ := mul_le_mul (sub_le_sub_left ha' 1) (sub_le_sub_left hA' 1)
    (by nlinarith only [hm,hH]) (by nlinarith only [ha',hmax,le_max_right H 0.255])
  have hh₂ : h^2 ≤ H^2 := by nlinarith only [hh,hh']
  have hd₂ : (d/2)^2 ≤ 0.255^2 := by nlinarith only [hd,hd']
  have he : a*A = h^2-(d/2)^2 := by rw [ha,hA]; ring
  have h₂ := mul_le_mul (show 1+a*A ≤ 1+H^2 by linarith only [he,hh₂,sq_nonneg (d/2)])
    (show p^2+q^2 ≤ 2*0.25^2 by
      linarith only [sq_le_sq.mpr (hp.trans (le_abs_self _)),sq_le_sq.mpr (hq.trans (le_abs_self _))])
    (by positivity) (by positivity)
  have hpq : 0.25*(h-0.25) ≤ p*q := by
    linarith only [mul_nonneg (sub_nonneg.mpr (abs_le.mp hp).2) (sub_nonneg.mpr (abs_le.mp hq).2),hs]
  have h₃ : -0.03125 ≤ 8*h*p*q := by
    linarith only [mul_le_mul_of_nonneg_left hpq hh,sq_nonneg (h-0.125)]
  have hr₂ : (|r|+|u|)^2 ≤ (2*J)^2 := by
    exact pow_le_pow_left₀ (by positivity) hr 2
  have he' : (|r|+|u|)^2 = r^2+u^2+2*|r*u| := by
    rw [add_sq,sq_abs,sq_abs,abs_mul]; ring
  have h₄ := mul_le_mul (show 1-a*A ≤ 1+0.255^2 by linarith only [he,hd₂,sq_nonneg h])
    (show r^2+u^2 ≤ 4*J^2 by linarith only [he',hr₂,abs_nonneg (r*u)])
    (by positivity) (by norm_num)
  have hru : -(r*u) ≤ J^2 := by
    have hu : 0 ≤ r^2+u^2-2*|r*u| := by
      rw [abs_mul]; linarith only [sq_nonneg (|r|-|u|),sq_abs r,sq_abs u]
    linarith only [he',hr₂,hu,neg_le_abs (r*u)]
  have h₅ := (mul_le_mul_of_nonneg_left hru hd).trans (mul_le_mul_of_nonneg_right hd' (sq_nonneg J))
  have e := delta_rect h d p q r u
  dsimp only at e
  rw [← ha,← hA] at e
  rw [e]
  linarith only [h₁,h₂,h₃,h₄,h₅,sq_nonneg ((p+r/2)*(p-r/2)-(q+u/2)*(q-u/2))]

variable {s a A b B c C : ℝ}

lemma Box.delta_negative (w : Box s a A b B c C) (ha : a+A ≤ 0) (ho : A ≤ a) :
    0 < delta a A b B c C := by
  let h := -(a+A)/2
  let d := a-A
  let p := (b+B)/2
  let q := (c+C)/2
  let r := b-B
  let u := c-C
  have hh : 0 ≤ h := by unfold h; linarith only [ha]
  have hd : 0 ≤ d := sub_nonneg.mpr ho
  have hd' : d ≤ 0.51 := by unfold d; linarith only [(abs_le.mp w.da).2]
  have h₁ : a = -h+d/2 := by unfold h d; ring
  have h₂ : A = -h-d/2 := by unfold h d; ring
  have hp : p ≤ 0.25 := by unfold p; linarith only [w.eb,w.eB,w.upper]
  have hq : q ≤ 0.25 := by unfold q; linarith only [w.ec,w.eC,w.upper]
  have hs : h+3*s ≤ p+q := by unfold h p q; linarith only [w.sum]
  have hs' : h ≤ p+q := by linarith only [hs,w.lower]
  have hp' : |p| ≤ 0.25 := abs_le.mpr ⟨by linarith only [hs',hh,hq],hp⟩
  have hq' : |q| ≤ 0.25 := abs_le.mpr ⟨by linarith only [hs',hh,hp],hq⟩
  have hr : |r| ≤ 2*(6.16*s-p) := by
    unfold r p; rw [abs_le]; constructor <;> linarith only [w.eb,w.eB]
  have hu : |u| ≤ 2*(6.16*s-q) := by
    unfold u q; rw [abs_le]; constructor <;> linarith only [w.ec,w.eC]
  have hj : |r|+|u| ≤ 2*(0.375-h) := by linarith only [hs,w.upper,hr,hu]
  rw [show b = p+r/2 by unfold p r; ring,show B = p-r/2 by unfold p r; ring,
    show c = q+u/2 by unfold q u; ring,show C = q-u/2 by unfold q u; ring]
  rcases le_total h 0.18 with hl|hl
  · refine lt_of_lt_of_le ?_ (delta_strip (J := 0.375) hh hl hd hd' h₁ h₂ (by norm_num)
      hp' hq' hs' (by linarith only [hh,hj]))
    norm_num [max_def]
  have hh' : h ≤ 0.375 := by linarith only [hj,abs_nonneg r,abs_nonneg u]
  refine lt_of_lt_of_le ?_ (delta_strip (J := 0.195) hh hh' hd hd' h₁ h₂ le_rfl
    hp' hq' hs' (by linarith only [hl,hj]))
  norm_num [max_def]

end PachSelection.Orthant.Matching
