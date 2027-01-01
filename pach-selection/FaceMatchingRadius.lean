module

public import FaceMatchingRange

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching
open Real
variable {l H o P h d p q r u : ℝ}

def xcap (l H o P : ℝ) := max (H-o) (P-l)
def xfloor (l H o P : ℝ) := max 0 (max (l-P) (o-H))
def prodMin (l : ℝ) := min (0.4225*l^2) (0.2464*(l+0.12-0.2464))
def kcap (l : ℝ) := max (2*0.2464^2) ((0.3728-l)^2)
def leftBound (l H o P : ℝ) :=
  min ((o-H)*(1-(l+o)^2)) ((o-H)*(1-(H+P)^2))+2*prodMin l-(0.3728-l)^2/2-2*(H+P)*0.2464^2
def eBound (l H o P : ℝ) :=
  max ((H+P)-2*prodMin l+(0.3728-l)^2/2+xcap l H o P*kcap l)
    (-(l+o)*(1-xcap l H o P^2)+2*0.2464^2+(0.3728-l)^2/2+xcap l H o P*kcap l)
def gBound (l H o P : ℝ) :=
  max (-leftBound l H o P) (max 0 (P-l)+2*0.2464^2+(0.3728-l)^2/2+(H+P)*(0.3728-l)^2)
def detMin (l H o P : ℝ) :=
  (1-(H+P)^2)*(1-xcap l H o P^2)-4*(1+H^2)*0.2464^2+8*min (H*prodMin l) (l*prodMin l)-
    2*(1+P^2)*(0.3728-l)^2-2*P*(0.3728-l)^2

lemma Slice.radius (w : Slice l H o P h d p q r u) :
    xfloor l H o P ≤ |-h+d/2| ∧ |-h+d/2| ≤ xcap l H o P ∧
    l+o ≤ h+d/2 ∧ h+d/2 ≤ H+P := by
  refine ⟨max_le (abs_nonneg _) (max_le ?_ ?_),abs_le.mpr ⟨?_,?_⟩,add_le_add w.lh w.od,add_le_add w.hH w.dP⟩
  · linarith only [neg_le_abs (-h+d/2),w.lh,w.dP]
  · linarith only [le_abs_self (-h+d/2),w.hH,w.od]
  · unfold xcap; linarith only [le_max_left (H-o) (P-l),w.hH,w.od]
  · unfold xcap; linarith only [le_max_right (H-o) (P-l),w.lh,w.dP]

lemma Slice.radii_sq (w : Slice l H o P h d p q r u) :
    xfloor l H o P^2 ≤ (-h+d/2)^2 ∧ (-h+d/2)^2 ≤ xcap l H o P^2 ∧
    (l+o)^2 ≤ (-h-d/2)^2 ∧ (-h-d/2)^2 ≤ (H+P)^2 := by
  obtain ⟨hx,hy,hz,ht⟩ := w.radius
  have h₁ := pow_le_pow_left₀ (show 0 ≤ xfloor l H o P from le_max_left _ _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h₃ := pow_le_pow_left₀ (add_nonneg w.h₀ w.d₀) hz 2
  have h₄ := pow_le_pow_left₀ ((add_nonneg w.h₀ w.d₀).trans hz) ht 2
  rw [sq_abs] at h₁ h₂
  exact ⟨h₁,h₂,by linarith only [h₃],by linarith only [h₄]⟩

lemma Slice.det_lower (w : Slice l H o P h d p q r u) :
    detMin l H o P ≤ delta (-h+d/2) (-h-d/2) (p+r/2) (p-r/2) (q+u/2) (q-u/2) := by
  have h₁ : 0 ≤ 1-(H+P)^2 := by
    have hlo := (w.h₀.trans w.lh).trans w.hH
    have hdo := (w.d₀.trans w.od).trans w.dP
    nlinarith only [add_nonneg hlo hdo,add_le_add w.hcap w.dcap]
  have h₂ : 0 ≤ 1-(-h+d/2)^2 := by
    have ha := w.radius.2.1
    have he : xcap l H o P ≤ 0.375 := max_le (by linarith only [w.hcap,w.d₀]) (by linarith only [w.dcap,w.h₀])
    linarith only [sq_le_sq.mpr ((ha.trans he).trans (le_abs_self _))]
  have h₃ := mul_le_mul (sub_le_sub_left w.radii_sq.2.2.2 1) (sub_le_sub_left w.radii_sq.2.1 1)
    (by
      have he : xcap l H o P ≤ 0.375 := max_le (by linarith only [w.hcap,w.d₀]) (by linarith only [w.dcap,w.h₀])
      nlinarith only [he,(abs_nonneg _).trans w.radius.2.1])
    (h₁.trans (sub_le_sub_left w.radii_sq.2.2.2 1))
  have h₄ : 1+(-h+d/2)*(-h-d/2) ≤ 1+H^2 := by
    linarith only [pow_le_pow_left₀ (w.h₀.trans w.lh) w.hH 2,sq_nonneg d]
  have h₅ := mul_le_mul h₄ (show p^2+q^2 ≤ 2*0.2464^2 by
    linarith only [sq_le_sq.mpr (w.p_abs.trans (le_abs_self _)),sq_le_sq.mpr (w.q_abs.trans (le_abs_self _))])
    (by positivity) (by positivity)
  have h₆ : min (H*prodMin l) (l*prodMin l) ≤ h*(p*q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left w.pq (w.h₀.trans w.lh))
    rcases le_total (prodMin l) 0 with hs|hs
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonpos_right w.hH hs)
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right w.lh hs)
  have h₇ := mul_le_mul (show 1-(-h+d/2)*(-h-d/2) ≤ 1+P^2 by
    linarith only [pow_le_pow_left₀ (w.d₀.trans w.od) w.dP 2,sq_nonneg h]) w.gap_product.2.2
    (by positivity) (by positivity)
  have h₈ := (mul_le_mul_of_nonneg_left ((neg_le_abs (r*u)).trans w.gap_product.1) w.dpos.le).trans
    (mul_le_mul_of_nonneg_right (show d ≤ 2*P by linarith only [w.dP]) (sq_nonneg _))
  rw [delta_rect]
  unfold detMin
  linarith only [h₃,h₅,h₆,h₇,h₈,sq_nonneg ((p+r/2)*(p-r/2)-(q+u/2)*(q-u/2))]

end PachSelection.Orthant.Matching
