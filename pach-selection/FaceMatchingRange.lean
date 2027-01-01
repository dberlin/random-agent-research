module

public import FaceMatchingEnclosure

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching

/-- Rectangle estimates used by the nonpositive matching criterion.
The two differences `r,u` are signed. -/
structure Slice (l H o P h d p q r u : ℝ) : Prop where
  h₀ : 0 ≤ l
  d₀ : 0 ≤ o
  lh : l ≤ h
  hH : h ≤ H
  od : o ≤ d/2
  dP : d/2 ≤ P
  dpos : 0 < d
  hcap : H ≤ 0.3728
  dcap : P ≤ 0.255
  p_abs : |p| ≤ 0.2464
  q_abs : |q| ≤ 0.2464
  pq : min (0.4225*l^2) (0.2464*(l+0.12-0.2464)) ≤ p*q
  gaps : |r|+|u| ≤ 2*(0.3728-l)
  rgap : |r| ≤ d
  ugap : |u| ≤ d

variable {s a A b B c C l H o P h d p q r u : ℝ}

lemma product_floor (hl : 0 ≤ l) (hl' : l ≤ 9.32*s) (hs : s ≤ 0.04) (hp : p ≤ 6.16*s)
    (hq : q ≤ 6.16*s) (hpq : l+3*s ≤ p+q) :
    min (0.4225*l^2) (0.2464*(l+0.12-0.2464)) ≤ p*q := by
  have h₀ : 0 ≤ s := by linarith only [hl,hl']
  have h₁ : 6.16*s*(l-3.16*s) ≤ p*q := by
    linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq),mul_le_mul_of_nonneg_left hpq h₀]
  have h₂ : 0.4225*l^2 ≤ 6.16*(25*l/233)*(l-3.16*(25*l/233)) := by linarith only [sq_nonneg l]
  rcases le_total l (3.16*(s+25*l/233)) with h|h
  · apply le_trans (min_le_right _ _)
    have he : 0 ≤ 3.16*(s+0.04)-l := by linarith only [h,hs,hl']
    linarith only [h₁,mul_nonneg (sub_nonneg.mpr hs) he]
  apply le_trans (min_le_left _ _)
  linarith only [h₁,h₂,mul_nonneg (show 0 ≤ s-25*l/233 by linarith only [hl']) (sub_nonneg.mpr h)]

lemma Box.slice (w : Box s a A b B c C) (ha : a+A ≤ 0) (hd : 0 < a-A)
    (hr : |b-B| ≤ a-A) (hu : |c-C| ≤ a-A) (hl : 0 ≤ l) (ho : 0 ≤ o)
    (hlh : l ≤ -(a+A)/2) (hhH : -(a+A)/2 ≤ H) (hod : o ≤ (a-A)/2) (hdP : (a-A)/2 ≤ P)
    (hH : H ≤ 0.3728) (hP : P ≤ 0.255) :
    Slice l H o P (-(a+A)/2) (a-A) ((b+B)/2) ((c+C)/2) (b-B) (c-C) := by
  have hs : l+3*s ≤ (b+B)/2+(c+C)/2 := by linarith only [w.sum,hlh]
  have h₁ : (b+B)/2 ≤ 6.16*s := by linarith only [w.eb,w.eB]
  have h₂ : (c+C)/2 ≤ 6.16*s := by linarith only [w.ec,w.eC]
  have h₃ : |b-B| ≤ 2*(6.16*s-(b+B)/2) := by rw [abs_le]; constructor <;> linarith only [w.eb,w.eB]
  have h₄ : |c-C| ≤ 2*(6.16*s-(c+C)/2) := by rw [abs_le]; constructor <;> linarith only [w.ec,w.eC]
  refine ⟨hl,ho,hlh,hhH,hod,hdP,hd,hH,hP,?_,?_,product_floor hl (by linarith only [hs,h₁,h₂])
    w.upper h₁ h₂ hs,by linarith only [w.upper,hs,h₃,h₄],hr,hu⟩
  all_goals rw [abs_le]; constructor <;> linarith only [ha,w.sum,h₁,h₂,w.upper,w.lower]

lemma Slice.gap_product (w : Slice l H o P h d p q r u) :
    |r*u| ≤ (0.3728-l)^2 ∧ (r*u)/d ≤ 0.3728-l ∧ r^2+u^2 ≤ 4*(0.3728-l)^2 := by
  have h₁ := pow_le_pow_left₀ (show 0 ≤ |r|+|u| by positivity) w.gaps 2
  have h₂ : (|r|+|u|)^2 = r^2+u^2+2*|r*u| := by rw [add_sq,sq_abs,sq_abs,abs_mul]; ring
  have h₃ : 2*|r*u| ≤ r^2+u^2 := by rw [abs_mul]; linarith only [sq_nonneg (|r|-|u|),sq_abs r,sq_abs u]
  refine ⟨by linarith only [h₁,h₂,h₃],?_,by linarith only [h₁,h₂,abs_nonneg (r*u)]⟩
  apply (div_le_iff₀ w.dpos).mpr
  have h₄ : |r*u| ≤ |r| * d := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left w.ugap (abs_nonneg _)
  have h₅ : |r*u| ≤ |u| * d := by rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_left w.rgap (abs_nonneg _)
  linarith only [le_abs_self (r*u),h₄,h₅,mul_le_mul_of_nonneg_right w.gaps w.dpos.le]

lemma Slice.K_bound (w : Slice l H o P h d p q r u) :
    -(0.3728-l)^2 ≤ (p+r/2)*(p-r/2)+(q+u/2)*(q-u/2) ∧
    (p+r/2)*(p-r/2)+(q+u/2)*(q-u/2) ≤ 2*0.2464^2 := by
  constructor
  · linarith only [w.gap_product.2.2,sq_nonneg p,sq_nonneg q]
  linarith only [sq_le_sq.mpr (w.p_abs.trans (le_abs_self _)),sq_le_sq.mpr (w.q_abs.trans (le_abs_self _)),
    sq_nonneg r,sq_nonneg u]

lemma Slice.R_bound (w : Slice l H o P h d p q r u) :
    1+l^2-P^2-2*0.2464^2-(0.3728-l) ≤ 1+(-h+d/2)*(-h-d/2)-
      ((p+r/2)*(p-r/2)+(q+u/2)*(q-u/2))-r*u/d := by
  have h₁ := pow_le_pow_left₀ w.h₀ w.lh 2
  have h₂ := pow_le_pow_left₀ (w.d₀.trans w.od) w.dP 2
  linarith only [w.K_bound.2,w.gap_product.2.1,h₁,h₂]

end PachSelection.Orthant.Matching
