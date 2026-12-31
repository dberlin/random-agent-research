module

public import PachDeficitBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

/-- The sign-sensitive adverse coefficient in the star integral. -/
def starCharge (p : ℝ) := p + max 0 p / 4

/-- For two positive arms the cubic term in the integral more than pays
for the mixed part of the fifth-order inverse sine remainder. -/
lemma star_two_pos {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ m) (hy' : y ≤ m)
    (hm : m ≤ 0.275) :
    -0.2*m^3 ≤ arcsin x + arcsin y + arcsin (-(x+y)) - 2/π * starCharge (x*y*(-(x+y))) := by
  have hp : 0 ≤ x*y*(x+y) := by positivity
  have hk : 0.63 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d2]
  have h₅ : (x+y)^5 ≤ 0.3025*(x+y)^3 := by
    linarith only [mul_le_mul_of_nonneg_right (show (x+y)^2 ≤ 0.3025 by nlinarith) (by positivity :
      0 ≤ (x+y)^3)]
  have h₁ := arcsin_quintic (add_nonneg hx hy) (by linarith)
  unfold arcUpper at h₁
  rw [arcsin_neg, mul_neg, starCharge, max_eq_left (neg_nonpos.mpr hp), zero_div, add_zero, mul_neg]
  linarith only [arcsin_cubic hx (by linarith), arcsin_cubic hy (by linarith), h₁, h₅, hp,
    mul_le_mul_of_nonneg_right hk hp, pow_le_pow_left₀ hx hx' 3, pow_le_pow_left₀ hy hy' 3,
    pow_nonneg (hx.trans hx') 3]

lemma star_two_neg {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ m) (hm : m ≤ 0.275) :
    -0.2*m^3 ≤ arcsin (-x) + arcsin (-y) + arcsin (x+y) - 2/π * starCharge ((-x)*(-y)*(x+y)) := by
  have hp : 0 ≤ x*y*(x+y) := by positivity
  have ha : x*y*(x+y) ≤ m^3/4 := by
    linarith only [mul_nonneg (sq_nonneg (x-y)) (add_nonneg hx hy),
      pow_le_pow_left₀ (add_nonneg hx hy) hs 3]
  have h₁ := arcsin_quintic hx (by linarith)
  have h₂ := arcsin_quintic hy (by linarith)
  unfold arcUpper at h₁ h₂
  have hm₀ := (add_nonneg hx hy).trans hs
  have h₅ : m^5 ≤ 0.075625*m^3 := by
    linarith only [mul_le_mul_of_nonneg_right (show m^2 ≤ 0.075625 by nlinarith) (pow_nonneg hm₀ 3)]
  rw [arcsin_neg, arcsin_neg, neg_mul_neg, starCharge, max_eq_right hp]
  linarith only [h₁, h₂, arcsin_cubic (add_nonneg hx hy) (by linarith), ha, h₅,
    pow_le_pow_left₀ hx (show x ≤ m by linarith) 5, pow_le_pow_left₀ hy (show y ≤ m by linarith) 5,
    mul_le_mul_of_nonneg_right two_pi_upper hp, pow_nonneg hm₀ 3]

lemma star_same_sign {b c d m : ℝ} (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) (hs : b+c+d = 0)
    (hm : m ≤ 0.275) (h : (0 ≤ b ∧ 0 ≤ c) ∨ (b ≤ 0 ∧ c ≤ 0)) :
    -0.2*m^3 ≤ arcsin b + arcsin c + arcsin d - 2/π * starCharge (b*c*d) := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [show d = -(b+c) by linarith]
    exact star_two_pos h₁ h₂ hb hc hm
  · have ht := star_two_neg (neg_nonneg.mpr h₁) (neg_nonneg.mpr h₂)
      (show -b + -c ≤ m by linarith) hm
    rwa [neg_neg, neg_neg, show -b + -c = d by linarith] at ht

theorem star_endpoint {b c d m : ℝ} (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) (hs : b+c+d = 0)
    (hm : m ≤ 0.275) : -0.2*m^3 ≤ arcsin b + arcsin c + arcsin d - 2/π * starCharge (b*c*d) := by
  have h : ((0 ≤ b ∧ 0 ≤ c) ∨ (b ≤ 0 ∧ c ≤ 0)) ∨
      ((0 ≤ c ∧ 0 ≤ d) ∨ (c ≤ 0 ∧ d ≤ 0)) ∨ ((0 ≤ d ∧ 0 ≤ b) ∨ (d ≤ 0 ∧ b ≤ 0)) := by grind
  rcases h with h | h | h
  · exact star_same_sign hb hc hd hs hm h
  · rw [show b*c*d = c*d*b by ring]
    linarith only [star_same_sign hc hd hb (by linarith) hm h]
  · rw [show b*c*d = d*b*c by ring]
    linarith only [star_same_sign hd hb hc (by linarith) hm h]

end PachSelection.Orthant
