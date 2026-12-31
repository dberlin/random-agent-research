module

public import PachStarEndpoint
public import PachFacetStar

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

/-- Conditional standard deviations on the two unused star arms after
clearing their common variance denominator. -/
def starScale (u b c d : ℝ) := √((1-u^2*(b^2+c^2))*(1-u^2*(b^2+d^2)))

def starOpposite (u b c d : ℝ) := u^2*c*d / starScale u b c d

lemma star_scale {b c d u : ℝ} (h : b^2+c^2+d^2 < 1) (hu : u^2 ≤ 1) :
    0 < starScale u b c d ∧ starScale u b c d ≤ 1 ∧ |starOpposite u b c d| < 1 := by
  have h₀ : u^2*(b^2+c^2+d^2) < 1 := (mul_le_of_le_one_left (by positivity) hu).trans_lt h
  have h₁ : 0 < 1-u^2*(b^2+c^2) := by linarith only [h₀,mul_nonneg (sq_nonneg u) (sq_nonneg d)]
  have h₂ : 0 < 1-u^2*(b^2+d^2) := by linarith only [h₀,mul_nonneg (sq_nonneg u) (sq_nonneg c)]
  have h₃ : 0 < 1-u^2*b^2 := by linarith only [h₁,mul_nonneg (sq_nonneg u) (sq_nonneg c)]
  have hp : 0 < starScale u b c d := sqrt_pos.mpr (mul_pos h₁ h₂)
  refine ⟨hp,?_,?_⟩
  · unfold starScale
    rw [sqrt_le_iff]
    refine ⟨zero_le_one, ?_⟩
    rw [one_pow]
    exact (mul_le_of_le_one_left h₂.le (sub_le_self _ (by positivity))).trans
      (sub_le_self _ (by positivity))
  · rw [starOpposite, abs_div, abs_of_pos hp, div_lt_one hp, starScale, lt_sqrt (abs_nonneg _), sq_abs]
    linarith only [mul_pos h₃ (sub_pos.mpr h₀)]

lemma arc_ratio {x : ℝ} (hx : x ≠ 0) : arcsin x / x = arcsin |x| / |x| := by
  rcases hx.lt_or_gt with h | h
  · rw [abs_of_neg h, arcsin_neg, neg_div_neg_eq]
  · rw [abs_of_pos h]

lemma star_lower_arm {b c d m : ℝ} (hc : c ≤ m) (hd : d ≤ m) (hs : b+c+d = 0)
    (hprod : 0 < b*c*d) : -m ≤ b := by
  by_contra! hb
  have hb' : b < 0 := by linarith
  exact hprod.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hb'.le (by linarith)) (by linarith))

lemma star_positive_estimate {b c d u : ℝ} (hb : |b| ≤ 0.275) (hc : |c| ≤ 0.275)
    (hd : |d| ≤ 0.275) (hu : u^2 ≤ 1) :
    |starOpposite u b c d| ≤ 0.09 ∧
      1.01 ≤ 1.25 * (starScale u b c d * √(1-(u*b)^2)) := by
  have h (x : ℝ) (hx : |x| ≤ 0.275) : u^2*x^2 ≤ 0.075625 := by
    have he := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at he
    exact (mul_le_of_le_one_left (sq_nonneg x) hu).trans (by linarith)
  have hs : 0.84875 ≤ starScale u b c d := by
    rw [starScale, le_sqrt (by norm_num) (mul_nonneg (by linarith [h b hb,h c hc])
      (by linarith [h b hb,h d hd]))]
    rw [sq]
    exact mul_le_mul (by linarith [h b hb,h c hc]) (by linarith [h b hb,h d hd])
      (by norm_num) (by linarith [h b hb,h c hc])
  have hv : 0.96 ≤ √(1-(u*b)^2) := by
    rw [mul_pow, le_sqrt (by norm_num) (by linarith [h b hb])]
    linarith [h b hb]
  constructor
  · rw [starOpposite, abs_div, abs_of_pos (by linarith : 0 < starScale u b c d),
      div_le_iff₀ (by linarith), abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u)]
    linarith only [hs, mul_le_mul (mul_le_mul hu hc (abs_nonneg _) zero_le_one) hd
      (abs_nonneg _) (by norm_num)]
  · linarith only [mul_le_mul hs hv (by norm_num) (by linarith)]

/-- The signed contribution of a single differentiated arm. For a negative
triple product both inverse factors help; for a positive product each arm
has magnitude at most `M`, giving the upper coefficient `1.25`. -/
theorem star_derivative_bound {b c d m u : ℝ} (hm : m ≤ 0.275) (hb : b ≤ m) (hc : c ≤ m)
    (hd : d ≤ m) (hs : b+c+d = 0) (ht : u ∈ Set.Icc (0:ℝ) 1) :
    b / √(1-(u*b)^2) * arcsin (starOpposite u b c d) ≤ u^2 * starCharge (b*c*d) := by
  have hu : u^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have hsum : b^2+c^2+d^2 < 1 := by
    linarith only [star_sq hb hc hd hs, pow_le_pow_left₀ (show 0 ≤ m by linarith) hm 2]
  have h₁ : (u*b)^2 < 1 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg b) hu).trans_lt (by nlinarith)
  let z := starOpposite u b c d
  let D := starScale u b c d
  let G := √(1-(u*b)^2)
  obtain ⟨hD,hD',hz⟩ := star_scale hsum hu
  have hG : 0 < G := sqrt_pos.mpr (sub_pos.mpr h₁)
  have hG' : G ≤ 1 := sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hDG : 0 < D*G := mul_pos hD hG
  have hprod : z*D = u^2*c*d := div_mul_cancel₀ _ hD.ne'
  by_cases hz₀ : z = 0
  · change b / G * arcsin z ≤ _
    rw [hz₀, arcsin_zero, mul_zero, starCharge, mul_add]
    rw [hz₀,zero_mul] at hprod
    have hzero : u^2*(b*c*d) = 0 := by linarith only [congrArg (fun x => x*b) hprod]
    rw [hzero, zero_add]
    exact mul_nonneg (sq_nonneg _) (div_nonneg (le_max_left _ _) (by norm_num))
  let R := arcsin z / z / (D*G)
  have he : b / G * arcsin z = u^2 * (b*c*d) * R := by
    have hEq : u^2*(b*c*d) = b*(z*D) := by rw [hprod]; ring
    rw [hEq]
    unfold R
    have hD₀ : 0 < D := hD
    field_simp
  change b / G * arcsin z ≤ _
  rw [he]
  by_cases hp : b*c*d ≤ 0
  · have hR : 1 ≤ R := by
      rw [show R = arcsin z / z / (D*G) from rfl, le_div_iff₀ hDG, one_mul, arc_ratio hz₀,
        le_div_iff₀ (abs_pos.mpr hz₀)]
      have hsmall : D*G ≤ 1 := (mul_le_of_le_one_left hG.le hD').trans hG'
      linarith only [mul_le_mul_of_nonneg_right hsmall (abs_nonneg z),
        arcsin_cubic (abs_nonneg z) hz, pow_nonneg (abs_nonneg z) 3]
    rw [starCharge, max_eq_left hp, zero_div, add_zero]
    simpa only [mul_one] using mul_le_mul_of_nonpos_left hR
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hp)
  · have hpos := not_le.mp hp
    have hb' : |b| ≤ 0.275 := (abs_le.mpr ⟨star_lower_arm hc hd hs hpos,hb⟩).trans hm
    have hc' : |c| ≤ 0.275 := (abs_le.mpr ⟨star_lower_arm hd hb (by linarith)
      (by linarith only [hpos]),hc⟩).trans hm
    have hd' : |d| ≤ 0.275 := (abs_le.mpr ⟨star_lower_arm hb hc (by linarith)
      (by linarith only [hpos]),hd⟩).trans hm
    obtain ⟨hz',hbd⟩ := star_positive_estimate hb' hc' hd' hu
    have hR : R ≤ 1.25 := by
      unfold R
      rw [div_le_iff₀ hDG, arc_ratio hz₀, div_le_iff₀ (abs_pos.mpr hz₀)]
      exact (arcsin_small (abs_nonneg z) hz').trans (mul_le_mul_of_nonneg_right hbd (abs_nonneg _))
    rw [starCharge, max_eq_right hpos.le]
    linarith only [mul_le_mul_of_nonneg_left hR (mul_nonneg (sq_nonneg u) hpos.le)]

end PachSelection.Orthant
