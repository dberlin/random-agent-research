module

public import ExteriorConeTail
public import ExteriorConeNegative

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set SignedTangent ConeTransfer

variable {s : Strip} {n : ℕ} {K t T x : ℝ}

def exitScale (n : ℕ) (K x : ℝ) := (-x)*√K*(angularN n x/angularM n x)

def weight (s : Strip) (n : ℕ) (K l : ℝ) :=
  s.b.ap*s.b.beta*K+l*(1+s.b.ap*(centerPrice s n K-1.01))

theorem price_floor (hs : s.Covers n K) (hx : x ∈ band n) :
    centerPrice s n K ≤ tangentValue n (centerPrice s n K) x := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  have h₀ : (0:ℝ) ∈ band n := ⟨by linarith [sqrt_pos.mpr hn₀],sqrt_pos.mpr hn₀⟩
  have hy : -x ∈ band n := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hc : 0 ≤ centerPrice s n K := div_nonneg
    (le_trans (by cases s <;> norm_num [tailL]) (scale_lower hs))
    (mul_nonneg (by norm_num) (mass_pos_ray hn h₀).le)
  rw [tangentValue,le_div_iff₀ (q_pos hn₀ hm hx)]
  exact mul_le_mul_of_nonneg_left (by linarith only [reflected_mass hn x,q_pos hn₀ hm hy]) hc

theorem scale_pos (hs : s.Covers n K) (hx : x ∈ band n) (hx₀ : x ≤ -2) :
    0 < exitScale n K x := by
  have hk := zero_lt_one.trans hs.2.1
  have hr := negative_ratio (by linarith [hs.1]) hx hx₀
  exact mul_pos (mul_pos (by linarith) (sqrt_pos.mpr hk)) (lt_of_lt_of_le zero_lt_one (hr.1.trans hr.2))

theorem weight_lower (hs : s.Covers n K) (ht : t ∈ band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (h : Bounds s n K)
    (hc : FieldCost.Test s (1/n) t ∧ FieldCost.Upper s (1/n) t)
    (hx : x ∈ band n) (hx₀ : x ≤ -2) :
    exitScale n K x * weight s n K (1/exitScale n K x) ≤
      1+s.b.ap*rayExcess n K (centerPrice s n K) t x := by
  obtain ⟨hf,hβ⟩ := root_interval hs ht ht₀ he h hc
  have hy := scale_pos hs hx hx₀
  have hK := zero_lt_one.trans hs.2.1
  have hb : 0 ≤ s.b.beta := by cases s <;> norm_num [Strip.b]
  have ha : 0 ≤ s.b.ap := by cases s <;> norm_num [Strip.b]
  have hj := (negative_mass hs.1 hx hx₀).2.1
  have hprod : K*exitScale n K x ≤ K*(√K*SignedTangent.L n x)-√K*SignedTangent.H n x := by
    rw [excess_formula (by linarith [hs.1]) hx,exitScale]
    linarith only [mul_nonneg (sub_nonneg.mpr hs.2.1.le) (mul_nonneg (sqrt_nonneg K) hj.le)]
  have hβ' := mul_le_mul hβ.1 hprod (mul_pos hK hy).le (hb.trans hβ.1)
  unfold weight rayExcess
  rw [mul_add,← mul_assoc (exitScale n K x) (1/exitScale n K x),mul_one_div_cancel hy.ne',one_mul]
  linarith only [mul_le_mul_of_nonneg_left (price_floor hs hx) ha,
    mul_le_mul_of_nonneg_left hf.2 ha,mul_le_mul_of_nonneg_left hβ' ha]

end SphericalCovering.AngularLoss.Exterior.C16.Cone
