module

public import TiltEquilibrium

@[expose] public section
namespace GaussianOrthoplex
open Real Set

theorem tiltIntegral_odd_flip (h α : ℝ) {f : ℝ → ℝ} (ho : Function.Odd f) :
    tiltIntegral h (-α) f = -tiltIntegral h α f := by
  unfold tiltIntegral
  have he := intervalIntegral.integral_comp_neg (a := -h) (b := h)
    (fun x => f x * tiltWeight (-α) x)
  rw [neg_neg] at he
  rw [← he, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x _
  change f (-x) * tiltWeight (-α) (-x) = -(f x * tiltWeight α x)
  unfold tiltWeight
  rw [ho x, neg_mul_neg, neg_sq, neg_mul]

theorem tiltIntegral_odd_pos {h α : ℝ} (hh : 0 < h) (hα : 0 < α) {f : ℝ → ℝ}
    (hf : Continuous f) (ho : Function.Odd f) (hn : ∀ x ∈ Icc 0 h, 0 ≤ f x)
    (hp : 0 < f (h / 2)) : 0 < tiltIntegral h α f := by
  have hc := hf.fun_mul (continuous_tiltWeight α)
  have he (x : ℝ) : f x * tiltWeight α x + f (-x) * tiltWeight α (-x) =
      f x * (tiltWeight α x - tiltWeight α (-x)) := by rw [ho x]; ring
  unfold tiltIntegral
  rw [integral_symmetric_pair hc]
  have hs (x : ℝ) (hx : 0 < x) : 0 < tiltWeight α x - tiltWeight α (-x) := by
    apply sub_pos.mpr
    apply exp_lt_exp.mpr
    rw [neg_sq, mul_neg]
    linarith only [mul_pos hα hx]
  refine intervalIntegral.integral_pos hh (by unfold tiltWeight; fun_prop) ?_
    ⟨h / 2, ⟨by linarith, by linarith⟩, ?_⟩
  · intro x hx
    rw [he]
    exact mul_nonneg (hn x ⟨hx.1.le, hx.2⟩) (hs x hx.1).le
  · rw [he]
    exact mul_pos hp (hs _ (half_pos hh))

theorem tiltIntegral_parabola_first_pos {h α : ℝ} (hh : 0 < h) (hα : 0 < α) :
    0 < tiltIntegral h α (fun x => (h ^ 2 - x ^ 2) * x) := by
  apply tiltIntegral_odd_pos hh hα (by fun_prop)
  · intro x
    ring
  · intro x hx
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx.1 hx.2 2)) hx.1
  · exact mul_pos (by linarith only [sq_pos_of_pos hh]) (half_pos hh)

theorem TiltEquilibrium.pos_iff {h α c : ℝ} (eqn : TiltEquilibrium h α c) (hh : 0 < h) :
    0 < c ↔ 0 < α := by
  have hz := tiltIntegral_parabola_pos α hh
  have he := eqn.weighted_first
  constructor
  · intro hc
    have hp := mul_pos hc hz
    rcases lt_trichotomy 0 α with ha | ha | ha
    · exact ha
    · subst α
      have hs := tiltIntegral_odd_flip h 0 (f := fun x => (h ^ 2 - x ^ 2) * x) (by intro x; ring)
      rw [neg_zero] at hs
      linarith only [hs, he, hp]
    · have hs := tiltIntegral_parabola_first_pos hh (neg_pos.mpr ha)
      rw [tiltIntegral_odd_flip h α (f := fun x => (h ^ 2 - x ^ 2) * x) (by intro x; ring)] at hs
      linarith only [hs, he, hp]
  · intro ha
    have hs := tiltIntegral_parabola_first_pos hh ha
    rw [he] at hs
    exact pos_of_mul_pos_left hs hz.le

end GaussianOrthoplex
