module

public import ChartGaussian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartGaussian.Direct.Fallback
open Real Set

/-- The exact tangent parameter can be reconstructed after rounding the
slope. It need not equal the point used to propose the numerical pair. -/
def Tangent (p q : ℝ) := ∃ a, p ≤ tangentP a ∧ q = tangentQ a

lemma Tangent.zero {p : ℝ} (hp : p ≤ 1/2) : Tangent p (1/6) :=
  ⟨0,hp.trans_eq tangent_zero.1.symm,tangent_zero.2.symm⟩

private lemma support (b a : ℝ) : g b + (b-a)*tangentQ b ≤ g a := by
  unfold g tangentQ
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*(b-a)))
    (mul_nonneg (sub_nonneg.mpr ht.2) (Real.exp_pos (t*(-b))).le)
  rw [mul_assoc _ _ (exp _),← exp_add,show t*(-b)+t*(b-a) = t*(-a) by ring] at h
  linarith only [h]

/-- The two lower slopes and the two upper slopes are the outward bounds
on `q(u₀)-q` and `q-q(u₁)` in the finite verifier's crossing test. -/
structure Bracket (p q u₀ u₁ s₀ s₁ t₀ t₁ G₀ G₁ : ℝ) : Prop where
  ordered : u₀ ≤ u₁
  left : 0 < s₀
  right : 0 < s₁
  slope₀ : tangentQ u₀ - q ∈ Icc s₀ t₀
  slope₁ : q - tangentQ u₁ ∈ Icc s₁ t₁
  base₀ : G₀ ∈ Icc 0 (g u₀ + q*u₀ - p)
  base₁ : G₁ ∈ Icc 0 (g u₁ + q*u₁ - p)
  cross : 0 ≤ s₁*G₀ + s₀*G₁ - t₀*t₁*(u₁-u₀)

theorem Bracket.tangent {p q u₀ u₁ s₀ s₁ t₀ t₁ G₀ G₁ : ℝ}
    (h : Bracket p q u₀ u₁ s₀ s₁ t₀ t₁ G₀ G₁) : Tangent p q := by
  have hc : Continuous tangentQ := by unfold tangentQ; fun_prop
  let a₀ := tangentQ u₀-q
  let a₁ := q-tangentQ u₁
  have h₀ : 0 < a₀ := h.left.trans_le h.slope₀.1
  have h₁ : 0 < a₁ := h.right.trans_le h.slope₁.1
  obtain ⟨a,_,ha⟩ := intermediate_value_Icc' h.ordered hc.continuousOn
    (show q ∈ Icc (tangentQ u₁) (tangentQ u₀) from
      ⟨(sub_pos.mp h₁).le,(sub_pos.mp h₀).le⟩)
  refine ⟨a,?_,ha.symm⟩
  have hcross : 0 ≤ a₁*G₀+a₀*G₁-a₀*a₁*(u₁-u₀) := by
    refine h.cross.trans (sub_le_sub (add_le_add
      (mul_le_mul_of_nonneg_right h.slope₁.1 h.base₀.1)
      (mul_le_mul_of_nonneg_right h.slope₀.1 h.base₁.1)) ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul h.slope₀.2 h.slope₁.2 h₁.le
      (h₀.le.trans h.slope₀.2)) (sub_nonneg.mpr h.ordered)
  have hl : G₀ - a₀*(a-u₀) ≤ g a + q*a - p := by
    unfold a₀; linarith only [h.base₀.2,support u₀ a]
  have hr : G₁ - a₁*(u₁-a) ≤ g a + q*a - p := by
    unfold a₁; linarith only [h.base₁.2,support u₁ a]
  rw [tangentP,ha]
  apply le_of_mul_le_mul_left _ (add_pos h₀ h₁)
  linarith only [hcross,mul_le_mul_of_nonneg_left hl h₁.le,mul_le_mul_of_nonneg_left hr h₀.le]

end SphericalCovering.ChartGaussian.Direct.Fallback
