module

public import FaceNeedleCrossing

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open MeasureTheory Filter Real

/-- A one-crossing comparison gives first-moment order from mass order.
The converse direction gives the sharp negative-side mass estimate. -/
lemma compare_masses {μ : Measure ℝ} {w : ℝ → ℝ} {a : ℝ}
    (hc : ∀ᵐ x ∂μ, 0 ≤ (x-a)*w x) (hm : Integrable w μ)
    (hi : Integrable (fun x => x*w x) μ) : a*(∫ x, w x ∂μ) ≤ ∫ x, x*w x ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hm.const_mul a) hi
  filter_upwards [hc] with x hx
  exact sub_nonneg.mp (by rwa [← sub_mul])

lemma reflected_mass {μ : Measure ℝ} {w : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : ∀ᵐ x ∂μ, 0 ≤ (x-a)*w x) (hm : Integrable w μ)
    (hi : Integrable (fun x => x*w x) μ) (h₀ : ∫ x, x*w x ∂μ ≤ 0) : ∫ x, w x ∂μ ≤ 0 :=
  nonpos_of_mul_nonpos_right ((compare_masses hc hm hi).trans h₀) ha

lemma skew_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ skew x := by
  have h : arctan 0 ≤ arctan x := Real.arctan_strictMono.monotone hx
  rw [Real.arctan_zero] at h
  unfold skew; positivity

lemma skew_le_half (x : ℝ) : skew x ≤ 1/2 := by
  have h := Real.sin_le (show 0 ≤ 2*(Real.pi/2-Real.arctan x) from
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.arctan_lt_pi_div_two x).le))
  rw [Real.sin_two_mul,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub,
    Real.cos_arctan,Real.sin_arctan] at h
  have he : Real.cos (Real.arctan x)*Real.sin (Real.arctan x) = x/(1+x^2) := by
    rw [Real.cos_arctan,Real.sin_arctan]
    have hh : 0 < 1+x^2 := by positivity
    have hs : 0 < Real.sqrt (1+x^2) := by positivity
    field_simp
    nlinarith only [congrArg (fun u => x*u) (Real.sq_sqrt hh.le)]
  have hh : 2*(x/(1+x^2)) ≤ 2*(Real.pi/2-Real.arctan x) := by
    rw [← he,← mul_assoc,Real.cos_arctan,Real.sin_arctan]; exact h
  rw [skew,div_le_iff₀ Real.pi_pos]
  linarith only [hh]

lemma skew_mono : Monotone skew := by
  intro x y h
  apply endpoint_comparison h
  intro z _
  exact ⟨_,by unfold skew'; positivity,skew_deriv z⟩

/-- On the adverse needle branch, noise cannot reduce retention below
its noiseless value. The hypotheses use only the signed difference on
positive coordinates, not a comparison of two probability measures. -/
lemma noisy_no_worse {μ : Measure ℝ} {w : ℝ → ℝ} {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    (hc : ∀ᵐ x ∂μ, 0 ≤ (x-a)*w x) (hm : Integrable w μ) (hi : Integrable (fun x => x*w x) μ)
    (h₀ : ∫ x, x*w x ∂μ = 0) (hj : Integrable (fun x => skew (u*x)*w x) μ) :
    1/2*(∫ x, w x ∂μ) ≤ ∫ x, skew (u*x)*w x ∂μ := by
  have he : (fun x => skew (u*a)*w x) ≤ᵐ[μ] fun x => skew (u*x)*w x := by
    filter_upwards [hc] with x hx
    rcases lt_trichotomy x a with h|h|h
    · have hw : w x ≤ 0 := by
        by_contra! hp
        exact (mul_neg_of_neg_of_pos (sub_neg.mpr h) hp).not_ge hx
      exact mul_le_mul_of_nonpos_right (skew_mono (mul_le_mul_of_nonneg_left h.le hu)) hw
    · rw [h]
    exact mul_le_mul_of_nonneg_right (skew_mono (mul_le_mul_of_nonneg_left h.le hu))
      (nonneg_of_mul_nonneg_right hx (sub_pos.mpr h))
  have h := integral_mono_ae (hm.const_mul (skew (u*a))) hj he
  rw [integral_const_mul] at h
  exact (mul_le_mul_of_nonpos_right (skew_le_half (u*a))
    (reflected_mass ha hc hm hi h₀.le)).trans h

end PachSelection.Orthant.Needle
