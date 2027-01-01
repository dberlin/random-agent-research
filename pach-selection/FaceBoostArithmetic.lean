module

public import FaceBoostEnergy

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Real

lemma bump_cost {u r : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.0000003) (hc : 1/r ≤ 1+u) :
    let a := 2*u+u^2
    a/r-(a-a^2/2) ≤ 8*u^2 ∧ 1000*a ≤ 0.001 := by
  let a := 2*u+u^2
  have ha : 0 ≤ a := by unfold a; positivity
  have he : a ≤ 3*u := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_right hu' hu,hu]
  have h₀ : a/r ≤ a*(1+u) := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hc ha
  have h₁ : a^2 ≤ (3*u)^2 := pow_le_pow_left₀ ha he 2
  change a/r-(a-a^2/2) ≤ 8*u^2 ∧ 1000*a ≤ 0.001
  constructor
  · linarith only [h₀,h₁,mul_le_mul_of_nonneg_right he hu,sq_nonneg u]
  linarith only [he,hu']

lemma bump_gain {u r D k W : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.0000003)
    (hr : 0 < r) (hr' : r ≤ 1) (hc : 1/r ≤ 1+u) (hk : 0 ≤ k) (hw : 0 ≤ W)
    (hd : 8*u*k ≤ D) :
    let a := 2*u+u^2
    u*D-0.502*W ≤ (2*u*D-a*k)/r+(a-a^2/2)*k-1000*a*W-0.501*W := by
  let a := 2*u+u^2
  obtain ⟨h₀,h₁⟩ := bump_cost hu hu' hc
  have hx : 0 ≤ D := le_trans (by positivity) hd
  have hy : 2*u*D ≤ 2*u*D/r :=
    (le_div_iff₀ hr).mpr (mul_le_of_le_one_right (by positivity) hr')
  have hz := mul_le_mul_of_nonneg_right h₀ hk
  rw [sub_mul,div_mul_eq_mul_div] at hz
  change u*D-0.502*W ≤ (2*u*D-a*k)/r+(a-a^2/2)*k-1000*a*W-0.501*W
  rw [sub_div]
  linarith only [hy,hz,mul_le_mul_of_nonneg_left hd hu,mul_le_mul_of_nonneg_right h₁ hw]

end PachSelection.GramLift
