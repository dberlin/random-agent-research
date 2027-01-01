module

public import CountFacetAffine
public import CountFacetTelescope

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

private theorem norm_variation (p w : E) (hw : ‖w‖ = 1) :
    HasDerivAt (fun r => ‖perturbedNormal p w r‖) (1 - ⟪w, p⟫ ^ 2) 0 := by
  have hd : HasDerivAt (perturbedNormal p w) (w - ⟪w, p⟫ • p) 0 := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' (0 : ℝ)).smul_const (w - ⟪w, p⟫ • p)).const_add w)
  have hn : ‖perturbedNormal p w 0‖ ^ 2 ≠ 0 := by simp [perturbedNormal, hw]
  have he : 2 * ⟪perturbedNormal p w 0, w - ⟪w, p⟫ • p⟫ / (2 * ‖perturbedNormal p w 0‖) =
      1 - ⟪w, p⟫ ^ 2 := by
    simp only [perturbedNormal, zero_smul, add_zero, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw, one_pow]
    ring
  simpa only [Real.sqrt_sq (norm_nonneg _), he] using! hd.norm_sq.sqrt hn

private theorem level_variation (p w : E) (hw : ‖w‖ = 1) (t : ℝ) :
    HasDerivAt (fun r => perturbedLevel p w t r - t * ‖perturbedNormal p w r‖)
      (t * (⟪w, p⟫ ^ 2 + ⟪w, p⟫)) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (t + t * ⟪w, p⟫)).const_add t).sub
    ((norm_variation p w hw).const_mul t)
  unfold perturbedLevel
  convert h using 1
  ring

theorem affine_variation {u : I → E} (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective u)
    {t : ℝ} (ht : 0 < t) (i : I) :
    HasDerivAt (fun r => shiftedMass t (facetSection u t i) r -
      offsetMass (fun j => perturbedNormal (u i) (u j) r)
        (fun j => t * ‖perturbedNormal (u i) (u j) r‖))
      (∑ j, t * (⟪u j, u i⟫ ^ 2 + ⟪u j, u i⟫) * (gaussianPDFReal 0 1 t * facetSection u t j t)) 0 := by
  let v (r : ℝ) (j : I) := perturbedNormal (u i) (u j) r
  let b (r : ℝ) (j : I) := perturbedLevel (u i) (u j) t r
  let a (r : ℝ) (j : I) := t * ‖v r j‖
  have hv (j : I) : Tendsto (fun r => v r j) (𝓝 0) (𝓝 (u j)) := by
    have hc : Continuous (fun r => v r j) := by unfold v perturbedNormal; fun_prop
    simpa only [v, perturbedNormal, zero_smul, add_zero] using hc.tendsto 0
  have ha (j : I) : Tendsto (fun r => a r j) (𝓝 0) (𝓝 t) := by
    simpa only [a, hu, mul_one] using (hv j).norm.const_mul t
  have hb (j : I) : Tendsto (fun r => b r j) (𝓝 0) (𝓝 t) := by
    have hc : Continuous (fun r => b r j) := by unfold b perturbedLevel; fun_prop
    simpa only [b, perturbedLevel, zero_mul, add_zero] using hc.tendsto 0
  have hd (j : I) : Tendsto (fun r => (b r j - a r j) / r) (𝓝[≠] 0)
      (𝓝 (t * (⟪u j, u i⟫ ^ 2 + ⟪u j, u i⟫))) := by
    simpa only [v, a, b, perturbedLevel, perturbedNormal, zero_smul, zero_mul, zero_add,
      add_zero, hu, mul_one, sub_self, sub_zero, smul_eq_mul, div_eq_inv_mul] using
      (level_variation (u i) (u j) (hu j) t).tendsto_slope_zero
  have hz : shiftedMass t (facetSection u t i) 0 = offsetMass (v 0) (a 0) := by
    rw [← affine_offset_mass hu i t (by norm_num : (0 : ℝ) < 1 + 0)]
    simp only [v, a, perturbedNormal, perturbedLevel, zero_smul, add_zero, hu, mul_one, zero_mul]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (offset_variation hu hinj ht hv ha hb hd).congr' ?_
  have he : ∀ᶠ r in 𝓝[≠] (0 : ℝ), 0 < 1 + r :=
    (show ∀ᶠ r in 𝓝 (0 : ℝ), 0 < 1 + r from
      (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds (by norm_num : (0 : ℝ) < 1 + 0)).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [he] with r hr
  rw [zero_add, hz, ← affine_offset_mass hu i t hr, smul_eq_mul, div_eq_inv_mul]
  change r⁻¹ * (offsetMass (v r) (b r) - offsetMass (v r) (a r)) =
    r⁻¹ * (offsetMass (v r) (b r) - offsetMass (v r) (a r) - (offsetMass (v 0) (a 0) - offsetMass (v 0) (a 0)))
  rw [sub_self, sub_zero]

theorem offset_competitor_min {u : I → E} (hu : ∀ j, ‖u j‖ = 1)
    {t : ℝ} (hmin : ∀ w : I → E, (∀ j, ‖w j‖ = 1) → polyMass u t ≤ polyMass w t) (p : E) :
    IsLocalMin (fun r => offsetMass (fun j => perturbedNormal p (u j) r)
      (fun j => t * ‖perturbedNormal p (u j) r‖)) 0 := by
  let v (r : ℝ) (j : I) := perturbedNormal p (u j) r
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, 0 < ‖v r j‖ := by
    refine eventually_all.mpr fun j => ?_
    have hc : Continuous (fun r => ‖v r j‖) := by unfold v perturbedNormal; fun_prop
    exact (isOpen_lt continuous_const hc).mem_nhds (show 0 < ‖v 0 j‖ by simp [v, perturbedNormal, hu])
  filter_upwards [he] with r hr
  let w (j : I) := ‖v r j‖⁻¹ • v r j
  have hw (j : I) : ‖w j‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr j).le), inv_mul_cancel₀ (hr j).ne']
  have heq : polyMass w t = offsetMass (v r) (fun j => t * ‖v r j‖) := by
    unfold polyMass offsetMass
    congr 1
    ext x
    refine forall_congr' fun j => ?_
    unfold w
    rw [real_inner_smul_left, ← div_eq_inv_mul, div_le_iff₀ (hr j)]
  have h := hmin w hw
  rw [heq] at h
  change offsetMass (v 0) (fun j => t * ‖v 0 j‖) ≤ _
  have hz : offsetMass (v 0) (fun j => t * ‖v 0 j‖) = polyMass u t := by
    simp only [offsetMass, v, perturbedNormal, zero_smul, add_zero, hu, mul_one, polyMass]
  rw [hz]
  exact h

end GaussianOrthoplex.Count
