module

public import CountVolumeTelescope
public import CountDefinitions
public import CountAffineImageVolume

@[expose] public section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

private theorem axial_level_limit (p w : E) (hw : ‖w‖ = 1) (b : ℝ) :
    Tendsto (fun r => (1 + r * (1 + b * ⟪w, p⟫) - ‖perturbedNormal p w r‖) / r)
      (𝓝[≠] 0) (𝓝 (⟪w, p⟫ ^ 2 + b * ⟪w, p⟫)) := by
  have hd : HasDerivAt (perturbedNormal p w) (w - ⟪w, p⟫ • p) 0 := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' (0 : ℝ)).smul_const (w - ⟪w, p⟫ • p)).const_add w)
  have hn : ‖perturbedNormal p w 0‖ ^ 2 ≠ 0 := by simp [perturbedNormal, hw]
  have he : 2 * ⟪perturbedNormal p w 0, w - ⟪w, p⟫ • p⟫ / (2 * ‖perturbedNormal p w 0‖) =
      1 - ⟪w, p⟫ ^ 2 := by
    simp only [perturbedNormal, zero_smul, add_zero, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw, one_pow]
    ring
  have hnorm : HasDerivAt (fun r => ‖perturbedNormal p w r‖) (1 - ⟪w, p⟫ ^ 2) 0 := by
    simpa only [Real.sqrt_sq (norm_nonneg _), he] using! hd.norm_sq.sqrt hn
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (1 + b * ⟪w, p⟫)).const_add 1).fun_sub hnorm
  rw [one_mul, show 1 + b * ⟪w, p⟫ - (1 - ⟪w, p⟫ ^ 2) = ⟪w, p⟫ ^ 2 + b * ⟪w, p⟫ by ring] at h
  simpa only [perturbedNormal, zero_smul, zero_mul, zero_add, add_zero, hw, sub_self,
    sub_zero, smul_eq_mul, div_eq_inv_mul] using h.tendsto_slope_zero

private theorem normalized_volume_min {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {R : ℝ}
    (hR : ControlsTangent u R)
    (hmin : ∀ w : I → E, (∀ j, ‖w j‖ = 1) →
      volume (polyhedron u (fun _ => 1)) ≤ volume {x | ∀ j, ⟪w j, x⟫ ≤ 1})
    {v : ℝ → I → E} (hv : ∀ j, Tendsto (fun r => v r j) (𝓝 0) (𝓝 (u j))) (hz : v 0 = u) :
    IsLocalMin (fun r => volume.real (polyhedron (v r) (fun j => ‖v r j‖))) 0 := by
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, ‖v r j‖ ∈ Ioo (0:ℝ) 2 := by
    refine eventually_all.mpr fun j => ?_
    have h := (hv j).norm
    rw [hu] at h
    exact h.eventually (Ioo_mem_nhds zero_lt_one one_lt_two)
  filter_upwards [hR.2.2 v hv, he] with r hr h
  let w (j : I) := ‖v r j‖⁻¹ • v r j
  have hw (j : I) : ‖w j‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (h j).1.le), inv_mul_cancel₀ (h j).1.ne']
  have hp : {x | ∀ j, ⟪w j, x⟫ ≤ 1} = polyhedron (v r) (fun j => ‖v r j‖) := by
    ext x
    refine forall_congr' fun j => ?_
    unfold w
    rw [real_inner_smul_left, ← div_eq_inv_mul, div_le_iff₀ (h j).1, one_mul]
  have hle := hmin w hw
  rw [hp] at hle
  have hf := ne_top_of_le_ne_top (isCompact_closedBall (0 : E) R).measure_lt_top.ne
    (measure_mono (μ := volume) (hr (fun j => ‖v r j‖) (fun j => (h j).2.le)))
  simp only [hz, hu, measureReal_def]
  exact ENNReal.toReal_mono hf hle

/-- At a volume minimizer the derivative of the affine image is exactly the sum of the
normalization-corrected offset variations. Translation parameter `b` is unrestricted. -/
theorem volume_axial_balance {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {R : ℝ} (hR : ControlsTangent u R)
    (hmin : ∀ w : I → E, (∀ j, ‖w j‖ = 1) →
      volume (polyhedron u (fun _ => 1)) ≤ volume {x | ∀ j, ⟪w j, x⟫ ≤ 1})
    {p : E} (hp : ‖p‖ = 1) (b : ℝ) :
    (∑ j, (⟪u j, p⟫ ^ 2 + b * ⟪u j, p⟫) * volumeSection u R j 1) =
      volume.real (polyhedron u (fun _ => 1)) := by
  let v (r : ℝ) (j : I) := perturbedNormal p (u j) r
  let a (r : ℝ) (j : I) := ‖v r j‖
  let c (r : ℝ) (j : I) := 1 + r * (1 + b * ⟪u j, p⟫)
  let D (j : I) := ⟪u j, p⟫ ^ 2 + b * ⟪u j, p⟫
  let M := volume.real (polyhedron u (fun _ => 1))
  let N (r : ℝ) := volume.real (polyhedron (v r) (a r))
  have hz : v 0 = u := by funext j; simp [v, perturbedNormal]
  have hv (j : I) : Tendsto (fun r => v r j) (𝓝 0) (𝓝 (u j)) := by
    have hc : Continuous (fun r => v r j) := by unfold v perturbedNormal; fun_prop
    simpa only [hz] using hc.tendsto 0
  have ha (j : I) : Tendsto (fun r => a r j) (𝓝 0) (𝓝 1) := by
    simpa only [a, hu] using (hv j).norm
  have hc (j : I) : Tendsto (fun r => c r j) (𝓝 0) (𝓝 1) := by
    have hh : Continuous (fun r => c r j) := by unfold c; fun_prop
    simpa only [c, zero_mul, add_zero] using hh.tendsto 0
  have hvar := volume_variation hu hinj hR (D := D) hv ha hc
    (fun j => axial_level_limit p (u j) (hu j) b)
  have hm : N 0 = M := by simp only [N, a, hz, hu, M]
  have hd : HasDerivAt (fun r => (1 + r) * M - N r) (∑ j, D j * volumeSection u R j 1) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine hvar.congr' ?_
    have hpos : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < 1 + r :=
      (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds (by norm_num : (0 : ℝ) < 1 + 0)
    filter_upwards [hpos.filter_mono nhdsWithin_le_nhds] with r hr
    have he : volume.real (polyhedron (v r) (c r)) = (1 + r) * M := affine_image_volume u hp b hr
    simp only [he, zero_add, add_zero, one_mul, hm, sub_self, sub_zero, smul_eq_mul, div_eq_inv_mul]
    rfl
  have hlin : HasDerivAt (fun r => (1 + r) * M) M 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const M)
  have hN : HasDerivAt N (M - ∑ j, D j * volumeSection u R j 1) 0 := by
    simpa only [sub_sub_cancel] using hlin.fun_sub hd
  have hlocal : IsLocalMin N 0 := normalized_volume_min hu hR hmin hv hz
  exact (sub_eq_zero.mp (hlocal.hasDerivAt_eq_zero hN)).symm

end GaussianOrthoplex.Count
