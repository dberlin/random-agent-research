module

public import PolyhedronPadding
public import FacetAffine
public import VolumeSlice

@[expose] public section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

private theorem affine_slice_le {p : E} (hp : ‖p‖ = 1) (w x : E) (s b : ℝ)
    {r : ℝ} (hr : 0 < 1 + r) :
    ⟪perturbedNormal p w r, slicePoint p x s⟫ ≤ 1 + r * (1 + b * ⟪w,p⟫) ↔
      ⟪w, slicePoint p x ((s - r * b) / (1 + r))⟫ ≤ 1 := by
  rw [perturbedNormal, inner_add_left, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, slicePoint_projection hp, slicePoint_inner p w x s, slicePoint_inner]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hr]
  rw [mul_add (1 + r), ← mul_assoc (1 + r) ((s - r * b) / (1 + r)), mul_div_cancel₀ _ hr.ne']
  constructor <;> intro h <;> linarith only [h]

private theorem volume_by_slices {p : E} (hp : ‖p‖ = 1) {A : Set E} (hA : MeasurableSet A) :
    volume A = ∫⁻ x : E, volume {s : ℝ | slicePoint p x s ∈ A ∧ ⟪p,x⟫ ∈ Icc (0 : ℝ) 1} := by
  let S := A ×ˢ Icc (0 : ℝ) 1
  have hs : MeasurableSet S := hA.prod measurableSet_Icc
  have h := volume_slice_swap hp
  have he := Measure.map_apply (μ := volume.prod volume) h.measurable hs
  rw [h.map_eq, Measure.prod_apply (hs.preimage h.measurable)] at he
  unfold S at he
  rw [Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at he
  exact he

private theorem volume_scaled_fiber {A : Set ℝ} (hA : MeasurableSet A) (t : ℝ)
    {a : ℝ} (ha : 0 < a) :
    volume {s : ℝ | (s - t) / a ∈ A} = ENNReal.ofReal a * volume A := by
  let B := (a⁻¹ * ·) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (by fun_prop)
  have he := Measure.map_apply (show Measurable (fun s : ℝ => s - t) by fun_prop) hB
    (μ := volume)
  rw [map_sub_right_eq_self] at he
  simp only [div_eq_inv_mul]
  change volume ((fun s : ℝ => s - t) ⁻¹' B) = _
  rw [← he]
  unfold B
  rw [Real.volume_preimage_mul_left (inv_ne_zero ha.ne'), inv_inv, abs_of_pos ha]

/-- Normal dilation by `1+r` followed by translation by `r*b` in the same direction.
The fiber calculation also covers polyhedra of infinite volume. -/
theorem affine_image_volume (u : I → E) {p : E} (hp : ‖p‖ = 1) (b : ℝ)
    {r : ℝ} (hr : 0 < 1 + r) :
    volume.real (polyhedron (fun j => perturbedNormal p (u j) r)
      (fun j => 1 + r * (1 + b * ⟪u j,p⟫))) =
      (1 + r) * volume.real (polyhedron u (fun _ => 1)) := by
  let A := polyhedron u (fun _ => 1)
  let B := polyhedron (fun j => perturbedNormal p (u j) r) (fun j => 1 + r * (1 + b * ⟪u j,p⟫))
  have hA : MeasurableSet A := polyhedron_measurable _ _
  have hB : MeasurableSet B := polyhedron_measurable _ _
  have he : volume B = ENNReal.ofReal (1 + r) * volume A := by
    rw [volume_by_slices hp hB, volume_by_slices hp hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    let F := {s : ℝ | slicePoint p x s ∈ A ∧ ⟪p,x⟫ ∈ Icc (0 : ℝ) 1}
    have hF : MeasurableSet F := (hA.preimage
      (show Measurable (fun s => slicePoint p x s) by unfold slicePoint; fun_prop)).inter
      (measurableSet_Icc.preimage (show Measurable (fun _ : ℝ => ⟪p,x⟫) from measurable_const))
    have hs : {s : ℝ | slicePoint p x s ∈ B ∧ ⟪p,x⟫ ∈ Icc (0 : ℝ) 1} =
        {s : ℝ | (s - r * b) / (1 + r) ∈ F} := by
      ext s
      simp only [F, A, B, polyhedron, mem_ofPred_eq, affine_slice_le hp _ _ _ b hr]
    rw [hs]
    exact volume_scaled_fiber hF (r * b) hr
  change (volume B).toReal = (1 + r) * (volume A).toReal
  rw [he, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le]

end GaussianOrthoplex.Count
