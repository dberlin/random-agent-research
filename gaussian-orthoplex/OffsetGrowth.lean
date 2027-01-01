module

public import VolumeScale
public import VolumePrekopa
public import PolyhedronPadding

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem normalized_volume {K : Set E} {a : ℝ} (ha : 0 < a) (hK : volume.real K = a ^ d) :
    volume.real (a⁻¹ • K) = 1 := by
  rw [measureReal_def, volume_scaled K (inv_pos.mpr ha), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (inv_pos.mpr ha).le d), ← measureReal_def, hK,
    inv_pow, inv_mul_cancel₀ (pow_pos ha d).ne']

/-- Brunn–Minkowski in the inclusion form needed for simultaneous offset shifts. -/
theorem volume_growth {K P T : Set E} {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hK : MeasurableSet K) (hP : MeasurableSet P) (hT : MeasurableSet T) (hf : volume T ≠ ∞)
    (hA : volume.real K = a ^ d) (hB : volume.real P = b ^ d)
    (hsub : ∀ x ∈ K, ∀ y ∈ P, x + s • y ∈ T) : (a + s * b) ^ d ≤ volume.real T := by
  let z := a + s * b
  have hz : 0 < z := add_pos ha (mul_pos hs hb)
  have hmix : ∀ x ∈ a⁻¹ • K, ∀ y ∈ b⁻¹ • P,
      (a/z) • x + (s*b/z) • y ∈ z⁻¹ • T := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine mem_smul_set.mpr ⟨x + s • y, hsub x hx y hy, ?_⟩
    rw [smul_add, smul_smul, smul_smul, smul_smul,
      show a / z * a⁻¹ = z⁻¹ by field_simp,
      show s * b / z * b⁻¹ = z⁻¹ * s by field_simp]
  have hi := volume_interpolate (div_pos ha hz) (div_pos (mul_pos hs hb) hz)
    (by rw [← add_div]; exact div_self hz.ne') (hK.const_smul_of_ne_zero (inv_ne_zero ha.ne'))
    (hP.const_smul_of_ne_zero (inv_ne_zero hb.ne')) (hT.const_smul_of_ne_zero (inv_ne_zero hz.ne')) hmix
  have ht : volume (z⁻¹ • T) ≠ ∞ := by
    rw [volume_scaled T (inv_pos.mpr hz)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have hr := ENNReal.toReal_mono ht hi
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← measureReal_def, ← measureReal_def, normalized_volume ha hA, normalized_volume hb hB,
    Real.one_rpow, Real.one_rpow, one_mul, volume_scaled T (inv_pos.mpr hz), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (inv_pos.mpr hz).le d), inv_pow, ← div_eq_inv_mul,
    le_div_iff₀ (pow_pos hz d), one_mul] at hr
  exact hr

variable {α : Type*} [Finite α]

theorem offset_first_variation_lower {u : α → E} {h : α → ℝ} {a b S : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : volume.real (polyhedron u h) = a ^ d)
    (hB : volume.real (polyhedron u (fun _ => 1)) = b ^ d)
    (hf : ∀ᶠ s in 𝓝[>] (0 : ℝ), volume (polyhedron u (fun i => h i + s)) ≠ ∞)
    (hS : Tendsto (fun s => (volume.real (polyhedron u (fun i => h i + s)) -
      volume.real (polyhedron u h)) / s) (𝓝[>] (0 : ℝ)) (𝓝 S)) :
    d * a ^ (d - 1) * b ≤ S := by
  have hd : HasDerivAt (fun s => (a + s * b) ^ d) (d * a ^ (d - 1) * b) 0 := by
    simpa only [zero_mul, add_zero, one_mul] using
      ((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).fun_pow d)
  refine le_of_tendsto_of_tendsto hd.tendsto_slope_zero_right hS ?_
  filter_upwards [hf, self_mem_nhdsWithin] with s hfs hs
  have hs' : 0 < s := hs
  simp only [zero_add, zero_mul, add_zero, smul_eq_mul, ← div_eq_inv_mul, hA]
  refine div_le_div_of_nonneg_right (sub_le_sub ?_ le_rfl) hs'.le
  refine volume_growth ha hb hs' (polyhedron_measurable u h) (polyhedron_measurable u _)
    (polyhedron_measurable u _) hfs hA hB ?_
  intro x hx y hy i
  rw [inner_add_right, real_inner_smul_right]
  exact add_le_add (hx i) (mul_le_of_le_one_right hs'.le (hy i))

end GaussianOrthoplex
