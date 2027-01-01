module

public import FaceCutLocalization
public import FaceStarPath

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open Real Set MeasureTheory Filter Topology Needle

def response (L : Plane →L[ℝ] ℝ) (c u : ℝ) (z : Plane) :=
  -skew' (u*coordinate L c z)*moment L c z

lemma response_deriv (L : Plane →L[ℝ] ℝ) (c u : ℝ) (z : Plane) :
    HasDerivAt (fun s => loss L c s z) (response L c u z) u := by
  have he := (skew_deriv (u*coordinate L c z)).comp u ((hasDerivAt_id' u).mul_const (coordinate L c z))
  convert (((he.const_add (1/2:ℝ)).const_sub (4/9:ℝ)).const_mul (weight z)) using 1
  · rfl
  unfold response moment; ring

lemma response_zero {K : Set Plane} (hk : IsCompact K) (L : Plane →L[ℝ] ℝ) (c : ℝ) :
    HasDerivAt (fun s => ∫ z in K, loss L c s z) (-(2/π)*(∫ z in K, moment L c z)) 0 := by
  let μ := volume.restrict K
  have hi (s : ℝ) : Integrable (loss L c s) μ := (loss_cont L c s).continuousOn.integrableOn_compact hk
  have hm : Integrable (moment L c) μ := (moment_cont L c).continuousOn.integrableOn_compact hk
  have hz (z : Plane) : response L c 0 z = -(2/π)*moment L c z := by simp [response,skew']
  have h₀ : Integrable (response L c 0) μ := by
    rw [funext hz]; exact hm.const_mul _
  have hb (z : Plane) (s : ℝ) : ‖response L c s z‖ ≤ (2/π)*‖moment L c z‖ := by
    rw [response,norm_mul,norm_neg]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold skew'
    rw [Real.norm_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) pi_pos
    exact le_mul_of_one_le_right pi_pos.le (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))
  have he : (∫ z, response L c 0 z ∂μ) = -(2/π)*(∫ z in K, moment L c z) := by
    simp_rw [hz,integral_const_mul]; rfl
  rw [← he]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (univ_mem : univ ∈ 𝓝 (0:ℝ))
    (F := loss L c) (F' := response L c)
    (.of_forall fun s => (hi s).aestronglyMeasurable) (hi 0) h₀.aestronglyMeasurable
    (.of_forall fun z s _ => hb z s) (hm.norm.const_mul (2/π))
    (.of_forall fun z s _ => response_deriv L c s z)).2

lemma response_gain {K : Set Plane} (hk : IsCompact K) (L : Plane →L[ℝ] ℝ) (c : ℝ)
    (v : FacetSimplex.ThreeVec) :
    HasDerivAt (fun t => ∫ z in K, loss L c (Star.gain v t) z) (-(2/π)*(∫ z in K, moment L c z)) 0 := by
  have hh := response_zero hk L c
  have hz : Star.gain v 0 = 0 := by simp [Star.gain]
  have ht : HasDerivAt (fun s => ∫ z in K, loss L c s z) (-(2/π)*(∫ z in K, moment L c z)) (Star.gain v 0) :=
    hz.symm ▸ hh
  simpa only [Function.comp_def,mul_one] using ht.comp (0:ℝ) (Star.gain_deriv v)

end PachSelection.Orthant.Localization
