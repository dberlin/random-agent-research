module

public import FaceCutLocalization
public import FacePolarProbability
public import PachPolarSector

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open ApexSection PolarComparison MeasureTheory Set Real
open scoped RealInnerProductSpace Pointwise

abbrev Space := EuclideanSpace ℝ (Fin 3)
variable {z : Space} {e : Frame z} {L : Change 2} {C : Cone 2}

def tip (e : Frame z) (y : Plane) := z+embed e y

lemma tip_norm (e : Frame z) (hz : ‖z‖ = 1) (y : Plane) : ‖tip e y‖ = radius y := by
  have h := plane_norm e hz 1 y
  rw [plane,one_smul,one_pow] at h
  rw [radius,← h,sqrt_sq (norm_nonneg _)]
  rfl

lemma plane_smul (e : Frame z) (t : ℝ) (y : Plane) : plane e t (t • y) = t • tip e y := by
  rw [plane,embed_smul,tip,smul_add]

lemma slice_scaled (h : PolarComparison.Chart C e L) (f : Space → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x : Plane, (C : Set Space).indicator f (plane e t x)) =
      ∫ y in simplex (shape L), t^2*f (t • tip e y) := by
  have hs := h.slice_positive ht
  have he : (fun x : Plane => (C : Set Space).indicator f (plane e t x)) =
      (t • simplex (shape L)).indicator (fun x => f (plane e t x)) := by
    rw [← hs]
    exact funext fun _ => rfl
  have hm : IsCompact (t • simplex (shape L)) :=
    (shape_compact L).image (show Continuous (fun y : Plane => t • y) by fun_prop)
  rw [he,integral_indicator hm.measurableSet]
  have hg := Measure.setIntegral_comp_smul_of_pos volume (fun y => f (plane e t y)) (simplex (shape L)) ht
  simp only [plane_smul,smul_eq_mul,finrank_euclideanSpace_fin] at hg
  rw [integral_const_mul,hg,mul_inv_cancel_left₀ (pow_ne_zero 2 ht.ne')]

lemma cone_slices (h : PolarComparison.Chart C e L) {f : Space → ℝ}
    (hf : Integrable ((C : Set Space).indicator f) volume) :
    (∫ u, (C : Set Space).indicator f u) =
      ∫ t in Ioi (0:ℝ), ∫ y in simplex (shape L), t^2*f (t • tip e y) := by
  let F := (C : Set Space).indicator f
  let p := Function.uncurry (plane e)
  have hp := plane_preserving e h.unit
  have hg : Integrable (F ∘ p) volume := hp.integrable_comp_of_integrable hf
  have h₀ : (∫ x, F x) = ∫ u, F (p u) := by
    have hu := integral_map hp.measurable.aemeasurable
      (show AEStronglyMeasurable F (Measure.map p volume) from hp.map_eq.symm ▸ hf.1)
    rw [hp.map_eq] at hu
    exact hu
  change (∫ x, F x) = _
  rw [h₀,Measure.volume_eq_prod,integral_prod (fun u => F (p u)) hg,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hn] with t ht
  rcases lt_or_gt_of_ne ht with ht'|ht'
  · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from not_lt.mpr ht'.le)]
    have hx (x : Plane) : F (p (t,x)) = 0 := by
      apply indicator_of_notMem
      intro ha
      have hb := h.nonneg _ ha
      change 0 ≤ ⟪z,plane e t x⟫ at hb
      rw [plane_inner e h.unit] at hb
      exact ht'.not_ge hb
    simp only [hx,integral_zero]
  rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht')]
  exact slice_scaled h f ht'

end PachSelection.Orthant.Localization
