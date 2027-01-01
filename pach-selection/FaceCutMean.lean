module

public import FaceCutBridge

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Spherical Orthant Finset MeasureTheory Set

/-- CDF form of the same cut. `success` is the standard Gaussian CDF and
the mass on the right is not normalized by the cone probability. -/
def GaussianTripleMean (ι : Type) [DecidableEq ι] : Prop :=
  ∀ (I : Finset ι) (r : ι → ThreeVec), I.card = 3 →
    (∀ i ∈ I, r i ⬝ᵥ r i = 1) →
    (∀ z : ι → ℝ, ∃ x : ThreeVec, ∀ i ∈ I, r i ⬝ᵥ x = z i) →
    ∀ v : ThreeVec, v ⬝ᵥ v = 1 → 0 ≤ v ⬝ᵥ cutCentroid I r → ∀ u : ℝ, 0 ≤ u →
    4/9*chance I r ≤ ∫ x, success (u*(v ⬝ᵥ x))*mask I r x ∂iid (Fin 3)

lemma cut_fubini {ι : Type} (I : Finset ι) (r : ι → ThreeVec) (v : ThreeVec) (u : ℝ) :
    (∫ t, ∫ x, (if u*(v ⬝ᵥ x) < t then (1:ℝ) else 0)*mask I r x ∂iid (Fin 3) ∂standard) =
      chance I r - ∫ x, success (u*(v ⬝ᵥ x))*mask I r x ∂iid (Fin 3) := by
  let μ := iid (Fin 3)
  let : IsProbabilityMeasure μ := by unfold μ iid; infer_instance
  let f (t : ℝ) (x : ThreeVec) := (if u*(v ⬝ᵥ x) < t then (1:ℝ) else 0)*mask I r x
  have hf : Measurable (Function.uncurry f) := by
    have h : MeasurableSet {y : ℝ × ThreeVec | u*(v ⬝ᵥ y.2) < y.1} :=
      measurableSet_lt (by unfold dotProduct; fun_prop) measurable_fst
    exact (Measurable.ite h measurable_const measurable_const).mul ((mask_measurable I r).comp measurable_snd)
  have hi : Integrable (Function.uncurry f) (standard.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    filter_upwards with y
    change ‖f y.1 y.2‖ ≤ 1
    unfold f
    split
    · rw [one_mul]; exact mask_le I r _
    rw [zero_mul,norm_zero]; exact zero_le_one
  have he (x : ThreeVec) : (∫ t, f t x ∂standard) = mask I r x-success (u*(v ⬝ᵥ x))*mask I r x := by
    have h : (∫ t, if u*(v ⬝ᵥ x) < t then (1:ℝ) else 0 ∂standard) = success (-(u*(v ⬝ᵥ x))) := by
      rw [success,neg_neg,← integral_indicator_one measurableSet_Ioi]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => rfl)
    unfold f
    rw [integral_mul_const,h,success_symm,sub_mul,one_mul]
  have hg : Integrable (fun x => success (u*(v ⬝ᵥ x))*mask I r x) μ := by
    have hm : Measurable (fun x : ThreeVec => success (u*(v ⬝ᵥ x))) :=
      success_mono.measurable.comp (by unfold dotProduct; fun_prop)
    apply (mask_integrable I r).mono (hm.mul (mask_measurable I r)).aestronglyMeasurable
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_pos (success_pos _)]
    have hp := success_pos (-(u*(v ⬝ᵥ x)))
    rw [success_symm] at hp
    exact (sub_pos.mp hp).le
  change (∫ t, ∫ x, f t x ∂μ ∂standard) = _
  rw [integral_integral_swap hi]
  simp only [he]
  rw [integral_sub (mask_integrable I r) hg]
  rfl

theorem cut_of_mean {ι : Type} [DecidableEq ι] (h : GaussianTripleMean ι) : GaussianTripleCut ι := by
  intro I r hI hr hs v hv hz u hu
  rw [cut_fubini]
  linarith only [h I r hI hr hs v hv hz u hu]

end PachSelection.FacetSimplex
