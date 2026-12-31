module

public import PachRegularOrthant

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Orthant Filter Topology MeasureTheory Finset
variable {ι κ : Type} [Fintype κ]

lemma row_nonzero_ae (v : κ → ℝ) (hv : v ≠ 0) :
    ∀ᵐ x ∂iid κ, v ⬝ᵥ x ≠ 0 := by
  let L : (κ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => v ⬝ᵥ x
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have h : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hz : v ∈ LinearMap.ker L := by rw [h]; exact Submodule.mem_top
    exact hv (dotProduct_self_eq_zero.mp hz)
  rw [iid_eq_density,ae_iff]
  apply withDensity_absolutelyContinuous
  have hyperplane : {x | v ⬝ᵥ x = 0} = (LinearMap.ker L : Set (κ → ℝ)) := by
    ext x
    rfl
  simp only [not_not]
  rw [hyperplane]
  exact Measure.addHaar_submodule volume (LinearMap.ker L) h

/-- No invertibility, independence or positive definiteness of the limit
Gram is needed: the discontinuities lie on finitely many hyperplanes. -/
theorem chance_continuous [Fintype ι] (I : Finset ι) {u : ι → κ → ℝ} (hu : ∀ i, u i ≠ 0) :
    ContinuousAt (chance I) u := by
  have : IsProbabilityMeasure (iid κ) := by unfold iid; infer_instance
  unfold ContinuousAt chance
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun v => (mask_measurable I v).aestronglyMeasurable)
    (Eventually.of_forall fun v => ae_of_all _ (mask_le I v)) (integrable_const _) ?_
  filter_upwards [ae_all_iff.mpr (fun i => row_nonzero_ae (u i) (hu i))] with x hx
  have h (i : ι) : ∀ᶠ v : ι → κ → ℝ in 𝓝 u, (0 < v i ⬝ᵥ x) ↔ 0 < u i ⬝ᵥ x := by
    have hc : Continuous (fun v : ι → κ → ℝ => v i ⬝ᵥ x) := by unfold dotProduct; fun_prop
    rcases (hx i).lt_or_gt with hn|hp
    · filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds hn)] with v hv
      exact iff_of_false (not_lt.mpr (le_of_lt hv)) (not_lt.mpr hn.le)
    · filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hp)] with v hv
      exact iff_of_true hv hp
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_all.mpr h] with v hv
  exact prod_congr rfl fun i _ => by simp only [hv i]

lemma chance_nonneg (I : Finset ι) (u : ι → κ → ℝ) : 0 ≤ chance I u :=
  integral_nonneg fun _ => prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

variable [Fintype ι] [DecidableEq ι]

def deletion (u : ι → κ → ℝ) (i : ι) := chance (univ.erase i) u

lemma deletion_least (u : ι → κ → ℝ) (i : ι) : chance univ u ≤ deletion u i := by
  refine integral_mono (mask_integrable _ u) (mask_integrable _ u) (fun x => ?_)
  unfold mask
  rw [← mul_prod_erase univ _ (mem_univ i)]
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)
    (by split <;> norm_num)

lemma mask_erase (u : ι → κ → ℝ) (i : ι) (x : κ → ℝ) :
    mask (univ.erase i) u x = ∏ j, if j=i then 1 else if 0 < u j ⬝ᵥ x then (1:ℝ) else 0 := by
  rw [← mul_prod_erase univ (fun j => if j=i then 1 else if 0 < u j ⬝ᵥ x then (1:ℝ) else 0)
    (mem_univ i),ite_eq_left rfl,one_mul]
  exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm

end PachSelection.Spherical
