module

public import FaceFGProfile

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set Filter Topology MeasureTheory Real

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]

def integralProfile (w : Profile) (f : ℝ → ℝ) := ∫ t in Ioo (0:ℝ) 1, w.val t*f t

lemma profile_bound (w : Profile) (t : ℝ) : ‖w.val t‖ ≤ 2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (w.property.1 t).1]; exact (w.property.1 t).2

lemma continuous_profile_integral {w : X → Profile} (hw : Continuous w)
    {F : X × ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun x => integralProfile (w x) (fun t => F (x,t))) := by
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  obtain ⟨M,hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).bddAbove_image
    hF.norm.continuousOn
  have hi : Integrable (fun _ : ℝ => 2*M) μ :=
    integrableOn_const (measure_ne_top_of_subset Ioo_subset_Icc_self isCompact_Icc.measure_lt_top.ne)
  have hm (x : X) : AEStronglyMeasurable (fun t => (w x).val t*F (x,t)) μ :=
    ((profile_inside (w x)).mul (hF.comp (continuous_const.prodMk continuous_id')).continuousOn).aestronglyMeasurable
      measurableSet_Ioo
  have hb (x : X) : ∀ᵐ t ∂μ, ‖(w x).val t*F (x,t)‖ ≤ 2*M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul]
    exact mul_le_mul (profile_bound _ _) (hM (mem_image_of_mem _
      (show (x,t) ∈ (univ : Set X) ×ˢ Icc (0:ℝ) 1 from ⟨mem_univ _,Ioo_subset_Icc_self ht⟩)))
      (norm_nonneg _) (by norm_num)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  unfold ContinuousAt integralProfile
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2*M)
    (.of_forall hm) (.of_forall hb) hi ?_
  exact .of_forall fun t => (((continuous_apply t).comp (continuous_subtype_val.comp hw)).mul
    (hF.comp (continuous_id'.prodMk continuous_const))).continuousAt

def normalized := {w : Profile | integralProfile w (fun _ => 1) = 1}

lemma compact_normalized : IsCompact normalized := by
  have hc : Continuous (fun w : Profile => integralProfile w (fun _ => 1)) :=
    continuous_profile_integral (F := fun _ => 1) continuous_id' continuous_const
  exact (isClosed_eq hc continuous_const).isCompact

end PachSelection.Orthant.NeedleSelection
