module

public import VolumeSection

@[expose] public section
open MeasureTheory Set Filter Function
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Exchange a unit normal coordinate with an auxiliary real coordinate, via three shears. -/
theorem volume_slice_swap {v : E} (hv : ‖v‖ = 1) :
    MeasurePreserving (fun z : E × ℝ => (slicePoint v z.1 z.2, ⟪v, z.1⟫))
      (volume.prod volume) (volume.prod volume) := by
  let A (z : E × ℝ) := (z.1, z.2 - ⟪v, z.1⟫)
  let B (z : E × ℝ) := (z.2 • v + z.1, z.2)
  let C (z : E × ℝ) := (z.1, ⟪v, z.1⟫ - z.2)
  have ha : MeasurePreserving A (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun x s => s - ⟪v, x⟫)
      (by unfold uncurry; fun_prop) (Eventually.of_forall fun x => map_sub_right_eq_self volume ⟪v, x⟫)
  have hb : MeasurePreserving B (volume.prod volume) (volume.prod volume) := by
    have h : MeasurePreserving (fun z : ℝ × E => (z.1, z.1 • v + z.2))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product (g := fun s x => s • v + x)
        (by unfold uncurry; fun_prop) (Eventually.of_forall fun s => map_add_left_eq_self volume (s • v))
    exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)
  have hc : MeasurePreserving C (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun x s => ⟪v, x⟫ - s)
      (by unfold uncurry; fun_prop) (Eventually.of_forall fun x =>
        Measure.map_sub_left_eq_self volume ⟪v, x⟫)
  have he : (fun z : E × ℝ => (slicePoint v z.1 z.2, ⟪v, z.1⟫)) = C ∘ B ∘ A := by
    funext z
    apply Prod.ext
    · change slicePoint v z.1 z.2 = (z.2 - ⟪v, z.1⟫) • v + z.1
      rw [slicePoint, sub_smul]
      abel
    · change ⟪v, z.1⟫ = ⟪v, (z.2 - ⟪v, z.1⟫) • v + z.1⟫ - (z.2 - ⟪v, z.1⟫)
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
      ring
  rw [he]
  exact hc.comp (hb.comp ha)

noncomputable def slabIntegrand (v : E) (f : E → ℝ) (z : E × ℝ) : ℝ :=
  f (slicePoint v z.1 z.2) * (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) ⟪v, z.1⟫

theorem slab_integrable_and_integral {v : E} (hv : ‖v‖ = 1) {f : E → ℝ} (hf : Integrable f volume) :
    Integrable (slabIntegrand v f) (volume.prod volume) ∧
    (∫ z, slabIntegrand v f z ∂volume.prod volume) = ∫ x, f x := by
  let h := (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))
  have hh : Integrable h volume := integrable_indicator_iff measurableSet_Icc |>.mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have ht := volume_slice_swap hv
  have hi := hf.mul_prod hh
  refine ⟨ht.integrable_comp_of_integrable hi, ?_⟩
  have he := integral_map ht.measurable.aemeasurable
    (show AEStronglyMeasurable (fun z : E × ℝ => f z.1 * h z.2)
      ((volume.prod volume).map (fun z : E × ℝ => (slicePoint v z.1 z.2, ⟪v,z.1⟫))) by
        rw [ht.map_eq]; exact hi.aestronglyMeasurable)
  rw [ht.map_eq, integral_prod_mul] at he
  have hh1 : (∫ s, h s) = 1 := by
    unfold h
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, mul_one]
  rw [hh1, mul_one] at he
  exact he.symm

theorem volume_slice_integral {v : E} (hv : ‖v‖ = 1) {f : E → ℝ} (hf : Integrable f volume) :
    (∫ x, f x) = ∫ s : ℝ, ∫ y : E, slabIntegrand v f (y, s) := by
  obtain ⟨hi, he⟩ := slab_integrable_and_integral hv hf
  exact he.symm.trans (integral_prod_symm _ hi)

end GaussianOrthoplex
