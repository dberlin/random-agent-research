module

public import FaceFGProfileIntegral

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set MeasureTheory Real
variable {w : Profile}

lemma profile_has_pos (hw : w ∈ normalized) : ∃ x ∈ Ioo (0:ℝ) 1, 0 < w.val x := by
  by_contra! h
  have he : integralProfile w (fun _ => 1) = 0 := by
    rw [integralProfile]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [mul_one]
    exact le_antisymm (h x hx) (w.property.1 x).1
  exact zero_ne_one (he.symm.trans hw)

lemma profile_pos (hw : w ∈ normalized) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < w.val t := by
  obtain ⟨x,hx,hp⟩ := profile_has_pos hw
  have he := w.property.2.2
  have h (y u : ℝ) (hy : y ∈ Icc (0:ℝ) 1) (hu : 0 < u) (hu' : u ≤ 1)
      (ht' : u*x+(1-u)*y = t) : 0 < w.val t := by
    have hh := he.2 (Ioo_subset_Icc_self hx) hy hu.le (sub_nonneg.mpr hu') (by ring)
    simp only [smul_eq_mul,ht'] at hh
    exact (add_pos_of_pos_of_nonneg (mul_pos hu hp)
      (mul_nonneg (sub_nonneg.mpr hu') (w.property.1 _).1)).trans_le hh
  rcases le_total t x with h₁|h₁
  · exact h 0 (t/x) (left_mem_Icc.mpr zero_le_one) (div_pos ht.1 hx.1)
      ((div_le_one hx.1).mpr h₁) (by rw [mul_zero,add_zero,div_mul_cancel₀ _ hx.1.ne'])
  have hx' := sub_pos.mpr hx.2
  apply h 1 ((1-t)/(1-x)) (right_mem_Icc.mpr zero_le_one) (div_pos (sub_pos.mpr ht.2) hx')
    ((div_le_one hx').mpr (by linarith only [h₁]))
  field_simp; ring

lemma integralProfile_pos (hw : w ∈ normalized) {g : ℝ → ℝ} (hg : Continuous g)
    (hn : ∀ t, 0 ≤ g t) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hp : 0 < g t) : 0 < integralProfile w g := by
  have hi : IntegrableOn (fun x => w.val x*g x) (Ioo (0:ℝ) 1) volume := by
    have h₁ := hg.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := 1))
    exact (h₁.mono_set Ioo_subset_Icc_self).bdd_mul
      ((profile_inside w).aestronglyMeasurable measurableSet_Ioo) (.of_forall (profile_bound w))
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall (fun x => mul_nonneg (w.property.1 x).1 (hn x))) hi).mpr
  have ho : IsOpen ({x | 0 < g x} ∩ Ioo (0:ℝ) 1) := (isOpen_lt continuous_const hg).inter isOpen_Ioo
  refine (ho.measure_pos volume ⟨t,hp,ht⟩).trans_le (measure_mono ?_)
  intro x hx
  exact ⟨(mul_pos (profile_pos hw hx.2) hx.1).ne',hx.2⟩

end PachSelection.Orthant.NeedleSelection
