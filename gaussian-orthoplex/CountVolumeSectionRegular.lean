module

public import CountVolumeSectionPrekopa
public import CountFacetSection

@[expose] public section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

theorem volumeSection_measurable (u : I → E) (R : ℝ) (i : I) :
    Measurable (volumeSection u R i) := by
  have hg : Measurable (fun z : ℝ × E => slicePoint (u i) z.2 z.1) := by
    unfold slicePoint
    fun_prop
  have hs : MeasurableSet {z : ℝ × E | ⟪u i, z.2⟫ ∈ Icc (0 : ℝ) 1} :=
    measurableSet_Icc.preimage (measurable_const.inner measurable_snd)
  have hb : MeasurableSet {z : ℝ × E | ‖slicePoint (u i) z.2 z.1‖ ≤ R} :=
    measurableSet_le hg.norm measurable_const
  exact (measurable_measure_prodMk_left (ν := (volume : Measure E))
    (hs.inter (hb.inter ((measurable_others u (fun _ => 1) i).preimage hg)))).ennreal_toReal

private theorem volumeSection_abs_le {u : I → E} (hu : ∀ j, ‖u j‖ = 1)
    {R s : ℝ} {i : I} {v : E} (hv : v ∈ volumeSectionSet u R i s) : |s| ≤ R := by
  have h := abs_real_inner_le_norm (u i) (slicePoint (u i) v s)
  rw [slicePoint_projection (hu i), hu, one_mul] at h
  exact h.trans hv.2.1

theorem volumeSection_support {u : I → E} (hu : ∀ j, ‖u j‖ = 1) (R : ℝ) (i : I) :
    ∃ M : ℝ, ∀ s : ℝ, M < |s| → volumeSection u R i s = 0 := by
  refine ⟨R, fun s hs => ?_⟩
  have e : volumeSectionSet u R i s = ∅ :=
    eq_empty_of_forall_notMem fun _ hv => hs.not_ge (volumeSection_abs_le hu hv)
  rw [volumeSection, e, measureReal_empty]

theorem volumeSection_bounded {u : I → E} (hu : ∀ j, ‖u j‖ = 1) (R : ℝ) (i : I) :
    ∃ C : ℝ, ∀ s : ℝ, volumeSection u R i s ≤ C := by
  refine ⟨volume.real (closedBall (0 : E) (R + (1 + R))), fun s =>
    measureReal_mono ?_ (isCompact_closedBall _ _).measure_lt_top.ne⟩
  intro x hx
  rw [mem_closedBall_zero_iff]
  have he : x = slicePoint (u i) x s + (⟪u i, x⟫ - s) • u i := by
    unfold slicePoint
    module
  have h : ‖(⟪u i, x⟫ - s) • u i‖ ≤ 1 + R := by
    rw [norm_smul, hu, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1.1]
    exact add_le_add hx.1.2 (volumeSection_abs_le hu hx)
  exact (congrArg norm he).trans_le ((norm_add_le _ _).trans (add_le_add hx.2.1 h))

private theorem point_strict {u : I → E} (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective u)
    {i j : I} (hji : j ≠ i) {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 1) : ⟪u j, s • u i⟫ < 1 := by
  rw [real_inner_smul_right]
  rcases le_or_gt s 0 with h | h
  · have ht := mul_le_mul_of_nonpos_left (neg_one_le_real_inner_of_norm_eq_one (hu j) (hu i)) h
    linarith only [ht, hs.1]
  have hj : ⟪u j, u i⟫ < 1 := lt_of_le_of_ne (real_inner_le_one_of_norm_eq_one (hu j) (hu i))
    (fun he => hji (hinj ((inner_eq_one_iff_of_norm_eq_one (hu j) (hu i)).mp he)))
  exact (mul_lt_of_lt_one_right h hj).trans_le hs.2

theorem volumeSection_pos {u : I → E} (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective u)
    {R : ℝ} (hR : 1 < R) (i : I) (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 1) :
    0 < volumeSection u R i s := by
  let z := (1 / 2 : ℝ) • u i
  have hz : ⟪u i, z⟫ = 1 / 2 := by
    unfold z
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have he : slicePoint (u i) z s = s • u i := by
    rw [slicePoint, hz, show z = (1 / 2 : ℝ) • u i from rfl, sub_self, zero_add]
  have hc : Continuous (fun x => slicePoint (u i) x s) := by unfold slicePoint; fun_prop
  have h₁ : IsOpen {x | ⟪u i, x⟫ ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (continuous_const.inner continuous_id)
  have h₂ : IsOpen {x | ‖slicePoint (u i) x s‖ < R} := isOpen_lt hc.norm continuous_const
  have h₃ : IsOpen {x | ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x s⟫ < 1} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_const.inner hc) continuous_const
  apply ENNReal.toReal_pos _ (volumeSectionSet_compact u hu R i s).measure_lt_top.ne
  refine (((h₁.inter (h₂.inter h₃)).measure_pos volume ⟨z, ?_, ?_, ?_⟩).trans_le
    (measure_mono ?_)).ne'
  · change ⟪u i, z⟫ ∈ Ioo (0 : ℝ) 1
    rw [hz]
    norm_num
  · change ‖slicePoint (u i) z s‖ < R
    rw [he, norm_smul, hu, mul_one, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨hs.1.le, hs.2⟩).trans_lt hR
  · intro j hji
    rw [he]
    exact point_strict hu hinj hji hs
  · exact fun _ hx => ⟨Ioo_subset_Icc_self hx.1, hx.2.1.le, fun j hji => (hx.2.2 j hji).le⟩

end GaussianOrthoplex.Count
