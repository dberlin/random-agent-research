module
public import MaskChannel

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped Topology Classical symmDiff

private lemma weighted_log_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hy.le
  rw [← log_div hy.ne' hx.ne']
  calc
    _ ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    _ = y - x := by rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one]

private lemma cost_diff_ordered {x y l : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hl : 0 ≤ l) : |cost x - cost y| ≤ (1+l) * |x-y| + 2 * exp (-l) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp [le_of_lt (exp_pos (-l))]
  have hpos := hx.trans_lt hxy
  have hd := sub_pos.mpr hxy
  have hsmall : x * log x ≤ x * log y := by
    rcases hx.eq_or_lt with rfl | hx
    · simp
    exact mul_le_mul_of_nonneg_left (log_le_log hx hxy.le) hx.le
  have ht := weighted_log_le hd.le (exp_pos (-l))
  rw [log_exp] at ht
  have hlog := mul_le_mul_of_nonneg_left (log_le_log hd (sub_le_self y hx)) hd.le
  have hlower := mul_nonpos_of_nonneg_of_nonpos hd.le (log_nonpos hpos.le hy)
  rw [abs_sub_comm x y, abs_of_pos hd, abs_le]
  unfold cost
  constructor
  · linarith only [hsmall, ht, hlog, hd, exp_pos (-l)]
  · linarith only [weighted_log_le hx hpos, hlower, mul_nonneg hl hd.le, exp_pos (-l)]

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E F : Set (X × Y)}

private lemma channel_measurable (he : MeasurableSet E) : Measurable (chance ν E) :=
  (measurable_measure_prodMk_left (ν := ν) he).ennreal_toReal

private lemma channel_integrable (he : MeasurableSet E) :
    Integrable (fun x => cost (chance ν E x)) μ := by
  have hm := channel_measurable ν he
  refine (integrable_const (1 : ℝ)).mono' (hm.mul hm.log.neg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hx : 0 ≤ chance ν E x := measureReal_nonneg
  have hx' : chance ν E x ≤ 1 := measureReal_le_one
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cost (chance ν E x) from
    mul_nonneg hx (neg_nonneg.mpr (log_nonpos hx hx')))]
  have ht := weighted_log_le hx zero_lt_one
  rw [log_one] at ht
  unfold cost
  linarith only [ht, hx]

theorem channel_continuity (he : MeasurableSet E) (hf : MeasurableSet F) (l : ℝ) (hl : 0 ≤ l) :
    |channelCost μ ν E - channelCost μ ν F| ≤ (1+l) * (μ.prod ν).real (E ∆ F) + 2 * exp (-l) := by
  have hd := he.symmDiff hf
  have hi : Integrable (chance ν (E ∆ F)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (channel_measurable ν hd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ chance ν (E ∆ F) x from measureReal_nonneg)]
    exact measureReal_le_one
  have hprod : (∫ x, chance ν (E ∆ F) x ∂μ) = (μ.prod ν).real (E ∆ F) := by
    rw [Measure.real, Measure.prod_apply hd]
    exact integral_toReal (measurable_measure_prodMk_left (ν := ν) hd).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)
  have hie := channel_integrable μ ν he
  have hif := channel_integrable μ ν hf
  unfold channelCost
  rw [← integral_sub hie hif]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ x, (1+l) * chance ν (E ∆ F) x + 2 * exp (-l) ∂μ := by
      refine integral_mono (hie.sub hif).abs
        ((hi.const_mul _).add (integrable_const _)) fun x => ?_
      have hsub : |chance ν E x - chance ν F x| ≤ chance ν (E ∆ F) x :=
        abs_measureReal_sub_le_measureReal_symmDiff
          (he.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet
          (hf.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet
      refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hsub
        (by positivity : 0 ≤ 1+l)) _)
      rcases le_total (chance ν E x) (chance ν F x) with h | h
      · exact cost_diff_ordered measureReal_nonneg h measureReal_le_one hl
      · rw [abs_sub_comm, abs_sub_comm (chance ν E x)]
        exact cost_diff_ordered measureReal_nonneg h measureReal_le_one hl
    _ = _ := by
      rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, hprod]
      simp

end
end CriticalOverlap
