module
public import LogBlock
import PaperLib.Probability.BrownianMotion.StrongMarkov

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology Classical

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Disintegrate the endpoint increment at the first passage time. -/
private lemma hit_increment_law {X : ℝ≥0 → Ω → ℝ} (hw : IsPreBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous (X · ω)) (h0 : ∀ ω, X 0 ω = 0)
    {x : ℝ} (hx : 0 < x) (T : ℝ≥0) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω in {ω | x ≤ processRunningMax X T ω}, g (X T ω - x) ∂P) =
      ∫⁻ s, (if s ≤ (↑T : WithTop ℝ≥0) then
        ∫⁻ y, g y ∂gaussianReal 0 (T - s.untopD 0) else 0) ∂P.map (levelPassageTime X x) := by
  have := (hw.hasLaw_eval 0).isProbabilityMeasure
  have hf := hw.isFilteredPreBrownianReal_natural fun t => (hm t).stronglyMeasurable
  let τ := levelPassageTime X x
  have hτ := isStoppingTime_levelPassageTime hf.adapted hc x
  have ht : Measurable τ := hτ.measurable'
  have hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
    have hlt : ∀ᵐ ω ∂P, τ ω < ⊤ :=
      (mem_ae_iff_prob_eq_one (measurableSet_lt ht measurable_const)).mpr <| by
        simpa [τ, driftedBrownian_zero_one] using
          hf.prob_levelPassageTime_driftedBrownian_lt_top hc h0 (le_rfl : (0 : ℝ) ≤ 0) hx
    exact hlt.mono fun _ h => h.ne
  let Y : Ω → Trace := fun ω => ⟨fun t => shiftedBrownian X τ t ω,
    ((hc ω).comp (continuous_id.add continuous_const)).sub continuous_const⟩
  have hY : Measurable Y := ContinuousMap.measurable_iff_eval.mpr fun t =>
    measurable_shiftedBrownian hm hc hτ t
  have hind : IndepFun τ Y P := by
    have hi := hf.indep_shiftedBrownian_stoppedMeasurableSpace hc hτ hfin
    refine indep_of_indep_of_le hi.symm (measurable_iff_comap_le.mp hτ.measurable) ?_
    let : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t => shiftedBrownian X τ t ω) inferInstance
    apply measurable_iff_comap_le.mp
    exact ContinuousMap.measurable_iff_eval.mpr fun t =>
      (comap_measurable (fun ω t => shiftedBrownian X τ t ω)).eval (a := t)
  have hB := hf.isPreBrownianReal_shiftedBrownian (Eventually.of_forall hc) hτ hfin
  let F : WithTop ℝ≥0 × Trace → ℝ≥0∞ := fun z =>
    if z.1 ≤ (↑T : WithTop ℝ≥0) then g (z.2 (T - z.1.untopD 0)) else 0
  have hF : Measurable F := by
    have he : Continuous (fun z : Trace × ℝ≥0 => z.1 z.2) := by fun_prop
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (hg.comp (he.measurable.comp (measurable_snd.prodMk
        (measurable_const.sub (measurable_fst.untopD 0))))) measurable_const
  calc
    _ = ∫⁻ ω, F (τ ω, Y ω) ∂P := by
      rw [← lintegral_indicator (measurableSet_le measurable_const (measurable_processRunningMax hm hc T))]
      refine lintegral_congr fun ω => ?_
      have hiff : τ ω ≤ (↑T : WithTop ℝ≥0) ↔ x ≤ processRunningMax X T ω :=
        levelPassageTime_le_iff_le_processRunningMax (hc ω) T x
      by_cases h : τ ω ≤ (↑T : WithTop ℝ≥0)
      · have heq : X ((τ ω).untopD 0) ω = x :=
          (levelPassageTime_spec_of_lt_top (hc ω) ((h0 ω).le.trans hx.le)
            (h.trans_lt (WithTop.coe_lt_top _))).1
        have hle : (τ ω).untopD 0 ≤ T := WithTop.coe_le_coe.mp
          ((WithTop.coe_untopD_le _ _).trans h)
        rw [Set.indicator_of_mem (show ω ∈ {ω | x ≤ processRunningMax X T ω} from hiff.mp h)]
        simp only [F, ite_eq_left h, Y, ContinuousMap.coe_mk, shiftedBrownian_apply,
          tsub_add_cancel_of_le hle, heq]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | x ≤ processRunningMax X T ω} from
          mt hiff.mpr h)]
        simp only [F, ite_eq_right h]
    _ = ∫⁻ z, F z ∂(P.map τ).prod (P.map Y) := by
      rw [← hind.map_prod_eq_prod_map_map ht.aemeasurable hY.aemeasurable,
        lintegral_map hF (ht.prodMk hY)]
    _ = _ := by
      rw [lintegral_prod F hF.aemeasurable]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ≤ (↑T : WithTop ℝ≥0)
      · simp only [F, ite_eq_left hs]
        rw [lintegral_map (f := fun y : Trace => g (y (T - s.untopD 0)))
          (hg.comp (continuous_eval_const _).measurable) hY]
        exact (hB.hasLaw_eval _).lintegral_comp hg.aemeasurable
      · simp only [F, ite_eq_right hs, lintegral_zero]

theorem hit_reflection {X : ℝ≥0 → Ω → ℝ} (hw : IsPreBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous (X · ω)) (h0 : ∀ ω, X 0 ω = 0)
    {x : ℝ} (hx : 0 < x) (T : ℝ≥0) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω in {ω | x ≤ processRunningMax X T ω}, g (x - X T ω) ∂P) =
      ∫⁻ ω in {ω | x ≤ processRunningMax X T ω}, g (X T ω - x) ∂P := by
  have h := hit_increment_law hw hm hc h0 hx T (fun y => g (-y)) (hg.comp measurable_neg)
  simp only [neg_sub] at h
  rw [h, hit_increment_law hw hm hc h0 hx T g hg]
  refine lintegral_congr fun s => ?_
  split
  · rw [← lintegral_map hg measurable_neg, gaussianReal_map_neg, neg_zero]
  · rfl

end
end CriticalOverlap
