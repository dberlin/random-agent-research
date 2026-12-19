module
public import IntervalLaws
public import PairTriples
public import FiniteToReal

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

private def tailPay (a b : ℝ) (s d R : ℝ≥0) (f : PairTrace → ℝ≥0∞) (z : WindowSample) :=
  (clear a b d).indicator (fun y => ENNReal.ofReal
    (normalBand (gap a b d y * (√(s:ℝ) / √(R:ℝ)))) * f y.2) z

private lemma measurable_tailPay (a b : ℝ) (s d R : ℝ≥0) {f : PairTrace → ℝ≥0∞} (hf : Measurable f) :
    Measurable (tailPay a b s d R f) := by
  have hn : Measurable normalBand :=
    (show Monotone normalBand from fun _ _ h => measureReal_mono fun _ hz => le_trans hz h).measurable
  exact ((hn.comp ((measurable_gap a b d).mul_const _)).ennreal_ofReal.mul (hf.comp measurable_snd)).indicator
    (measurableSet_clear _ _ _)

private lemma late_integral {a b : ℝ} (hab : a^2+b^2=1) (x : ℝ) (s d R : ℝ≥0) (hr : 0 < R)
    (f : PairTrace → ℝ≥0∞) (u v : PairTrace) :
    (∫⁻ w, (tripleEvent a b x s d R).indicator (fun z => f z.2.1) (u,v,w) ∂wiener.prod wiener) =
      if ceiling 1 (combine a b u) ≤ x then tailPay a b s d R f (x - combine a b u 1,v) else 0 := by
  let z : WindowSample := (x - combine a b u 1,v)
  let h := √(s:ℝ)*gap a b d z
  let A := {w | ceiling R (combine a b w) ≤ h}
  have hm : MeasurableSet A := measurableSet_le ((measurable_ceiling R).comp
    (measurable_combine a b)) measurable_const
  by_cases hu : ceiling 1 (combine a b u) ≤ x
  swap
  · simp [tripleEvent,Set.indicator,hu]
  by_cases hv : z ∈ clear a b d
  swap
  · simp [tripleEvent,Set.indicator,hu,tailPay,show (x-combine a b u 1,v) ∉ clear a b d from hv]
  rw [ite_eq_left hu,tailPay,Set.indicator_of_mem hv]
  have he (w : PairTrace) : (tripleEvent a b x s d R).indicator (fun t => f t.2.1) (u,v,w) =
      A.indicator (fun _ => f v) w := by
    simp [Set.indicator,tripleEvent,hu,A,h,z,show (x-combine a b u 1,v) ∈ clear a b d from hv]
  simp_rw [he]
  rw [lintegral_indicator hm,setLIntegral_const, mul_comm,late_mass hab hr]
  simp only [h,z,← mul_div_assoc,mul_comm (√(s:ℝ))]

/-- After integration over the past and future, the middle window has the
killed heat kernel at its entrance and a normal band at its endpoint. -/
private lemma triple_integral {a b : ℝ} (hab : a^2+b^2=1) {x : ℝ} (hx : 0 < x)
    (s d R : ℝ≥0) (hr : 0 < R) (f : PairTrace → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in tripleEvent a b x s d R, f z.2.1 ∂(pairRef 1).prod ((pairRef d).prod (wiener.prod wiener))) =
      ∫⁻ z, ENNReal.ofReal (dirichletHalfLineKernel 1 x z.1) * tailPay a b s d R f z ∂windowBase d := by
  let G := (tripleEvent a b x s d R).indicator (fun z => f z.2.1)
  have hm : Measurable G := (hf.comp measurable_snd.fst).indicator (measurableSet_tripleEvent _ _ _ _ _ _)
  let g := fun y => ∫⁻ v, tailPay a b s d R f (y,v) ∂pairRef d
  have hg : Measurable g := (measurable_tailPay a b s d R hf).lintegral_prod_right'
  rw [← lintegral_indicator (measurableSet_tripleEvent _ _ _ _ _ _), lintegral_prod G hm.aemeasurable]
  trans ∫⁻ u in {u | ceiling 1 (combine a b u) ≤ x}, g (x - combine a b u 1) ∂pairRef 1
  · rw [← lintegral_indicator (measurableSet_le ((measurable_ceiling 1).comp
      (measurable_combine a b)) (measurable_const (a := x)) : MeasurableSet {u | ceiling 1 (combine a b u) ≤ x})]
    apply lintegral_congr
    intro u
    rw [lintegral_prod (fun y => G (u,y)) (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    simp only [G,late_integral hab x s d R hr f]
    by_cases hu : ceiling 1 (combine a b u) ≤ x <;> simp [Set.indicator,hu,g]
  · have hk : Measurable (fun z : WindowSample => ENNReal.ofReal (dirichletHalfLineKernel 1 x z.1)) := by
      simp only [dirichletHalfLineKernel_def, heatKernel1D_of_pos (by norm_num : (0:ℝ)<1)]
      fun_prop
    rw [entrance_law hab hx g hg,windowBase, lintegral_prod
      (fun z : WindowSample => ENNReal.ofReal (dirichletHalfLineKernel 1 x z.1) * tailPay a b s d R f z)
      (hk.mul (measurable_tailPay a b s d R hf)).aemeasurable]
    apply lintegral_congr
    intro y
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

/-- Conditional distribution of the rescaled middle increments. The early
constraint is integrated jointly with its endpoint; the late constraint is
a fresh Brownian maximum at the remaining headroom. -/
theorem observed_weight {a b σ : ℝ} (hab : a^2+b^2=1) {n : ℕ} {s d : ℝ≥0}
    (hs : 0 < s) (ht : s+s*d < n) (hx : 0 < logLength n ^ 2 / σ / √(s:ℝ))
    (hp : 0 < (WP.prod WP).real (survivor a b σ n)) :
    let x := logLength n ^ 2 / σ / √(s:ℝ)
    let v := √(s:ℝ) / √((n:ℝ) - ((s:ℝ) + (s:ℝ)*(d:ℝ)))
    let q := finiteWeight a b d x v ((WP.prod WP).real (survivor a b σ n))
    Integrable q (windowBase d) ∧ (∫ z, q z ∂windowBase d) = 1 ∧
      ∀ f : Trace × Trace → ℝ, Measurable f → (∃ C, ∀ z, |f z| ≤ C) →
        observedMean a b σ n s d f = ∫ z, q z * f z.2 ∂windowBase d := by
  intro x v q
  let R := (n:ℝ≥0) - (s+s*d)
  have hr : 0 < R := tsub_pos_of_lt ht
  have he : (R:ℝ) = (n:ℝ) - ((s:ℝ)+(s:ℝ)*(d:ℝ)) := by
    unfold R
    rw [NNReal.coe_sub ht.le]
    simp
  apply real_observation (v := v) hx hp
  intro f hf
  have hpres := pairs_preserving hs d
  have hm := measurableSet_tripleEvent a b x s d R
  have hpre : pairs s d ⁻¹' tripleEvent a b x s d R = survivor a b σ n := by
    rw [triple_preimage a b hs d R (logLength n ^ 2 / σ),show s+s*d+R = n from add_tsub_cancel_of_le ht.le]
    rfl
  have hlaw := triple_integral hab hx s d R hr f hf
  have hm' : Measurable (fun z : PairTrace × PairTrace × PairTrace => f z.2.1) :=
    hf.comp measurable_snd.fst
  rw [← lintegral_indicator hm, ← hpres.map_eq, lintegral_map (hm'.indicator hm) hpres.measurable] at hlaw
  rw [← lintegral_indicator (show MeasurableSet (survivor a b σ n) from measurableSet_pathEvent _ _ _ _)]
  refine Eq.trans ?_ (hlaw.trans ?_)
  · apply lintegral_congr
    intro z
    simp only [Set.indicator,← hpre,Set.mem_preimage]
    rfl
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    have hy : ∀ᵐ z ∂windowBase d, z.1 ∈ Set.Ioi (0:ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hy] with z hz
    rw [← mul_assoc,← ENNReal.ofReal_mul hp.le,finiteWeight,tailPay]
    by_cases hc : z ∈ clear a b d
    · rw [Set.indicator_of_mem hc,Set.indicator_of_mem hc,mul_div_cancel₀ _ hp.ne',
        ENNReal.ofReal_mul (dirichletHalfLineKernel_nonneg 1 hx.le (le_of_lt hz)),mul_assoc,he]
    · simp [hc]

end
end CriticalOverlap
