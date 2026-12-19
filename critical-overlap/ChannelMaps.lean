module
public import MaskChannel

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical

variable {X Y U V : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure U} {τ : Measure V}

theorem channel_map [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] {f : X → U} {g : Y → V}
    (hf : MeasurePreserving f μ ρ) (hg : MeasurePreserving g ν τ)
    {E : Set (U × V)} (he : MeasurableSet E) :
    channelCost μ ν (Prod.map f g ⁻¹' E) = channelCost ρ τ E := by
  have hchance (x : X) : chance ν (Prod.map f g ⁻¹' E) x = chance τ E (f x) := by
    have hs : MeasurableSet (Prod.mk (f x) ⁻¹' E) :=
      he.preimage (measurable_const.prodMk measurable_id)
    exact congrArg ENNReal.toReal (hg.measure_preimage hs.nullMeasurableSet)
  have hm : Measurable (chance τ E) := (measurable_measure_prodMk_left (ν := τ) he).ennreal_toReal
  have hc : Measurable (fun u => cost (chance τ E u)) := hm.mul hm.log.neg
  simp only [channelCost, hchance]
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hc.aestronglyMeasurable]

theorem joint_map [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] {f : X → U} {g : Y → V}
    (hf : MeasurePreserving f μ ρ) (hg : MeasurePreserving g ν τ)
    {E : Set (U × V)} (he : MeasurableSet E) :
    (μ.prod ν).real (Prod.map f g ⁻¹' E) = (ρ.prod τ).real E := by
  exact congrArg ENNReal.toReal ((hf.prod hg).measure_preimage he.nullMeasurableSet)

end
end CriticalOverlap
