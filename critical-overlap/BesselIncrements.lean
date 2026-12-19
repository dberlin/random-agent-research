module
public import WindowLaw

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Classical

/-- The BES(3) process on `[1,1+d]` in the Doob-transform construction.
First sample the initial radius with Maxwell density `2*x²*φ(x)`. Given
that radius, tilt the negative Wiener increments by the final-to-initial
radius ratio, killing at zero. The auxiliary coordinate below is the
negative of the increment, so that the barrier is an upper one. -/
def besselWeight (d : ℝ≥0) (z : ℝ × Trace) : ℝ :=
  if ceiling d z.2 ≤ z.1 then 2*z.1*heatKernel1D 1 z.1 * (z.1-z.2 d) else 0

lemma measurable_besselWeight (d : ℝ≥0) : Measurable (besselWeight d) := by
  unfold besselWeight
  apply Measurable.ite (measurableSet_le ((measurable_ceiling d).comp measurable_snd) measurable_fst)
  · simp only [heatKernel1D_of_pos (by norm_num : (0:ℝ)<1)]
    fun_prop
  · exact measurable_const

def besselWindow (d : ℝ≥0) :=
  ((volume.restrict (Set.Ioi (0:ℝ))).prod (reference d)).withDensity
    (fun z => ENNReal.ofReal (besselWeight d z))

def besselIncrements (d : ℝ≥0) := (besselWindow d).map (fun z => -z.2)

/-- Law of the increments of `√ρ J + √(1-ρ) V` over `[1,exp u]`, where
`J` starts from the origin and `V` is an independent Brownian motion. -/
def mixedIncrements (ρ u : ℝ) : Measure Trace :=
  ((besselIncrements (duration u)).prod (reference (duration u))).map (combine (√ρ) (√(1-ρ)))

lemma weighted_preserving {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    (p : X → ℝ) (q : Y → ℝ) (hq : Measurable q) (he : ∀ x, p x = q (f x)) :
    MeasurePreserving f (μ.withDensity fun x => ENNReal.ofReal (p x))
      (ν.withDensity fun y => ENNReal.ofReal (q y)) := by
  refine ⟨hf.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply hf.measurable hs,withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs,← lintegral_indicator hs,← hf.map_eq,
    lintegral_map (hq.ennreal_ofReal.indicator hs) hf.measurable,
    ← lintegral_indicator (hf.measurable hs)]
  exact lintegral_congr fun x => by simp only [Set.indicator,Set.mem_preimage,he]

/-- Rotating the two independent driving paths before killing leaves an
independent second coordinate and precisely the Bessel window in the first. -/
lemma rotated_window {a b : ℝ} {d : ℝ≥0}
    (hr : MeasurePreserving (fun z => (combine a b z, combine (-b) a z))
      ((reference d).prod (reference d)) ((reference d).prod (reference d))) :
    MeasurePreserving (fun z : WindowSample => ((z.1,combine a b z.2),combine (-b) a z.2))
      (radialLaw a b d) ((besselWindow d).prod (reference d)) := by
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  have hp := (measurePreserving_prodAssoc μ (reference d) (reference d)).symm.comp
    ((MeasurePreserving.id μ).prod hr)
  rw [besselWindow,prod_withDensity_left (measurable_besselWeight d).ennreal_ofReal]
  exact weighted_preserving hp _ (fun z => besselWeight d z.1)
    ((measurable_besselWeight d).comp measurable_fst) (fun z => rfl)

end
end CriticalOverlap
