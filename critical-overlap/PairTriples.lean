module
public import IncrementEntropy
public import TripleIndependence
public import FlowSplit

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

abbrev PairTrace := Trace × Trace
abbrev pairRef (d : ℝ≥0) := (reference d).prod (reference d)

def pairs (s d : ℝ≥0) (z : WienerSample × WienerSample) :=
  (Prod.map (early s) (early s) z, Prod.map (draw s d) (draw s d) z,
    Prod.map (late (s+s*d)) (late (s+s*d)) z)

private lemma pair_shuffle {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have hswap : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) :=
    Measure.measurePreserving_swap
  have hmid := (measurePreserving_prodAssoc μ ν ν).comp
    ((hswap.prod (MeasurePreserving.id ν)).comp (measurePreserving_prodAssoc ν μ ν).symm)
  exact (measurePreserving_prodAssoc μ μ (ν.prod ν)).symm.comp
    (((MeasurePreserving.id μ).prod hmid).comp (measurePreserving_prodAssoc μ ν (μ.prod ν)))

theorem pairs_preserving {s : ℝ≥0} (hs : 0 < s) (d : ℝ≥0) :
    MeasurePreserving (pairs s d) (WP.prod WP)
      ((pairRef 1).prod ((pairRef d).prod (wiener.prod wiener))) := by
  have ht := triple_preserving hs d
  exact ((MeasurePreserving.id (pairRef 1)).prod (pair_shuffle (reference d) wiener)).comp
    ((pair_shuffle (reference 1) ((reference d).prod wiener)).comp (ht.prod ht))

def tripleEvent (a b x : ℝ) (s d R : ℝ≥0) : Set (PairTrace × PairTrace × PairTrace) :=
  {z | ceiling 1 (combine a b z.1) ≤ x ∧
    (x - combine a b z.1 1, z.2.1) ∈ clear a b d ∧
    ceiling R (combine a b z.2.2) ≤ √(s:ℝ) * gap a b d (x - combine a b z.1 1, z.2.1)}

lemma measurableSet_tripleEvent (a b x : ℝ) (s d R : ℝ≥0) :
    MeasurableSet (tripleEvent a b x s d R) := by
  have he : Measurable (fun z : PairTrace × PairTrace × PairTrace => combine a b z.1) :=
    (measurable_combine a b).comp measurable_fst
  have hm : Measurable (fun z : PairTrace × PairTrace × PairTrace =>
      (x - combine a b z.1 1, z.2.1)) :=
    (measurable_const.sub ((ContinuousMap.measurable_eval 1).comp he)).prodMk measurable_snd.fst
  exact (measurableSet_le ((measurable_ceiling 1).comp he) measurable_const).inter
    (((measurableSet_clear a b d).preimage hm).inter
      (measurableSet_le ((measurable_ceiling R).comp ((measurable_combine a b).comp measurable_snd.snd))
        (measurable_const.mul ((measurable_gap a b d).comp hm))))

private lemma ceiling_bound (u : ℝ≥0) (w : Trace) (h : ℝ) :
    ceiling u w ≤ h ↔ ∀ t : ℝ≥0, t ≤ u → w t ≤ h := by
  rw [ceiling, processRunningMax_le_iff w.continuous]
  exact ⟨fun H t ht => H t ⟨bot_le, ht⟩, fun H t ht => H t ht.2⟩

theorem triple_preimage (a b : ℝ) {s : ℝ≥0} (hs : 0 < s) (d R : ℝ≥0) (h : ℝ) :
    pairs s d ⁻¹' tripleEvent a b (h / √(s:ℝ)) s d R = pathEvent a b (s+s*d+R) h := by
  ext z
  have he (t : ℝ≥0) (ht : t ≤ 1) : combine a b (Prod.map (early s) (early s) z) t =
      blend a b (s*t) z / √(s:ℝ) := by
    change a * (W (s * min 1 t) z.1 / √(s:ℝ)) + b * (W (s * min 1 t) z.2 / √(s:ℝ)) = _
    rw [min_eq_right ht, blend, add_div, mul_div_assoc, mul_div_assoc]
  have hl (t : ℝ≥0) : combine a b (Prod.map (late (s+s*d)) (late (s+s*d)) z) t =
      blend a b (s+s*d+t) z - blend a b (s+s*d) z := by
    change a * (W (s+s*d+t) z.1 - W (s+s*d) z.1) + b * (W (s+s*d+t) z.2 - W (s+s*d) z.2) = _
    unfold blend
    ring
  have hsplit := split_event a b s d R hs h z
  dsimp only at hsplit
  rw [hsplit, early_event a b s hs h z]
  simp only [Set.mem_preimage, tripleEvent, Set.mem_ofPred_eq, pairs, ceiling_bound,
    he 1 le_rfl, mul_one, ← sub_div, hl]
  refine and_congr ?_ Iff.rfl
  exact forall_congr' fun t => forall_congr' fun ht => by rw [he t ht]

end
end CriticalOverlap
