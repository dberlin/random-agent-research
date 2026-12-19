module
public import WienerChannel
public import ChannelMaps

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open MeasureTheory ProbabilityTheory Real PaperLib.Probability.Concentration
open scoped NNReal Topology Classical

theorem gaussianCost_eq (s : CriticalSource) (ha : 1/2 < s.a) (n : ℕ) (h : ℝ) :
    s.gaussianCost ha n h = channelCost WP WP
      (pathGrid (s.maskWalk.sigma / s.walk.sigma) ((s.inputWalk ha).sigma / s.walk.sigma)
        n (h / s.walk.sigma)) := by
  have hp : MeasurePreserving (gridIncrements W n) WP (stdGaussPi n) :=
    ⟨Measurable.of_eval fun i => (measurable_gluedWienerProcess (↑(i.val + 1))).sub
      (measurable_gluedWienerProcess i.val),
      (gridIncrements_law isPreBrownianReal_gluedWienerProcess n).map_eq⟩
  unfold gaussianCost maskGrid
  rw [← channel_map hp hp (measurableSet_jointGrid n _ _ _)]
  congr 1
  ext z
  simp only [Set.mem_preimage, jointGrid, pathGrid, Set.mem_ofPred_eq, Prod.map_fst,
    Prod.map_snd, blend, W, prefixSum_gridIncrements gluedWienerProcess_zero,
    div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right s.walk.sigma_pos]

end
end CriticalOverlap.CriticalSource
