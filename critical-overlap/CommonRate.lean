module
public import ZeroSmoothing
public import ZeroHeight
public import SuffixWeights
public import ClippedLimit
public import LocalizedEntropy

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Real Finset Filter
open scoped Classical Topology
variable (s : CriticalSource)

private lemma tilted_height_suffix (n : ℕ) (h : ℝ) :
    let l := logLength n
    let k := (windowTime n).val
    let b := restTime n
    let B := l^2 + k * |log (1-s.a)|
    (∑ m, tiltedMask (s.mask n) (s.peakChance n h) m *
      s.height (windowTime n) (l^2) (windowShift n) l m) =
      s.walk.avg b (fun y => s.stageHeight b B (windowShift n) l y *
        s.walk.continuation n h y) / s.walk.survive n h := by
  have he := s.suffix_weight n h id
  simp only [id_eq] at he
  have hp : survivalMass (s.mask n) (s.peakChance n h) = s.walk.survive n h := s.peak_survival n h
  dsimp only [Walk.continuation]
  rw [← he, Finset.sum_div]
  exact sum_congr rfl fun m _ => by rw [tiltedMask,hp,div_mul_eq_mul_div]

/-- The two conditional mean heights agree on the logarithmic scale because
they test the same suffix statistic against asymptotically equal laws. -/
theorem height_smoothing : Tendsto (fun n => s.zeroHeight n / logLength n -
    s.averageHeight n (windowShift n) / logLength n) atTop (𝓝 0) := by
  let H := fun n => s.stageHeight (restTime n) (logLength n ^ 2 +
    (windowTime n).val * |log (1-s.a)|) (windowShift n) (logLength n)
  have h := s.walk.suffix_smoothing H (fun n _ => clippedHeight_mem _ _ (logLength_nonneg n))
    s.suffix_total
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  have h0 : s.zeroProb n = s.peakChance n 0 := rfl
  symm
  change s.zeroHeight n / logLength n - s.averageHeight n (windowShift n) / logLength n = _
  unfold zeroHeight averageHeight largeTilt
  rw [h0, s.tilted_height_suffix, s.tilted_height_suffix]

/-- The zero-barrier input penalty and the high-barrier input penalty have
the same rate whenever the latter exists. -/
theorem input_of_largeCost (ha : 1/2 ≤ s.a) {γ : ℝ}
    (hq : Tendsto (fun n => s.largeCost n / logLength n) atTop (𝓝 γ)) :
    Tendsto (fun n => s.inputCost n / logLength n) atTop (𝓝 γ) := by
  have h := (s.zeroHeight_error ha).add (s.height_smoothing.add
    (s.height_limit ha hq windowShift (fun _ => rfl)))
  simpa only [sub_add_cancel, zero_add] using h

/-- One rate, for the actual high-barrier mask, determines both optimal
criteria. Neither the survival probability nor the zero-barrier entropy nor
the two adaptive barrier comparisons are assumed. -/
theorem optima_of_largeCost (ha : 1/2 ≤ s.a) {γ : ℝ}
    (hq : Tendsto (fun n => s.largeCost n / logLength n) atTop (𝓝 γ)) :
    Tendsto (fun n => (peakMean (s.law n) (s.mask n) - bestKL (s.law n) (s.mask n)) /
      logLength n) atTop (𝓝 γ) ∧
    Tendsto (fun n : ℕ => √(n:ℝ) / logLength n * bestOverlap (s.law n) (s.mask n))
      atTop (𝓝 (√(2 / π) / s.walk.sigma * γ)) := by
  refine ⟨?_,s.overlap_of_largeCost ha hq⟩
  have hm := (s.input_rate_iff (r := 1/2-γ)).mp (by
    rw [sub_sub_cancel]; exact s.input_of_largeCost ha hq)
  simpa only [sub_sub_cancel] using s.entropy_of_mask_rate ha hm

end
end CriticalOverlap.CriticalSource
