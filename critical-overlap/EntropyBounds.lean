module
public import OrderedEntropy
public import PeakVisits
public import RecordRate

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Real

/-- The one-sided logarithmic correction is bounded below uniformly in the
block length. The opposite inequality uses the conditional record law. -/
theorem entropy_window (s : CriticalSource) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    let correction := peakMean (s.law n) (s.mask n) - bestKL (s.law n) (s.mask n);
    -C ≤ correction ∧ correction ≤ logLength n / 2 + C := by
  obtain ⟨a,ha,hu⟩ := s.peak_visits
  obtain ⟨b,hb⟩ := s.entropy_half_bound
  refine ⟨max a b, ha.trans_le (le_max_left _ _), fun n => ?_⟩
  have hi := (entropy_visits (s.law n) (s.mask n) (s.mask_nonneg n) (s.mask_sum n)).trans
    (add_le_add le_rfl (hu n))
  exact ⟨by linarith only [hi, le_max_left a b],
    (hb n).trans (add_le_add le_rfl (le_max_right a b))⟩

end
end CriticalOverlap.CriticalSource
