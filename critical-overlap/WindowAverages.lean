module
public import IncrementEntropy
public import GeometricBlocks

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

/-- Sum the window means on a disjoint packing. Even the block of largest
absolute error stays in the interior, so its error tends to zero. -/
theorem window_average {a b σ u : ℝ} (hu : 0 < u) (hσ : 0 < σ)
    (f : Trace × Trace → ℝ)
    (hc : ∀ s : ℕ → ℝ≥0, interior σ s → Tendsto
      (fun n => observedMean a b σ n (s n) (duration u) f) atTop
      (𝓝 (blockMean a b (duration u) f))) :
    ∃ (k : ℕ → ℕ) (s : ∀ n, Fin (k n) → ℝ≥0),
      (∀ n i, 0 < s n i) ∧
      (∀ n i j, i < j → s n i + s n i * duration u ≤ s n j) ∧
      Tendsto (fun n => (∑ i, observedMean a b σ n (s n i) (duration u) f) / logLength n)
        atTop (𝓝 (blockMean a b (duration u) f / u)) := by
  obtain ⟨k, s, hk, hs, hsep, hw⟩ := geometric_blocks hu σ hσ
  refine ⟨k, s, hs, ?_, ?_⟩
  · intro n i j hij
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, duration_eq hu]
    linarith only [hsep n i j hij]
  let m := blockMean a b (duration u) f
  let M (n : ℕ) (t : ℝ≥0) := observedMean a b σ n t (duration u) f
  have pick (n : ℕ) : ∃ t : ℝ≥0, 0 < t ∧ (0 < k n → ∃ i, t = s n i) ∧
      ∀ i, |M n (s n i) - m| ≤ |M n t - m| := by
    by_cases h : 0 < k n
    · obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
        (fun i => |M n (s n i) - m|) ⟨⟨0, h⟩, Finset.mem_univ _⟩
      exact ⟨s n j, hs n j, fun _ => ⟨j, rfl⟩, fun i => hj i (Finset.mem_univ _)⟩
    · exact ⟨1, one_pos, fun hn => (h hn).elim, fun i => (h (Nat.zero_le i.val |>.trans_lt i.isLt)).elim⟩
  choose t ht hmem hmax using pick
  have hkpos : ∀ᶠ n in atTop, 0 < k n := by
    filter_upwards [(logLength_tendsto.num (by positivity) hk).eventually_gt_atTop 0] with n hn
    exact_mod_cast hn
  have hint : interior σ t := by
    refine ⟨ht, Metric.tendsto_nhds.mpr ?_, Metric.tendsto_nhds.mpr ?_⟩
    · intro ε hε
      filter_upwards [hkpos, hw ε hε] with n hn hw'
      obtain ⟨i, hi⟩ := hmem n hn
      rw [hi, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact (hw' i).1
    · intro ε hε
      filter_upwards [hkpos, hw ε hε, eventually_gt_atTop 0] with n hn hw' hn0
      obtain ⟨i, hi⟩ := hmem n hn
      rw [hi, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
      exact lt_of_le_of_lt (le_mul_of_one_le_right (s n i).coe_nonneg
        (one_le_exp_iff.mpr hu.le)) (hw' i).2
  have he : Tendsto (fun n => |M n (t n) - m|) atTop (𝓝 0) := by
    simpa only [m, sub_self, abs_zero] using ((hc t hint).sub (tendsto_const_nhds (x := m))).abs
  have lo := hk.mul ((tendsto_const_nhds (x := m)).sub he)
  have hi := hk.mul ((tendsto_const_nhds (x := m)).add he)
  rw [sub_zero, one_div, inv_mul_eq_div] at lo
  rw [add_zero, one_div, inv_mul_eq_div] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [logLength_tendsto.eventually_gt_atTop 0] with n hn
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hn.le
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp (hmax n i)).1))
  · filter_upwards [logLength_tendsto.eventually_gt_atTop 0] with n hn
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hn.le
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => sub_le_iff_le_add'.mp (abs_le.mp (hmax n i)).2)

end
end CriticalOverlap
