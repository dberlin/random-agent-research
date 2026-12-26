module

public import Mathlib

/-! Shell-free weighted overlap in the projective packing argument. -/

public section

namespace PachSelection

open MeasureTheory

variable {ι σ X : Type*} [DecidableEq σ] [PseudoMetricSpace X]
  {rows bad : Finset ι} {sgn : ι → σ} {w : ι → X} {r p : ι → ℝ} {α : ℝ}

/-- Within one sign, the bad balls through any point have total weight strictly
below the threshold. The radius `r` is the half-radius: badness uses `2 * r`.
Rows are indexed, so coincident centers still contribute their separate weights. -/
theorem badCube_overlap_lt (hsub : bad ⊆ rows) (hp : ∀ i ∈ rows, 0 ≤ p i) (hα : 0 < α)
    (hbad : ∀ i ∈ bad, (∑ j ∈ rows with sgn j = sgn i ∧ dist (w j) (w i) < 2 * r i,
      p j) < α) (s : σ) (v : X) :
    (∑ i ∈ bad with sgn i = s ∧ dist v (w i) < r i, p i) < α := by
  let cover := bad.filter fun i => sgn i = s ∧ dist v (w i) < r i
  change (∑ i ∈ cover, p i) < α
  obtain h | h := cover.eq_empty_or_nonempty
  · simpa [h] using hα
  obtain ⟨i, hi, hmax⟩ := cover.exists_max_image r h
  obtain ⟨hib, his, hiv⟩ := Finset.mem_filter.mp hi
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hbad i hib)
  · intro j hj
    obtain ⟨hjb, hjs, hjv⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hsub hjb, hjs.trans his.symm, ?_⟩
    calc
      dist (w j) (w i) ≤ dist v (w j) + dist v (w i) := dist_triangle_left _ _ _
      _ < r i + r i := add_lt_add (hjv.trans_le (hmax j hj)) hiv
      _ = 2 * r i := (two_mul _).symm
  · exact fun j hj _ => hp j (Finset.mem_filter.mp hj).1

/-- The projective specialization: open coordinate cubes with radius `u / (4d)`
and same-sign neighborhoods of radius `u / (2d)`. -/
theorem projectiveCube_overlap_lt {m : ℕ} {z : ι → Fin m → ℝ} {u : ι → ℝ} {d : ℝ}
    (hd : 0 < d) (hu : ∀ i, 0 < u i) (hsub : bad ⊆ rows)
    (hp : ∀ i ∈ rows, 0 ≤ p i) (hα : 0 < α)
    (hbad : ∀ i ∈ bad, (∑ j ∈ rows with sgn j = sgn i ∧
      ∀ k, |z j k - z i k| < u i / (2 * d), p j) < α) (s : σ) (v : Fin m → ℝ) :
    (∑ i ∈ bad with sgn i = s ∧ ∀ k, |v k - z i k| < u i / (4 * d), p i) < α := by
  have coord (a b : Fin m → ℝ) (t : ℝ) (ht : 0 < t) :
      dist a b < t ↔ ∀ k, |a k - b k| < t := by
    simp only [dist_pi_lt_iff ht, Real.dist_eq]
  have hfull (i : ι) : 2 * (u i / (4 * d)) = u i / (2 * d) := by
    field_simp
    ring
  have h := badCube_overlap_lt (w := z) (sgn := sgn) (r := fun i => u i / (4 * d))
    hsub hp hα (by
      intro i hi
      have hcoord (j : ι) := coord (z j) (z i) (u i / (2 * d)) (div_pos (hu i) (by positivity))
      simpa only [hfull, hcoord] using hbad i hi) s v
  have hhalf (i : ι) := coord v (z i) (u i / (4 * d)) (div_pos (hu i) (by positivity))
  simpa only [hhalf] using h

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Integrating the one-sign bound against any finite nonzero measure preserves
strictness. For a probability measure the right-hand side reduces to `α`. -/
theorem badCube_weighted_measure_lt (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    (hsub : bad ⊆ rows) (hp : ∀ i ∈ rows, 0 ≤ p i) (hα : 0 < α)
    (hbad : ∀ i ∈ bad, (∑ j ∈ rows with sgn j = sgn i ∧ dist (w j) (w i) < 2 * r i,
      p j) < α) (s : σ) :
    (∑ i ∈ bad with sgn i = s, p i * μ.real (Metric.ball (w i) (r i))) <
      α * μ.real Set.univ := by
  let S := bad.filter fun i => sgn i = s
  let f (i : ι) := (Metric.ball (w i) (r i)).indicator (fun _ => p i)
  have hf (i : ι) (_ : i ∈ S) : Integrable (f i) μ :=
    (integrable_const _).indicator measurableSet_ball
  have hlt (v : X) : ∑ i ∈ S, f i v < α := by
    simpa only [S, f, Set.indicator, Metric.mem_ball, Finset.sum_filter, ite_and] using
      badCube_overlap_lt hsub hp hα hbad s v
  have hsum := integrable_finsetSum S hf
  have hc : Integrable (fun _ : X => α) μ := integrable_const _
  calc
    _ = ∫ v, ∑ i ∈ S, f i v ∂μ := by
      rw [integral_finsetSum S hf]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold f
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_comm]
    _ < ∫ _ : X, α ∂μ := by
      have hle : (fun v => ∑ i ∈ S, f i v) ≤ (fun _ => α) := fun v => (hlt v).le
      refine (integral_mono hsum hc hle).lt_of_ne fun heq => ?_
      obtain ⟨v, hv⟩ := ((integral_eq_iff_of_ae_le hsum hc
        (Filter.Eventually.of_forall hle)).mp heq).exists
      exact (hlt v).ne hv
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- Both signs together for a probability measure, as a single finite weighted sum. -/
theorem badCube_two_signs_lt (μ : Measure X) [IsProbabilityMeasure μ] {sign : ι → Bool}
    (hsub : bad ⊆ rows) (hp : ∀ i ∈ rows, 0 ≤ p i) (hα : 0 < α)
    (hbad : ∀ i ∈ bad, (∑ j ∈ rows with sign j = sign i ∧ dist (w j) (w i) < 2 * r i,
      p j) < α) :
    (∑ i ∈ bad, p i * μ.real (Metric.ball (w i) (r i))) < 2 * α := by
  have h := badCube_weighted_measure_lt μ hsub hp hα hbad
  rw [← Finset.sum_filter_add_sum_filter_not bad (fun i => sign i = true), two_mul]
  simpa [Measure.real] using add_lt_add (h true) (h false)

end PachSelection
