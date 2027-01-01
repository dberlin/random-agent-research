module

public import PachConeGame

@[expose] public section
noncomputable section
namespace PachSelection
open MeasureTheory Finset Metric
open scoped ENNReal
variable {k : ℕ} {η : Type} [Fintype η] (x : η → PachPoint k) (P : η → ℝ)
  (hp : ∀ j, 0 < P j) (hs : ∑ j, P j = 1) {ε : ℝ} (hε : 0 < ε)

/-- Each index gets its own open ball, even when some centers coincide. -/
def smoothMeasure (ε : ℝ) : Measure (PachPoint k) := Measure.sum fun j =>
  (ENNReal.ofReal (P j) * (volume (ball (x j) ε))⁻¹) • volume.restrict (ball (x j) ε)

lemma smooth_apply (S : Set (PachPoint k)) : smoothMeasure x P ε S =
    ∑ j, (ENNReal.ofReal (P j) * (volume (ball (x j) ε))⁻¹) * volume (S ∩ ball (x j) ε) := by
  rw [smoothMeasure,Measure.sum_apply_of_countable,tsum_fintype]
  simp only [smul_apply,smul_eq_mul,Measure.restrict_apply' isOpen_ball.measurableSet]

lemma smooth_null (S : Set (PachPoint k)) (h : ∀ j, volume (S ∩ ball (x j) ε) = 0) :
    smoothMeasure x P ε S = 0 := by simp [smooth_apply,h]

include hp hs hε in
lemma smooth_prob : IsProbabilityMeasure (smoothMeasure x P ε) := by
  constructor
  have h (i : η) : (volume (ball (x i) ε))⁻¹ * volume (ball (x i) ε) = 1 :=
    ENNReal.inv_mul_cancel (measure_ball_pos volume (x i) hε).ne' measure_ball_ne_top
  rw [smooth_apply]
  simp only [Set.univ_inter,mul_assoc,h,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (hp j).le),hs,ENNReal.ofReal_one]

def smoothColor : CompactColor k where
  μ := smoothMeasure x P ε
  prob := smooth_prob x P hp hs hε
  ac := fun _ h => smooth_null x P _ fun _ => measure_mono_null Set.inter_subset_left h
  compact := by
    refine ⟨⋃ j, closedBall (x j) ε,isCompact_iUnion (fun i => isCompact_closedBall (x i) ε),?_⟩
    apply smooth_null
    intro i
    have h : (⋃ j, closedBall (x j) ε)ᶜ ∩ ball (x i) ε = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun y hy => hy.1 (Set.mem_iUnion.mpr ⟨i,ball_subset_closedBall hy.2⟩)
    rw [h,measure_empty]

/-- Any mass in `S` is charged only to original indices within `ε` of a
point of `S`. The estimate also holds for arbitrary, nonmeasurable `S`. -/
theorem smooth_capture (S : Set (PachPoint k)) :
    ∃ T : Finset η, (smoothColor x P hp hs hε).μ.real S ≤ ∑ j ∈ T, P j ∧
      ∀ j ∈ T, ∃ y ∈ S, dist y (x j) < ε := by
  classical
  let T := univ.filter fun j => (S ∩ ball (x j) ε).Nonempty
  refine ⟨T,?_,fun j hj => ?_⟩
  · have he : smoothMeasure x P ε S ≤ ENNReal.ofReal (∑ j ∈ T, P j) := by
      rw [smooth_apply,ENNReal.ofReal_sum_of_nonneg (fun j _ => (hp j).le)]
      unfold T
      rw [sum_filter]
      apply sum_le_sum
      intro j _
      split
      · have h : volume (S ∩ ball (x j) ε) ≤ volume (ball (x j) ε) := measure_mono Set.inter_subset_right
        exact (mul_le_mul_right h _).trans_eq (by
          rw [mul_assoc,ENNReal.inv_mul_cancel (measure_ball_pos volume (x j) hε).ne'
            measure_ball_ne_top,mul_one])
      · next h => rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty,mul_zero]
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal (sum_nonneg fun j _ => (hp j).le)] at ht
    exact ht
  · obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hj).2
    exact ⟨y,hy,mem_ball.mp hy'⟩

end PachSelection
