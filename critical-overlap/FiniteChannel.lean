module
public import MaskChannel
public import BarrierLimit

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped Topology Classical

variable (s : CriticalSource)

private lemma chance_atom (ha : 1/2 < s.a) (n : ℕ) (h : ℝ) (m : Mask n) :
    chance ((s.inputWalk ha).scores n) (s.maskGrid ha n h)
      (fun i => -s.maskWalk.z (decide (i ∈ m)) / s.maskWalk.sigma) = s.peakChance n h m := by
  let u := fun i : Fin n => -s.maskWalk.z (decide (i ∈ m)) / s.maskWalk.sigma
  have hm : MeasurableSet {v | (u,v) ∈ s.maskGrid ha n h} :=
    (measurableSet_jointGrid _ _ _ _).preimage (measurable_const.prodMk measurable_id)
  rw [chance, Walk.scores, (s.inputWalk ha).scoreLaw_pi, ← integral_indicator_one hm,
    Walk.integral_atoms _ (fun x => prod_nonneg fun _ _ => (s.inputWalk ha).nonneg (x _)),
    peakChance, prob]
  refine sum_congr rfl fun x _ => ?_
  have he : (u, fun i => -(s.inputWalk ha).z (x i) / (s.inputWalk ha).sigma) ∈
      s.maskGrid ha n h ↔ peak (s.law n) m x ≤ h := by
    rw [← s.above_iff]
    refine forall_congr' fun j => ?_
    have hz (i : Fin n) : s.walk.z (letters n m x i) =
        s.maskWalk.z (decide (i ∈ m)) + (s.inputWalk ha).z (x i) := by
      simp only [walk, letters, maskWalk, inputWalk]; ring
    simp only [prefixSum, u, ← sum_div, sum_neg_distrib, mul_div_cancel₀ _ s.maskWalk.sigma_pos.ne',
      mul_div_cancel₀ _ (s.inputWalk ha).sigma_pos.ne', hz, sum_add_distrib, ← neg_add]
    exact neg_le_iff_add_nonneg
  simp only [Set.indicator, Set.mem_ofPred_eq, he, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rfl

private lemma integral_chance (ha : 1/2 < s.a) (n : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    (∫ u, f (chance ((s.inputWalk ha).scores n) (s.maskGrid ha n h) u) ∂s.maskWalk.scores n) =
      ∑ m, s.mask n m * f (s.peakChance n h m) := by
  let e : Mask n ≃ Bits n := {
    toFun := fun m i => decide (i ∈ m)
    invFun := fun y => univ.filter fun i => y i
    left_inv := by intro m; ext; simp
    right_inv := by intro y; funext i; simp }
  rw [Walk.scores, s.maskWalk.scoreLaw_pi,
    Walk.integral_atoms _ (fun x => prod_nonneg fun _ _ => s.maskWalk.nonneg (x _)),
    ← Equiv.sum_comp e]
  refine sum_congr rfl fun m _ => ?_
  exact congrArg (fun q => s.mask n m * f q) (s.chance_atom ha n h m)

theorem joint_survival (ha : 1/2 < s.a) (n : ℕ) (h : ℝ) :
    ((s.maskWalk.scores n).prod ((s.inputWalk ha).scores n)).real (s.maskGrid ha n h) =
      s.walk.survive n h := by
  have hm : MeasurableSet (s.maskGrid ha n h) := measurableSet_jointGrid _ _ _ _
  rw [Measure.real, Measure.prod_apply hm, ← integral_toReal
    (measurable_measure_prodMk_left hm).aemeasurable (Filter.Eventually.of_forall fun _ =>
      measure_lt_top _ _)]
  exact (s.integral_chance ha n h id).trans (s.peak_survival n h)

theorem exact_channel (ha : 1/2 < s.a) (n : ℕ) :
    channelCost (s.maskWalk.scores n) ((s.inputWalk ha).scores n)
      (s.maskGrid ha n (logLength n ^ 2)) = s.walk.survive n (logLength n ^ 2) * s.largeCost n := by
  let A := logLength n ^ 2
  have hs : survivalMass (s.mask n) (s.peakChance n A) = s.walk.survive n A := s.peak_survival n A
  have hp : 0 < s.walk.survive n A := by
    obtain ⟨c,_,hc,_,hl⟩ := s.walk.survival_order
    apply lt_of_lt_of_le _ (s.walk.survive_prefix_le le_rfl (sq_nonneg (logLength n)))
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [Walk.survive, Walk.avg, Walk.alive, Walk.above]
    · exact pos_of_mul_pos_left (hc.trans_le (hl n hn).1) (sqrt_nonneg _)
  rw [channelCost, s.integral_chance ha n A cost, largeCost, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [cost, largeTilt, tiltedMask, hs, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hp.ne']

end
end CriticalOverlap.CriticalSource
