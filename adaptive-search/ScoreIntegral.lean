module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Filter Topology

namespace AdaptiveSearch

noncomputable def scoreWeight (t : ℝ) : ℝ := t / (1 + t)^2

noncomputable def densityScore (u t : ℝ) : ℝ := (u - 1) / (t + u)

/-- The improper integral for one density, with the zero density included. -/
theorem scoreIntegral {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun t => scoreWeight t * ((u - 1)^2 / (t + u))) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), scoreWeight t * ((u - 1)^2 / (t + u))) =
      u * Real.log u - u + 1 := by
  let F := fun t : ℝ => (u - 1) / (1 + t) - u * Real.log ((t + u) / (1 + t))
  have hc : ContinuousAt F 0 := by
    have ha : ContinuousAt (fun t : ℝ => (u - 1) / (1 + t)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    rcases hu.eq_or_lt with h | h
    · simpa [F, ← h] using ha
    · exact ha.sub (continuousAt_const.mul (((continuousAt_id.add continuousAt_const).div
        (continuousAt_const.add continuousAt_id) (by norm_num)).log (by simpa using h.ne')))
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F
      (scoreWeight t * ((u - 1)^2 / (t + u))) t := by
    intro t ht
    change 0 < t at ht
    have ht1 : 0 < 1 + t := by positivity
    have htu : 0 < t + u := by positivity
    have hb := (hasDerivAt_id' t).const_add 1
    have ha := (hasDerivAt_const t (u - 1)).div hb ht1.ne'
    have hr := ((hasDerivAt_id' t).add_const u).div hb ht1.ne'
    convert ha.sub ((hr.log (div_pos htu ht1).ne').const_mul u) using 1
    simp only [scoreWeight, Pi.div_apply]
    field_simp
    ring
  have hp : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ scoreWeight t * ((u - 1)^2 / (t + u)) := by
    intro t ht
    change 0 < t at ht
    unfold scoreWeight
    positivity
  have hl : Tendsto F atTop (𝓝 0) := by
    have ha : Tendsto (fun t : ℝ => (u - 1) / (1 + t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have hr : Tendsto (fun t : ℝ => (t + u) / (1 + t)) atTop (𝓝 1) := by
      refine Tendsto.congr' ?_ (show Tendsto (fun t : ℝ => 1 + (u - 1) / (1 + t))
        atTop (𝓝 1) by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ha)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp
      ring
    simpa [F] using ha.sub ((tendsto_const_nhds (x := u)).mul (hr.log one_ne_zero))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc.continuousWithinAt hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc.continuousWithinAt hd hp hl]
  simp [F]
  ring

variable {Y : Type*} [Fintype Y]

/-- Both weighted score formulas for relative entropy on a finite alphabet. -/
theorem weightedScoreDecomposition (Q M : Y → ℝ) (hQ : ∀ y, 0 ≤ Q y) (hM : ∀ y, 0 < M y)
    (sQ : ∑ y, Q y = 1) (sM : ∑ y, M y = 1) :
    let h := fun y => densityScore (Q y / M y)
    let A := fun t => scoreWeight t * ∑ y, (Q y - M y) * h y t
    let J := fun t => scoreWeight t * ∑ y, (Q y + t * M y) * h y t ^ 2
    let D := ∑ y, Q y * Real.log (Q y / M y)
    IntegrableOn A (Ioi 0) ∧ IntegrableOn J (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), A t) = D ∧ (∫ t in Ioi (0 : ℝ), J t) = D := by
  intro h A J D
  let f := fun y => Q y / M y
  have hf (y) : 0 ≤ f y := div_nonneg (hQ y) (hM y).le
  have hm (y) : M y * f y = Q y := mul_div_cancel₀ _ (hM y).ne'
  let B := fun y t => M y * (scoreWeight t * ((f y - 1)^2 / (t + f y)))
  have hi : ∀ y ∈ Finset.univ, Integrable (B y) (volume.restrict (Ioi 0)) :=
    fun y _ => (scoreIntegral (hf y)).1.const_mul (M y)
  have iB : IntegrableOn (fun t => ∑ y, B y t) (Ioi 0) := integrable_finsetSum _ hi
  have eB : (∫ t in Ioi (0 : ℝ), ∑ y, B y t) = D := by
    rw [integral_finsetSum _ hi]
    calc
      _ = ∑ y, (Q y * Real.log (f y) - Q y + M y) := by
        apply Finset.sum_congr rfl
        intro y _
        unfold B
        rw [integral_const_mul, (scoreIntegral (hf y)).2, mul_add, mul_sub, ← mul_assoc, hm,
          mul_one]
      _ = D := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sQ, sM, sub_add_cancel]
  have eA : EqOn (fun t => ∑ y, B y t) A (Ioi 0) := by
    intro t _
    unfold A
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    change B y t = scoreWeight t * ((Q y - M y) * ((f y - 1) / (t + f y)))
    unfold B
    rw [← hm y]
    ring
  have eJ : EqOn A J (Ioi 0) := by
    intro t ht
    change 0 < t at ht
    unfold A J
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    change (Q y - M y) * densityScore (f y) t = (Q y + t * M y) * densityScore (f y) t ^ 2
    rw [← hm y]
    unfold densityScore
    have ht' := add_pos_of_pos_of_nonneg ht (hf y)
    field_simp
    ring
  exact ⟨iB.congr_fun eA measurableSet_Ioi, iB.congr_fun (eA.trans eJ) measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi eA).symm.trans eB,
    (setIntegral_congr_fun measurableSet_Ioi (eA.trans eJ)).symm.trans eB⟩

end AdaptiveSearch
