module

public import ScalarLogConcave

@[expose] public section

namespace SphericalCovering.AngularLoss

open Filter MeasureTheory Set Topology

noncomputable section

/-- Continuous positive approximations to the indicator of `[a, ∞)`. -/
private def rayTest (a : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-(n * max (a - u) 0))

private theorem rayTest_pl (a : ℝ) (n : ℕ) : PLTest (rayTest a n) := by
  refine ⟨by unfold rayTest; fun_prop, fun _ => Real.exp_pos _, fun u => ?_⟩
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _)))

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

private theorem rayTest_limit (a : ℝ) :
    Tendsto (fun n => ∫ u, rayTest a n u ∂ν) atTop (𝓝 (ν.real (Ici a))) := by
  rw [← integral_indicator_one measurableSet_Ici]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (rayTest_pl a n).cont.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    exact Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_pos ((rayTest_pl a n).pos u)]
      exact (rayTest_pl a n).upper u
  · refine Eventually.of_forall fun u => ?_
    by_cases hu : a ≤ u
    · simp [rayTest, max_eq_right (sub_nonpos.mpr hu), indicator_of_mem (mem_Ici.mpr hu)]
    · rw [indicator_of_notMem (mt mem_Ici.mp hu)]
      have hp : 0 < max (a - u) 0 := (sub_pos.mpr (lt_of_not_ge hu)).trans_le (le_max_left _ _)
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hp)

private theorem closed_ray_logConcave (hl : ScalarLogConcave ν) (a b t : ℝ)
    (ht : 0 < t) (ht' : t < 1) :
    ν.real (Ici a) ^ (1-t) * ν.real (Ici b) ^ t ≤ ν.real (Ici ((1-t)*a + t*b)) := by
  have hs := sub_nonneg.mpr ht'.le
  refine le_of_tendsto_of_tendsto'
    (((rayTest_limit ν a).rpow_const (.inr hs)).mul ((rayTest_limit ν b).rpow_const (.inr ht.le)))
    (rayTest_limit ν _) fun n => hl _ _ _ t ht ht' (rayTest_pl a n) (rayTest_pl b n)
      (rayTest_pl _ n) ?_
  intro u v
  have hm : max ((1-t)*a + t*b - ((1-t)*u + t*v)) 0 ≤
      (1-t)*max (a-u) 0 + t*max (b-v) 0 := by
    apply max_le
    · rw [show (1-t)*a + t*b - ((1-t)*u + t*v) = (1-t)*(a-u) + t*(b-v) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le)
    · exact add_nonneg (mul_nonneg hs (le_max_right _ _)) (mul_nonneg ht.le (le_max_right _ _))
  unfold rayTest
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem closed_ray_product (hl : ScalarLogConcave ν) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ν.real (Ici 0) * ν.real (Ici (x+y)) ≤ ν.real (Ici x) * ν.real (Ici y) := by
  let t := x / (x+y)
  have hp := add_pos hx hy
  have ht : 0 < t := div_pos hx hp
  have ht' : t < 1 := (div_lt_one hp).mpr (lt_add_of_pos_right _ hy)
  have ht₁ := sub_nonneg.mpr ht'.le
  have he : t * (x+y) = x := div_mul_cancel₀ x hp.ne'
  have h₁ := closed_ray_logConcave ν hl 0 (x+y) t ht ht'
  have h₂ := closed_ray_logConcave ν hl (x+y) 0 t ht ht'
  rw [mul_zero, zero_add, he] at h₁
  rw [mul_zero, add_zero, sub_mul, one_mul, he, add_sub_cancel_left] at h₂
  have h := mul_le_mul h₁ h₂ (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
    (Real.rpow_nonneg measureReal_nonneg _)) measureReal_nonneg
  rw [mul_comm (ν.real (Ici (x+y)) ^ (1-t)), mul_mul_mul_comm,
    ← Real.rpow_add_of_nonneg measureReal_nonneg ht₁ ht.le,
    ← Real.rpow_add_of_nonneg measureReal_nonneg ht.le ht₁,
    sub_add_cancel, add_sub_cancel, Real.rpow_one, Real.rpow_one] at h
  exact h

/-- Shift both thresholds strictly to the right before passing to the limit.
The factor at the origin stays closed, even if the law has an atom there. -/
theorem open_ray_product (hl : ScalarLogConcave ν) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ν.real (Ici 0) * ν.real (Ioi (x+y)) ≤ ν.real (Ioi x) * ν.real (Ioi y) := by
  obtain ⟨u, hu, hgt, hlim⟩ := exists_seq_strictAnti_tendsto (x+y)
  have hm : Monotone (fun n => Ici (u n)) := fun _ _ h => Ici_subset_Ici.mpr (hu.antitone h)
  have hlm : Tendsto (fun n => ν.real (Ici (u n))) atTop (𝓝 (ν.real (Ioi (x+y)))) := by
    rw [← iUnion_Ici_eq_Ioi_of_lt_of_tendsto hgt hlim]
    exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp (tendsto_measure_iUnion_atTop hm)
  refine le_of_tendsto' (tendsto_const_nhds.mul hlm) fun n => ?_
  let d := (u n - (x+y)) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr (hgt n))
  have h := closed_ray_product ν hl (add_pos_of_nonneg_of_pos hx hd) (add_pos_of_nonneg_of_pos hy hd)
  rw [show x + d + (y + d) = u n by unfold d; ring] at h
  exact h.trans (mul_le_mul
    (measureReal_mono (Ici_subset_Ioi.mpr (lt_add_of_pos_right _ hd)))
    (measureReal_mono (Ici_subset_Ioi.mpr (lt_add_of_pos_right _ hd)))
    measureReal_nonneg measureReal_nonneg)

/-- The absolute survival function of a symmetric log-concave probability
is submultiplicative on the nonnegative half-line. -/
theorem symmetric_tails (hl : ScalarLogConcave ν) (hs : ν.map (fun x => -x) = ν)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ν.real {z | x+y < |z|} ≤ ν.real {z | x < |z|} * ν.real {z | y < |z|} := by
  have reflect (s : Set ℝ) (hm : MeasurableSet s) : ν.real ((fun z => -z) ⁻¹' s) = ν.real s := by
    rw [Measure.real_def, ← Measure.map_apply measurable_neg hm, hs, Measure.real_def]
  have half : 1 ≤ 2 * ν.real (Ici 0) := by
    have h := measureReal_union_le (μ := ν) (Ici 0) (Iic 0)
    have he := reflect _ (measurableSet_Ici (a := (0 : ℝ)))
    rw [show (fun z : ℝ => -z) ⁻¹' Ici 0 = Iic 0 by ext; simp] at he
    rwa [Ici_union_Iic, probReal_univ, he, ← two_mul] at h
  have tail (a : ℝ) (ha : 0 ≤ a) : ν.real {z | a < |z|} = 2 * ν.real (Ioi a) := by
    have hd : Disjoint (Ioi a) ((fun z => -z) ⁻¹' Ioi a) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      change a < z at hz
      change a < -z at hz'
      linarith
    rw [show {z | a < |z|} = Ioi a ∪ ((fun z => -z) ⁻¹' Ioi a) by
        ext z
        exact lt_abs (a := a) (b := z),
      measureReal_union hd (measurable_neg measurableSet_Ioi), reflect _ measurableSet_Ioi, two_mul]
  rw [tail _ (add_nonneg hx hy), tail x hx, tail y hy]
  linarith only [mul_le_mul_of_nonneg_right half (measureReal_nonneg (μ := ν) (s := Ioi (x+y))),
    open_ray_product ν hl hx hy]

end
end SphericalCovering.AngularLoss
