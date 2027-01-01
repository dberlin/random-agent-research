module

public import CountIntegrability

@[expose] public section
open Set Filter Topology

namespace GaussianOrthoplex.Count

variable {u : ℝ}

theorem one_sub_p_limit :
    Tendsto (fun t => (1 - p t) / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hlow : Tendsto (fun t : ℝ => 1 / (t ^ 2 + 3)) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have hc : Continuous (fun t : ℝ => 1 / (t ^ 2 + 3)) :=
      continuous_const.div₀ (by fun_prop)
        (fun t => (add_pos_of_nonneg_of_pos (sq_nonneg t) (by norm_num : (0 : ℝ) < 3)).ne')
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [le_div_iff₀ (sq_pos_of_pos ht), one_sub_p ht, div_mul_eq_mul_div, one_mul]
    exact (tiltMean_zero_sq_bounds ht).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [div_le_iff₀ (sq_pos_of_pos ht), one_sub_p ht, div_mul_eq_mul_div, one_mul]
    exact (tiltMean_zero_sq_bounds ht).2

private theorem p_limit : Tendsto p (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h := (one_sub_p_limit.mul ht).const_sub 1
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change 0 < t at ht'
  rw [div_mul_cancel₀ _ (sq_pos_of_pos ht').ne', sub_sub_cancel]

theorem w_limit : Tendsto (fun t => w t / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have h := p_limit.mul one_sub_p_limit
  rw [one_mul] at h
  exact h.congr fun t => (mul_div_assoc (p t) (1 - p t) (t ^ 2)).symm

private theorem b_limit_zero (u : ℝ) : Tendsto (b u) (𝓝[>] 0) (𝓝 0) := by
  have hw : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self, mul_zero] using! p_limit.mul (p_limit.const_sub 1)
  have h := ((((hw.const_mul (4 * u)).const_add 1).sqrt).sub_const 1).div_const 2
  simpa only [mul_zero, add_zero, Real.sqrt_one, sub_self, zero_div] using! h

theorem b_limit (hu : -1 < u) :
    Tendsto (fun t => b u t / t ^ 2) (𝓝[>] 0) (𝓝 (u / 3)) := by
  have h := (w_limit.const_mul u).div ((b_limit_zero u).const_add 1) (by norm_num)
  rw [add_zero, div_one, ← mul_div_assoc, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hpos : 0 < 1 + b u t := by linarith only [b_gt_half hu ht]
  change u * (w t / t ^ 2) / (1 + b u t) = b u t / t ^ 2
  have he : (b u t + b u t ^ 2) / (1 + b u t) = b u t :=
    (div_eq_iff hpos.ne').mpr (by ring)
  rw [← mul_div_assoc, ← b_root hu ht, div_right_comm, he]

private theorem J_sqrt_deriv_pos (hu : -1 < u) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x => J u (Real.sqrt x))
      (-(b u (Real.sqrt c) / Real.sqrt c ^ 2) / 2) c := by
  have hs := Real.sqrt_pos.2 hc
  refine ((J_deriv hu hs).comp c (Real.hasDerivAt_sqrt hc.ne')).congr_deriv ?_
  field_simp

theorem J_sqrt_deriv (hu : -1 < u) :
    HasDerivWithinAt (fun c => J u (Real.sqrt c)) (-u / 6) (Ici 0) 0 := by
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    (fun c hc => (J_sqrt_deriv_pos hu hc).differentiableAt.differentiableWithinAt)
    ?_ self_mem_nhdsWithin ?_
  · have h := (J_continuous hu) 0 le_rfl
    exact h.comp_of_eq Real.continuous_sqrt.continuousWithinAt
      (fun x _ => Real.sqrt_nonneg x) Real.sqrt_zero
  · have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (Real.continuous_sqrt.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Real.sqrt_pos.mpr hx
    have h := (((b_limit hu).comp hs).neg).div_const 2
    rw [show -(u / 3) / 2 = -u / 6 by ring] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact (J_sqrt_deriv_pos hu hc).deriv.symm

theorem J_sqrt_two_deriv (hu : -1 < u) :
    HasDerivWithinAt (fun c => J u (Real.sqrt (2 * c))) (-u / 3) (Ici 0) 0 := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).hasDerivWithinAt (s := Ici 0)
  have hm : MapsTo (fun x : ℝ => 2 * x) (Ici 0) (Ici 0) := fun _ hx => mul_nonneg zero_le_two hx
  exact ((J_sqrt_deriv hu).comp_of_eq 0 hd hm (mul_zero _).symm).congr_deriv (by ring)

end GaussianOrthoplex.Count
