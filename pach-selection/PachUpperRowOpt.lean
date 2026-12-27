module

public import PachRate

@[expose] public section

namespace PachSelection

open MeasureTheory Matrix Finset Filter Topology

variable {k : ℕ}

private theorem coeff_support {D : Set (Fin k → ℝ)} (hc : Convex ℝ D)
    {t : Fin k → ℝ} (ht : t ∈ D) (hp : ∀ j, 0 < t j)
    (hm : IsMaxOn (fun v => ∏ j, v j) D t) {u : Fin k → ℝ} (hu : u ∈ D) :
    ∑ j, u j / t j ≤ k := by
  let f (j : Fin k) (r : ℝ) := 1 + r * (u j / t j - 1)
  have hd (j : Fin k) : HasDerivAt (f j) (u j / t j - 1) 0 := by
    simpa [f] using (((hasDerivAt_id' (0 : ℝ)).mul_const (u j / t j - 1)).const_add 1)
  have h := (HasDerivAt.fun_finsetProd (u := univ) (fun j _ => hd j)).tendsto_slope_zero_right
  have hf (j : Fin k) : f j 0 = 1 := by simp [f]
  simp only [hf, prod_const_one, one_smul, zero_add, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  apply sub_nonpos.mp
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr'
  change 0 < r at hr
  change r < 1 at hr'
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le)
  apply sub_nonpos.mpr
  apply le_of_mul_le_mul_right _ (prod_pos (s := univ) fun j _ => hp j)
  rw [one_mul, ← prod_mul_distrib]
  have he (j : Fin k) : f j r * t j = ((1-r) • t + r • u) j := by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hj := (hp j).ne'
    field_simp
    ring
  simp_rw [he]
  exact hm (hc ht hu (sub_nonneg.mpr hr'.le) hr.le (sub_add_cancel _ _))

/-- A positive-volume compact convex subset of the nonnegative orthant admits
an enclosing coordinate simplex supported at a positive product maximizer. -/
theorem coeff_max_support {D : Set (Fin k → ℝ)} (hD : IsCompact D) (hc : Convex ℝ D)
    (hn : ∀ u ∈ D, ∀ j, 0 ≤ u j) (hv : 0 < volume.real D) :
    ∃ t ∈ D, (∀ j, 0 < t j) ∧ ∀ u ∈ D, ∑ j, u j / t j ≤ k := by
  have hpos : ∃ v ∈ D, ∀ j, 0 < v j := by
    by_contra! h
    have hsub : D ⊆ ⋃ j : Fin k, {v : Fin k → ℝ | v j = 0} := by
      intro v hv'
      obtain ⟨j, hj⟩ := h v hv'
      exact Set.mem_iUnion.mpr ⟨j, le_antisymm hj (hn v hv' j)⟩
    have hzero : volume D = 0 := measure_mono_null hsub
      (measure_iUnion_null fun j =>
        Measure.pi_hyperplane (α := fun _ : Fin k => ℝ) (fun _ => volume) j 0)
    simp [Measure.real, hzero] at hv
  obtain ⟨v, hv', hp⟩ := hpos
  obtain ⟨t, ht, hm⟩ := hD.exists_isMaxOn ⟨v, hv'⟩
    (f := fun u => ∏ j, u j) (by fun_prop)
  have hprod : 0 < ∏ j, t j := lt_of_lt_of_le (prod_pos fun j _ => hp j) (hm hv')
  have ht' (j) : 0 < t j := (hn t ht j).lt_of_ne fun he =>
    hprod.ne' (prod_eq_zero (mem_univ j) he.symm)
  exact ⟨t, ht, ht', fun _ hu => coeff_support hc ht ht' hm hu⟩

end PachSelection
