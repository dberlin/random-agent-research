module

public import PachUpperRowBound

/-! The interval case of the common-apex theorem. -/

@[expose] public section

namespace PachSelection

open MeasureTheory Matrix Finset Real ConeRow
open scoped RealInnerProductSpace

private theorem abs_det_interval (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    |(ballAugment x).det| = ‖x (i.succAbove 0) - x i‖ := by
  rw [← edges_det x i, Matrix.det_fin_one, edges, Matrix.of_apply]
  symm
  rw [← Real.norm_eq_abs]
  rw [← Real.sqrt_sq (norm_nonneg (x (i.succAbove 0) - x i)),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

/-- The two centered intervals both have length one. -/
theorem ballConeVolume_interval_center (x : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (hx : (ballAugment x).det ≠ 0) (i : Fin 2) : ballConeVolume x i 0 = 1 := by
  let D := |(ballAugment x).det|
  have hd : 0 < D := abs_pos.mpr hx
  have he : domain x i 0 = {u : Fin 1 → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, u j ≤ D⁻¹} := by
    ext u
    rw [mem_domain, zero_add, liftEdges_apply, Fin.sum_univ_one, norm_smul, ← abs_det_interval]
    change (_ ∧ ‖u 0‖ * D ≤ 1) ↔ _
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_one]
    refine and_congr_right fun h => ?_
    rw [Real.norm_of_nonneg (h 0), ← le_div_iff₀ hd, one_div]
  rw [domain_volume, he, coeff_simplex_volume_scaled 1 _ (by positivity)]
  simpa using mul_inv_cancel₀ hd.ne'

private theorem interval_product (x : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (p : EuclideanSpace ℝ (Fin 1)) (hx : (ballAugment x).det ≠ 0)
    (h0 : 0 < ballConeVolume x 0 p) (h1 : 0 < ballConeVolume x 1 p) :
    ballConeVolume x 0 p * ballConeVolume x 1 p + ‖p‖ ^ 2 ≤ 1 := by
  obtain ⟨a, ha, hza, hva⟩ := ballConeVolume_row (by decide : 0 < 1) x 0 p hx h0
  obtain ⟨b, hb, hzb, hvb⟩ := ballConeVolume_row (by decide : 0 < 1) x 1 p hx h1
  have ha' := ha 1 (by decide)
  have hb' := hb 0 (by decide)
  let u := x 1 - x 0
  have hd : |(ballAugment x).det| = ‖u‖ := abs_det_interval x 0
  have hpa : ‖p + a 1 • u‖ ≤ 1 := by simpa [Fin.sum_univ_two, u] using hza
  have hpb : ‖p - b 0 • u‖ ≤ 1 := by
    rw [sub_eq_add_neg, ← smul_neg, show -u = x 0 - x 1 from neg_sub _ _]
    simpa [Fin.sum_univ_two] using hzb
  have hqa := pow_le_pow_left₀ (norm_nonneg _) hpa 2
  have hqb := pow_le_pow_left₀ (norm_nonneg _) hpb 2
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ha'.le, real_inner_smul_right] at hqa
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hb'.le, real_inner_smul_right] at hqb
  have ea : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have eb : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [ea, eb, prod_singleton, hd, Nat.factorial_one, Nat.cast_one, pow_one, div_one,
    mul_one] at hva hvb
  refine (add_le_add_left (mul_le_mul hva hvb h1.le (h0.le.trans hva)) _).trans ?_
  apply le_of_mul_le_mul_left _ (add_pos ha' hb')
  linear_combination b 0 * hqa + a 1 * hqb

/-- Theorem 10 for `k = 1`, including equality for every nondegenerate interval.
The normalized regular angle is `1/2`. -/
theorem apexProduct_one (x : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (p : EuclideanSpace ℝ (Fin 1)) (hx : (ballAugment x).det ≠ 0) :
    (∏ i, ballConeVolume x i p) ^ (1 / 2 : ℝ) ≤ ballKappa 1 * (1 / 2) ∧
    ((∏ i, ballConeVolume x i p) ^ (1 / 2 : ℝ) = ballKappa 1 * (1 / 2) ↔ p = 0) := by
  have hb : ballKappa 1 = 2 := by
    rw [ballKappa_eq (by decide : 0 < 1), pow_one, Nat.cast_one,
      Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
    field_simp
  rw [hb, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Fin.prod_univ_two, ← Real.sqrt_eq_rpow]
  by_cases hp : p = 0
  · subst p
    simp [ballConeVolume_interval_center x hx]
  have hh : ballConeVolume x 0 p * ballConeVolume x 1 p < 1 := by
    rcases (show 0 ≤ ballConeVolume x 0 p from measureReal_nonneg).eq_or_lt with h | h0
    · rw [← h, zero_mul]; norm_num
    rcases (show 0 ≤ ballConeVolume x 1 p from measureReal_nonneg).eq_or_lt with h | h1
    · rw [← h, mul_zero]; norm_num
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr hp)))
      (interval_product x p hx h0 h1)
  have h := (Real.sqrt_lt_sqrt (mul_nonneg measureReal_nonneg measureReal_nonneg) hh).trans_eq
    Real.sqrt_one
  exact ⟨h.le, iff_of_false h.ne hp⟩

end PachSelection
