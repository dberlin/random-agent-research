module

public import Mathlib

/-! # Volume of the nonnegative coefficient simplex in product coordinates -/

@[expose] public section

namespace PachSelection

open MeasureTheory Finset Set

private def coeffBody (k : ℕ) (r : ℝ) : Set (Fin k → ℝ) :=
  {u | (∀ j, 0 ≤ u j) ∧ ∑ j, u j ≤ r}

private theorem coeffBody_compact (k : ℕ) (r : ℝ) : IsCompact (coeffBody k r) := by
  have hclosed : IsClosed (coeffBody k r) := by
    have h : IsClosed {u : Fin k → ℝ | ∀ j, 0 ≤ u j} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have hc : Continuous (fun u : Fin k → ℝ => ∑ j, u j) := by fun_prop
    exact h.inter (isClosed_le hc (continuous_const (y := r)))
  apply (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := fun _ => r)).of_isClosed_subset hclosed
  intro u hu
  exact ⟨hu.1, fun j => (single_le_sum (f := u) (fun i _ => hu.1 i) (mem_univ j)).trans hu.2⟩

private theorem coeffBody_cons {k : ℕ} (r x : ℝ) (u : Fin k → ℝ) :
    Fin.cons x u ∈ coeffBody (k+1) r ↔ x ∈ Icc 0 r ∧ u ∈ coeffBody k (r-x) := by
  simp only [coeffBody, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hx, hu⟩, h⟩
    have hn := sum_nonneg (s := univ) (f := u) fun j _ => hu j
    exact ⟨⟨hx, by linarith⟩, hu, by linarith⟩
  · rintro ⟨⟨hx, _⟩, hu, h⟩
    exact ⟨⟨hx, hu⟩, by linarith⟩

/-- Product Lebesgue volume of the simplex of coefficients with sum at most `r`. -/
theorem coeff_simplex_volume_scaled (k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    volume.real {u : Fin k → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, u j ≤ r} =
      r ^ k / (k.factorial : ℝ) := by
  change volume.real (coeffBody k r) = _
  induction k generalizing r with
  | zero =>
    have he : coeffBody 0 r = Set.univ := by ext; simp [coeffBody, hr]
    rw [he, measureReal_def, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
    simp
  | succ k ih =>
    have hc := coeffBody_compact (k+1) r
    have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
    let F := (coeffBody (k+1) r).indicator (1 : (Fin (k+1) → ℝ) → ℝ)
    have hint : Integrable F := (integrable_indicator_iff hc.measurableSet).mpr
      (integrableOn_const hc.measure_lt_top.ne)
    rw [← integral_indicator_one hc.measurableSet, ← mp.integral_comp']
    refine (integral_prod _ ((mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
      hint)).trans ?_
    calc
      _ = ∫ x : ℝ, (Icc 0 r).indicator (fun y => (r-y)^k / (k.factorial : ℝ)) x := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [F, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero]
        by_cases hx : x ∈ Icc 0 r
        · rw [indicator_of_mem hx, ← ih (r-x) (sub_nonneg.mpr hx.2),
            ← integral_indicator_one (coeffBody_compact k (r-x)).measurableSet]
          apply integral_congr_ae
          filter_upwards with u
          classical
          simp only [indicator, cast_eq, Pi.one_apply]
          exact if_congr ((coeffBody_cons r x u).trans (and_iff_right hx)) rfl rfl
        · simp [indicator, coeffBody_cons, hx]
      _ = _ := by
        rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_div,
          intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => t ^ k),
          sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

/-- Unit simplex for the normalized edge coefficients of a tangent cone. -/
theorem coeff_simplex_volume (k : ℕ) :
    volume.real {u : Fin k → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, u j ≤ 1} = 1 / (k.factorial : ℝ) := by
  simpa using coeff_simplex_volume_scaled k 1 zero_le_one

end PachSelection
