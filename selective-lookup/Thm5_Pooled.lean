module

public import Thm5_Upper

/-!
# Pooled laws

`theorem5_pooled : Theorem5Pooled`. By the arithmetic-geometric mean
inequality the objective is at most `∑_u p̄(u) z_u ≤ Δ + ∑_u c_u z_u` with
`c_u = min(p̄(u), 1/M)`; Jensen with weights `c_u/(1-Δ)` gives the bound.
-/

@[expose] public section

namespace SelectiveLookup

open Real Finset
open scoped Classical BigOperators

noncomputable section

theorem le_Iinv {z y : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h : Ient z ≤ y) : z ≤ Iinv y :=
  le_csSup ⟨1, fun _ hw => hw.2.1⟩ ⟨hz0, hz1, h⟩

theorem Iinv_spec {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ log 2) :
    0 ≤ Iinv y ∧ Iinv y ≤ 1 ∧ Ient (Iinv y) = y := by
  obtain ⟨z0, hz0, hz0y⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    continuous_Ient.continuousOn (show y ∈ Set.Icc (Ient 0) (Ient 1) by
      rw [Ient_zero, Ient_one]; exact ⟨hy0, hy1⟩)
  have hg : IsGreatest {z | 0 ≤ z ∧ z ≤ 1 ∧ Ient z ≤ y} z0 := by
    refine ⟨⟨hz0.1, hz0.2, hz0y.le⟩, fun w hw => ?_⟩
    by_contra hlt
    have := strictMonoOn_Ient hz0 ⟨hw.1, hw.2.1⟩ (not_le.mp hlt)
    linarith [hw.2.2]
  have e : Iinv y = z0 := hg.csSup_eq
  rw [e]
  exact ⟨hz0.1, hz0.2, hz0y⟩

variable {I A : Type*} [Fintype I] [Fintype A]

theorem pooled_bound [Nonempty I] {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    (hsum : ∀ i, ∑ a, p i a = 1) {D : ℝ} (hD : 0 ≤ D) :
    poolDelta p < 1 ∧ Urate p D ≤ poolDelta p + (1 - poolDelta p) *
      Iinv (min (log 2) (D / ((1 - poolDelta p) * Fintype.card A))) := by
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hA : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hsum i0
    simp at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = Fintype.card I := ⟨_, rfl⟩
  obtain ⟨Mr, hMr⟩ : ∃ Mr : ℝ, Mr = Fintype.card A := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact_mod_cast Fintype.card_pos
  have hM0 : 0 < Mr := by rw [hMr]; exact_mod_cast Fintype.card_pos
  have hpb : ∀ u, pooled p u = (∑ i, p i u) / k := fun u => by rw [hk]; rfl
  have hpb0 : ∀ u, 0 ≤ pooled p u := fun u => by
    rw [hpb]; exact div_nonneg (sum_nonneg fun i _ => hp i u) hk0.le
  have hpbsum : ∑ u, pooled p u = 1 := by
    simp only [hpb]
    rw [← sum_div, sum_comm]
    simp only [hsum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [← hk, div_self hk0.ne']
  let c : A → ℝ := fun u => min (pooled p u) (1 / Mr)
  have hc0 : ∀ u, 0 ≤ c u := fun u => le_min (hpb0 u) (by positivity)
  have hc1 : ∀ u, c u ≤ pooled p u := fun u => min_le_left _ _
  have hc2 : ∀ u, c u ≤ 1 / Mr := fun u => min_le_right _ _
  have habs : ∀ u, |pooled p u - 1 / Mr| = pooled p u + 1 / Mr - 2 * c u := by
    intro u
    rcases le_total (pooled p u) (1 / Mr) with h | h
    · simp only [c, min_eq_left h]
      rw [abs_of_nonpos (by linarith)]
      ring
    · simp only [c, min_eq_right h]
      rw [abs_of_nonneg (by linarith)]
      ring
  have hΔ : poolDelta p = 1 - ∑ u, c u := by
    unfold poolDelta
    rw [← hMr]
    simp only [habs]
    rw [sum_sub_distrib, sum_add_distrib, hpbsum, sum_const, card_univ, nsmul_eq_mul, ← hMr,
      ← mul_sum, mul_one_div_cancel hM0.ne']
    ring
  have hex : ∃ u, 0 < pooled p u := by
    by_contra hcon
    push Not at hcon
    have : ∑ u, pooled p u ≤ 0 := sum_nonpos fun u _ => hcon u
    linarith
  obtain ⟨u0, hu0⟩ := hex
  have hcpos : 0 < ∑ u, c u :=
    sum_pos' (fun u _ => hc0 u) ⟨u0, mem_univ _, lt_min hu0 (by positivity)⟩
  obtain ⟨S1, hS1⟩ : ∃ S1 : ℝ, S1 = 1 - poolDelta p := ⟨_, rfl⟩
  have hS1c : ∑ u, c u = S1 := by rw [hS1, hΔ]; ring
  have hS1pos : 0 < S1 := hS1c ▸ hcpos
  refine ⟨by linarith, ?_⟩
  rw [← hS1, ← hMr]
  obtain ⟨z, hz, hmax⟩ := exists_max p hD
  rw [Urate_eq_of_max hp hz hmax, ← hk]
  have hm0 : ∀ i, 0 ≤ rowMean p z i := rowMean_nonneg hp fun a => (hz.1 a).1
  have hamgm : prodMean p z ^ (1 / k) ≤ ∑ i, 1 / k * rowMean p z i := by
    have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : I => 1 / k)
      (fun i => rowMean p z i) (fun _ _ => by positivity)
      (by rw [sum_const, card_univ, nsmul_eq_mul, ← hk, mul_one_div_cancel hk0.ne'])
      (fun i _ => hm0 i)
    rwa [Real.finsetProd_rpow _ _ (fun i _ => hm0 i)] at h
  have hswap : ∑ i, 1 / k * rowMean p z i = ∑ u, pooled p u * z u := by
    calc ∑ i, 1 / k * rowMean p z i = ∑ i, ∑ a, 1 / k * (p i a * z a) := by
          simp only [rowMean, mul_sum]
      _ = ∑ a, ∑ i, 1 / k * (p i a * z a) := sum_comm
      _ = ∑ a, pooled p a * z a := sum_congr rfl fun a _ => by
          rw [hpb, sum_div, sum_mul]
          exact sum_congr rfl fun i _ => by ring
  have hsplit : ∑ u, pooled p u * z u ≤ poolDelta p + ∑ u, c u * z u := by
    have h1 : ∑ u, pooled p u * z u ≤ ∑ u, ((pooled p u - c u) + c u * z u) :=
      sum_le_sum fun u _ => by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hc1 u)) (sub_nonneg.mpr (hz.1 u).2)]
    rw [sum_add_distrib, sum_sub_distrib, hpbsum] at h1
    rw [hΔ]
    exact h1
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = ∑ u, c u / S1 * z u := ⟨_, rfl⟩
  have hcz : ∑ u, c u * z u = S1 * ζ := by
    rw [hζ, mul_sum]
    exact sum_congr rfl fun u _ => by field_simp
  have hwsum : ∑ u, c u / S1 = 1 := by rw [← sum_div, hS1c, div_self hS1pos.ne']
  have hw0 : ∀ u, 0 ≤ c u / S1 := fun u => div_nonneg (hc0 u) hS1pos.le
  have hζ0 : 0 ≤ ζ := by
    rw [hζ]; exact sum_nonneg fun u _ => mul_nonneg (hw0 u) (hz.1 u).1
  have hζ1 : ζ ≤ 1 := by
    rw [hζ, ← hwsum]
    exact sum_le_sum fun u _ => mul_le_of_le_one_right (hw0 u) (hz.1 u).2
  have hjensen : Ient ζ ≤ ∑ u, c u / S1 * Ient (z u) := by
    have h := convexOn_Ient.map_sum_le (t := univ) (w := fun u => c u / S1) (p := z)
      (fun u _ => hw0 u) hwsum
      (fun u _ => ⟨by linarith [(hz.1 u).1], (hz.1 u).2⟩)
    simp only [smul_eq_mul] at h
    rw [hζ]
    exact h
  have hbudget : ∑ u, c u / S1 * Ient (z u) ≤ D / (S1 * Mr) := by
    have h1 : ∑ u, c u / S1 * Ient (z u) ≤ ∑ u, 1 / (S1 * Mr) * Ient (z u) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (by
        rw [div_le_div_iff₀ hS1pos (by positivity)]
        have := hc2 u
        rw [le_div_iff₀ hM0] at this
        nlinarith) (Ient_nonneg _)
    rw [← mul_sum] at h1
    have h2 : 1 / (S1 * Mr) * ∑ u, Ient (z u) ≤ 1 / (S1 * Mr) * D :=
      mul_le_mul_of_nonneg_left hz.2 (by positivity)
    calc _ ≤ 1 / (S1 * Mr) * D := h1.trans h2
      _ = _ := by ring
  have hle := le_Iinv hζ0 hζ1 (le_min (Ient_le_log_two (by linarith) hζ1)
    (hjensen.trans hbudget))
  calc prodMean p z ^ (1 / k) ≤ poolDelta p + S1 * ζ := by
        rw [← hcz]
        exact hamgm.trans (hswap ▸ hsplit)
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hle hS1pos.le
        linarith

/-- **Pooled laws.** -/
theorem theorem5_pooled : Theorem5Pooled := by
  refine ⟨strictMonoOn_Ient, fun y h0 h1 => Iinv_spec h0 h1, fun k M p D hk hp hsum hD => ?_⟩
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h := pooled_bound hp hsum hD
  rw [Fintype.card_fin] at h
  exact h

end

end SelectiveLookup
