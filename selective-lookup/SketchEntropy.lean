module

public import Mathlib

/-!
# Entropy and sharpness

The inequalities of the paragraph "Entropy and sharpness" after Theorem 7.
Here `p` is a probability vector on a finite type and `0 < K₀ < 1`.

* `sum_min_le_rpow_sum`, `sum_min_le_renyiEntropy`: for `0 ≤ s < 1`,
  `∑ min (p w) K₀ ≤ K₀ ^ (1 - s) * ∑_{p w > 0} (p w) ^ s = (K₀ * 2 ^ H_s) ^ (1 - s)`.
* `shannonEntropy_ge`: `H ≥ (∑ min (p w) K₀ - K₀) / (1 - K₀) * log₂ (1 / K₀)`.
* `shannonEntropy_ge_of_corr_le`: the same with `r ≤ ∑ min (p w) K₀` in place of
  the sum.

Entropies are in bits.
-/

@[expose] public section

namespace SelectiveLookup

open Finset

variable {Ω : Type*} [Fintype Ω]

/-- The Rényi entropy of order `s ≠ 1` in bits:
`2 ^ ((1 - s) H_s) = ∑_{p w > 0} (p w) ^ s`. -/
noncomputable def renyiEntropy (p : Ω → ℝ) (s : ℝ) : ℝ :=
  Real.logb 2 (∑ w with 0 < p w, p w ^ s) / (1 - s)

/-- The Shannon entropy in bits, with `0 log 0 = 0`. -/
noncomputable def shannonEntropy (p : Ω → ℝ) : ℝ :=
  ∑ w, -(p w) * Real.logb 2 (p w)

/-- Rényi form without logarithms: sum `p ^ s * K₀ ^ (1 - s)` on the support. -/
theorem sum_min_le_rpow_sum (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) {K₀ s : ℝ} (hK0 : 0 < K₀)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∑ w, min (p w) K₀ ≤ K₀ ^ (1 - s) * ∑ w with 0 < p w, p w ^ s := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs with h
  · have hm : 0 < min (p w) K₀ := lt_min h hK0
    calc min (p w) K₀ = min (p w) K₀ ^ (1 - s) * min (p w) K₀ ^ s := by
          rw [← Real.rpow_add hm]; simp
      _ ≤ K₀ ^ (1 - s) * p w ^ s :=
          mul_le_mul (Real.rpow_le_rpow hm.le (min_le_right _ _) (by linarith))
            (Real.rpow_le_rpow hm.le (min_le_left _ _) hs0) (Real.rpow_nonneg hm.le _)
            (Real.rpow_nonneg hK0.le _)
  · have h0 : p w = 0 := le_antisymm (not_lt.1 h) (hp w)
    simp [h0, hK0.le]

/-- **Rényi form.** `∑ min (p w) K₀ ≤ (K₀ * 2 ^ H_s) ^ (1 - s)` for `0 ≤ s < 1`. -/
theorem sum_min_le_renyiEntropy (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hsum : ∑ w, p w = 1)
    {K₀ s : ℝ} (hK0 : 0 < K₀) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∑ w, min (p w) K₀ ≤ (K₀ * 2 ^ renyiEntropy p s) ^ (1 - s) := by
  obtain ⟨w₀, hw₀⟩ : ∃ w, 0 < p w := by
    by_contra h
    push Not at h
    have : ∑ w, p w = 0 := Finset.sum_eq_zero fun w _ => le_antisymm (h w) (hp w)
    linarith
  have hS : 0 < ∑ w with 0 < p w, p w ^ s :=
    Finset.sum_pos (fun w hw => Real.rpow_pos_of_pos (Finset.mem_filter.1 hw).2 _)
      ⟨w₀, by simp [hw₀]⟩
  have h1s : (1 - s) ≠ 0 := by linarith
  have e : (K₀ * 2 ^ renyiEntropy p s) ^ (1 - s) =
      K₀ ^ (1 - s) * ∑ w with 0 < p w, p w ^ s := by
    rw [Real.mul_rpow hK0.le (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num), renyiEntropy, div_mul_cancel₀ _ h1s,
      Real.rpow_logb (by norm_num) (by norm_num) hS]
  rw [e]
  exact sum_min_le_rpow_sum p hp hK0 hs0 hs1

/-- The pointwise comparison: the chord of `-p log p` on `[K₀, 1]`, and a
direct comparison below `K₀`. -/
theorem negMulLog_ge_chord {p K₀ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK0 : 0 < K₀)
    (hK1 : K₀ < 1) :
    Real.log (1 / K₀) * ((min p K₀ - K₀ * p) / (1 - K₀)) ≤ Real.negMulLog p := by
  have h1 : 0 < 1 - K₀ := by linarith
  have h1' : 1 - K₀ ≠ 0 := h1.ne'
  have hL : Real.log (1 / K₀) = -Real.log K₀ := by rw [one_div, Real.log_inv]
  rw [hL]
  rcases le_total p K₀ with h | h
  · rw [min_eq_left h]
    have e : (p - K₀ * p) / (1 - K₀) = p := by
      rw [div_eq_iff h1']; ring
    rw [e, Real.negMulLog]
    rcases hp0.eq_or_lt with rfl | hpos
    · simp
    · have := Real.log_le_log hpos h
      nlinarith [mul_le_mul_of_nonneg_left this hpos.le]
  · rw [min_eq_right h]
    have hab : (1 - p) / (1 - K₀) + (p - K₀) / (1 - K₀) = 1 := by
      rw [← add_div, div_eq_iff h1']; ring
    have hc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 hK0.le)
      (Set.mem_Ici.2 (zero_le_one' ℝ))
      (div_nonneg (by linarith) h1.le) (div_nonneg (by linarith) h1.le) hab
    have e : ((1 - p) / (1 - K₀)) • K₀ + ((p - K₀) / (1 - K₀)) • (1 : ℝ) = p := by
      simp only [smul_eq_mul, mul_one]
      rw [div_mul_eq_mul_div, ← add_div, div_eq_iff h1']; ring
    rw [e] at hc
    simp only [smul_eq_mul, Real.negMulLog_one, mul_zero, add_zero] at hc
    calc -Real.log K₀ * ((K₀ - K₀ * p) / (1 - K₀))
        = (1 - p) / (1 - K₀) * Real.negMulLog K₀ := by rw [Real.negMulLog]; ring
      _ ≤ _ := hc

/-- **Shannon form.** `H ≥ (∑ min (p w) K₀ - K₀) / (1 - K₀) * log₂ (1 / K₀)`. -/
theorem shannonEntropy_ge (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hsum : ∑ w, p w = 1) {K₀ : ℝ}
    (hK0 : 0 < K₀) (hK1 : K₀ < 1) :
    ((∑ w, min (p w) K₀) - K₀) / (1 - K₀) * Real.logb 2 (1 / K₀) ≤ shannonEntropy p := by
  have hle1 : ∀ w, p w ≤ 1 := fun w =>
    hsum ▸ Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ w)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∑ w, Real.log (1 / K₀) * ((min (p w) K₀ - K₀ * p w) / (1 - K₀)) ≤
      ∑ w, Real.negMulLog (p w) :=
    Finset.sum_le_sum fun w _ => negMulLog_ge_chord (hp w) (hle1 w) hK0 hK1
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    mul_one] at key
  have hH : shannonEntropy p = (∑ w, Real.negMulLog (p w)) / Real.log 2 := by
    unfold shannonEntropy
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.negMulLog, Real.logb]; ring
  rw [hH, Real.logb, le_div_iff₀ hlog2]
  calc ((∑ w, min (p w) K₀) - K₀) / (1 - K₀) * (Real.log (1 / K₀) / Real.log 2) * Real.log 2
      = Real.log (1 / K₀) * (((∑ w, min (p w) K₀) - K₀) / (1 - K₀)) := by
        rw [mul_assoc, div_mul_cancel₀ _ hlog2.ne', mul_comm]
    _ ≤ _ := key

/-- **The consequence for the selected circuit.** If its correlation `r` is at
most `∑ min (p w) K₀`, then `H ≥ (r - K₀) / (1 - K₀) * log₂ (1 / K₀)`. -/
theorem shannonEntropy_ge_of_corr_le (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hsum : ∑ w, p w = 1)
    {K₀ r : ℝ} (hK0 : 0 < K₀) (hK1 : K₀ < 1) (hr : r ≤ ∑ w, min (p w) K₀) :
    (r - K₀) / (1 - K₀) * Real.logb 2 (1 / K₀) ≤ shannonEntropy p := by
  have h1 : 0 < 1 - K₀ := by linarith
  have hlb : 0 ≤ Real.logb 2 (1 / K₀) :=
    Real.logb_nonneg one_lt_two ((one_le_div hK0).2 hK1.le)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hlb) (shannonEntropy_ge p hp hsum hK0 hK1)
  exact div_le_div_of_nonneg_right (by linarith) h1.le

/-- The Rényi consequence for the selected circuit. -/
theorem corr_le_renyiEntropy (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hsum : ∑ w, p w = 1)
    {K₀ r s : ℝ} (hK0 : 0 < K₀) (hs0 : 0 ≤ s) (hs1 : s < 1) (hr : r ≤ ∑ w, min (p w) K₀) :
    r ≤ (K₀ * 2 ^ renyiEntropy p s) ^ (1 - s) :=
  hr.trans (sum_min_le_renyiEntropy p hp hsum hK0 hs0 hs1)

end SelectiveLookup

end

#print axioms SelectiveLookup.sum_min_le_rpow_sum
#print axioms SelectiveLookup.sum_min_le_renyiEntropy
#print axioms SelectiveLookup.shannonEntropy_ge
#print axioms SelectiveLookup.shannonEntropy_ge_of_corr_le
#print axioms SelectiveLookup.corr_le_renyiEntropy
