import Bounds

namespace AffineCoverRank.Flats
open Finset

/-- Theorem 3: split off one dyadic band and apply the same bound at twice
    the threshold. Nonnegative loads allow charging a band to all light loads. -/
theorem heavy_count {n : ℕ} (c : Fin n → ℝ) {s D B : ℝ} (hs : 0 < s)
    (hD : 1 ≤ D) (hB : 1 ≤ B) (hc : ∀ j, 0 ≤ c j)
    (light : ∀ E : ℝ, 1 ≤ E → ∑ j ∈ univ.filter (fun j => c j ≤ E / s), c j ≤
      (⌈2 * Real.logb 2 (3 * B * E)⌉₊ : ℝ) + 6) :
    ((univ.filter (fun j => D / s < c j)).card : ℝ) ≤
      s / D * (2 * ((⌈2 * Real.logb 2 (3 * B * D)⌉₊ : ℝ) + 6) + 8) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ j, c j) * s) (by norm_num : (1 : ℝ) < 2)
  have upper : ∀ j, c j * s ≤ 2 ^ k * D := by
    intro j
    exact (mul_le_mul_of_nonneg_right (single_le_sum (fun i _ => hc i) (mem_univ j))
      hs.le).trans (hk.le.trans (le_mul_of_one_le_right (by positivity) hD))
  clear hk
  induction k generalizing D with
  | zero =>
    simp only [pow_zero, one_mul] at upper
    have hempty : univ.filter (fun j => D / s < c j) = ∅ := by
      exact filter_eq_empty_iff.mpr fun j _ => not_lt.mpr ((le_div_iff₀ hs).mpr (upper j))
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  | succ k ih =>
    have h2 : 1 ≤ 2 * D := by linarith
    have tail := ih h2 (fun j => by rw [← mul_assoc, ← pow_succ]; exact upper j)
    let L := fun E : ℝ => (⌈2 * Real.logb 2 (3 * B * E)⌉₊ : ℝ) + 6
    have step : L (2 * D) ≤ L D + 2 := by
      have hceil : ⌈2 * Real.logb 2 (3 * B * (2 * D))⌉₊ ≤
          ⌈2 * Real.logb 2 (3 * B * D)⌉₊ + 2 := by
        apply Nat.ceil_le.mpr
        push_cast
        rw [show 3 * B * (2 * D) = 2 * (3 * B * D) by ring,
          Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
        linarith only [Nat.le_ceil (2 * Real.logb 2 (3 * B * D))]
      unfold L
      have hreal := (Nat.cast_le (α := ℝ)).mpr hceil
      push_cast at hreal
      linarith only [hreal]
    let H := univ.filter (fun j => D / s < c j)
    let A := H.filter (fun j => c j ≤ 2 * D / s)
    have band : (A.card : ℝ) * (D / s) ≤ L (2 * D) := by
      calc
        _ = ∑ _j ∈ A, D / s := by simp
        _ ≤ ∑ j ∈ A, c j := sum_le_sum fun j hj =>
          (mem_filter.mp (mem_filter.mp hj).1).2.le
        _ ≤ _ := (sum_le_sum_of_subset_of_nonneg
          (fun j hj => mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2⟩)
          (fun j _ _ => hc j)).trans (light _ h2)
    have rest : H.filter (fun j => ¬ c j ≤ 2 * D / s) =
        univ.filter (fun j => 2 * D / s < c j) := by
      ext j
      simp only [H, mem_filter, mem_univ, true_and, not_le, and_iff_right_iff_imp]
      exact fun h => lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hs.le) h
    have split := card_filter_add_card_filter_not (s := H) (fun j => c j ≤ 2 * D / s)
    rw [rest] at split
    change (H.card : ℝ) ≤ s / D * (2 * L D + 8)
    rw [← split, Nat.cast_add]
    have hpos : 0 < D := by linarith
    have band' : (A.card : ℝ) ≤ s / D * L (2 * D) := by
      field_simp at band ⊢
      linarith only [band]
    refine (add_le_add band' tail).trans ?_
    change s / D * L (2 * D) + s / (2 * D) * (2 * L (2 * D) + 8) ≤
      s / D * (2 * L D + 8)
    field_simp
    rw [mul_comm D 2]
    linarith only [step]

end AffineCoverRank.Flats
