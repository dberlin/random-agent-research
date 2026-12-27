module

public import Thm10_Layers
public import Thm10_Volume

/-! The largest permitted layer controls the entire permutation budget. -/

@[expose] public section
namespace SelectiveLookup.Feedback
open Finset Real
noncomputable section

theorem parity_pos {m : ℕ} (hm : 0 < m) (B : ℕ) : 0 < parityCount m B := by
  induction B using Nat.twoStepInduction with
  | zero => simp [parityCount]
  | one => exact hm
  | more B ih _ => rw [parityCount]; omega

private theorem increasing {j B m : ℕ} (hj : j ≤ B) (hB : 2 * B ≤ m) :
    m.choose j ≤ m.choose B := by
  induction hj with
  | refl => rfl
  | @step b _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem small_ratio {m d a b : ℕ} (hd : d ≤ m) (h : a ≤ b) :
    m.choose a * d.choose b ≤ m.choose b * d.choose a := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos h)
  calc
    _ = m.choose a * (d.choose b * b.choose a) := by ring
    _ = m.choose a * (d.choose a * (d - a).choose (b - a)) := by rw [Nat.choose_mul h]
    _ ≤ m.choose a * (d.choose a * (m - a).choose (b - a)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
    _ = (m.choose b * b.choose a) * d.choose a := by rw [Nat.choose_mul h]; ring
    _ = _ := by ring

private theorem ratios {m d j B : ℕ} (hd : d ≤ m) (hj : j ≤ B) (hB : 2 * B ≤ m) :
    m.choose j * patchSize d B ≤ m.choose B * patchSize d j := by
  by_cases h : j ≤ d / 2
  · unfold patchSize
    rw [min_eq_left h]
    exact (small_ratio hd (le_min hj h)).trans
      (Nat.mul_le_mul_right _ (increasing (min_le_left _ _) hB))
  · simp only [patchSize, min_eq_right (by omega : d / 2 ≤ j), min_eq_right (by omega : d / 2 ≤ B)]
    exact Nat.mul_le_mul_right _ (increasing hj hB)

private theorem parity_le (d B : ℕ) : parityCount d B ≤ (B + 1) * patchSize d B := by
  have hl (j : ℕ) (h : j ≤ B) : d.choose j ≤ patchSize d B := by
    unfold patchSize
    rcases le_total B (d / 2) with hb | hb
    · rw [min_eq_left hb]
      exact increasing h (by omega)
    · rw [min_eq_right hb]
      exact Nat.choose_le_middle _ _
  suffices ∀ j ≤ B, parityCount d j ≤ (j + 1) * patchSize d B from this B le_rfl
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
    intro hj
    simpa [parityCount] using hl 0 hj
  | one =>
    intro hj
    have h := hl 1 hj
    rw [Nat.choose_one_right] at h
    rw [parityCount]
    omega
  | more j ih _ =>
    intro hj
    have hi := ih (by omega)
    rw [parityCount, Nat.add_mul (j + 2) 1, Nat.add_mul j 2, one_mul]
    rw [Nat.add_mul j 1, one_mul] at hi
    have := hl (j + 2) hj
    omega

private theorem top_le (m B : ℕ) : m.choose B ≤ parityCount m B := by
  cases B with
  | zero => simp [parityCount]
  | succ B =>
    cases B with
    | zero => simp [parityCount]
    | succ B => rw [parityCount]; exact Nat.le_add_left _ _

private theorem layer_le {m d B j : ℕ} (hd0 : 0 < d) (hd : d ≤ m) (hB : 2 * B ≤ m)
    (hj : j ≤ B) : (layerBudget m d j : ℝ) ≤
      (B + 1 : ℝ) * (2 + B * log m) * ((parityCount m B : ℝ) / parityCount d B) := by
  have hv : 0 < (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ m)
  have hk : 0 < (patchSize d j : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : min j (d / 2) ≤ d)
  have hp : 0 < (parityCount d B : ℝ) := by exact_mod_cast parity_pos hd0 B
  have hratio : (m.choose j : ℝ) / patchSize d j ≤
      (B + 1 : ℝ) * ((parityCount m B : ℝ) / parityCount d B) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hk hp]
    norm_cast
    have hpB : 0 < patchSize d B := Nat.choose_pos (by omega : min B (d / 2) ≤ d)
    apply Nat.le_of_mul_le_mul_right _ hpB
    calc
      _ = (m.choose j * patchSize d B) * parityCount d B := by ring
      _ ≤ (m.choose B * patchSize d j) * ((B + 1) * patchSize d B) :=
        Nat.mul_le_mul (ratios hd hj hB) (parity_le d B)
      _ ≤ (parityCount m B * patchSize d j) * ((B + 1) * patchSize d B) := by
        gcongr
        exact top_le m B
      _ = _ := by ring
  have hlog : log (m.choose j) ≤ B * log m := by
    have h : (m.choose j : ℝ) ≤ (m : ℝ) ^ B := by
      exact_mod_cast (Nat.choose_le_pow m j).trans (Nat.pow_le_pow_right (by omega : 0 < m) hj)
    simpa only [Real.log_pow] using Real.log_le_log hv h
  have hlog0 : 0 ≤ log (m.choose j) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ m.choose j from Nat.choose_pos (by omega)))
  have hge : (1 : ℝ) ≤ (m.choose j : ℝ) / patchSize d j := by
    rw [one_le_div hk]
    exact_mod_cast (Nat.choose_le_choose (min j (d / 2)) hd).trans
      (increasing (min_le_left _ _) (by omega : 2 * j ≤ m))
  unfold layerBudget budget
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  calc
    _ ≤ (m.choose j : ℝ) / patchSize d j * (2 + B * log m) := by
      nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (m.choose j : ℝ) / patchSize d j)]
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right hratio (by linarith : 0 ≤ 2 + B * log m)
      linarith

theorem total_budget {m d B : ℕ} (hd0 : 0 < d) (hd : d ≤ m) (hB : 2 * B ≤ m) :
    ((∑ j : Fin (B + 1), layerBudget m d j : ℕ) : ℝ) ≤
      (B + 1 : ℝ) ^ 2 * (2 + B * log m) * ((parityCount m B : ℝ) / parityCount d B) := by
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum (s := univ) fun j : Fin (B + 1) => fun _ =>
    layer_le hd0 hd hB (Nat.le_of_lt_succ j.isLt))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact le_of_eq (by ring)

end
end SelectiveLookup.Feedback
