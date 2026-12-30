module

public import DenseHCRate

@[expose] public section

namespace DenseHC.Join
open Filter

noncomputable def threshold (ε : ℝ) (n : ℕ) : ℕ := ⌊(1/2 - ε/4) * n⌋₊

/-- The loss in usable order is a constant depending only on ε. The floor
    is kept exact so that the labeled degree vector has the prescribed size. -/
theorem orders {ε : ℝ} (pos : 0 < ε) (small : ε < 1/2) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      (1/2 - ε) * n ≤ (threshold ε n : ℝ) ∧
      ∃ h : ℕ, 8 ≤ h ∧ h + 2 ≤ threshold ε n ∧ h + 2 * threshold ε n - 1 = n ∧
        n ≤ D * ((h-2)/3) := by
  obtain ⟨D, hD⟩ := exists_nat_gt (24 / ε)
  have hd : 24 < (D : ℝ) * ε := (div_lt_iff₀ pos).mp hD
  have dpos : 0 < (D : ℝ) := lt_trans (by positivity) hD
  refine ⟨D, Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast dpos.ne'), ?_⟩
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop 48] with n hn big
  have dn : (D : ℝ) ≤ n := by exact_mod_cast hn
  have large : (48 : ℝ) ≤ n := by exact_mod_cast big
  have en : 24 < (n : ℝ) * ε := hd.trans_le (mul_le_mul_of_nonneg_right dn pos.le)
  have upper : (n : ℝ) * ε ≤ n * (1/2 : ℝ) := mul_le_mul_of_nonneg_left small.le (by positivity)
  let t := threshold ε n
  have lo : (1/2 - ε/4) * n < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi : (t : ℝ) ≤ (1/2 - ε/4) * n := Nat.floor_le (by apply mul_nonneg <;> linarith)
  have cap : 2*t ≤ n := by exact_mod_cast (show 2*(t : ℝ) ≤ n by linarith)
  let h := n + 1 - 2*t
  have total : h + 2*t = n + 1 := by unfold h; omega
  have sum : (h : ℝ) + 2*t = n + 1 := by exact_mod_cast total
  refine ⟨show (1/2 - ε) * n ≤ (t : ℝ) by linarith, h, ?_, ?_, by omega, ?_⟩
  · exact_mod_cast (show (8 : ℝ) ≤ h by linarith)
  · exact_mod_cast (show (h : ℝ) + 2 ≤ t by linarith)
  · let r := (h-2)/3
    have hr : h ≤ 3*r + 4 := by unfold r; omega
    have rr : (h : ℝ) ≤ 3*r + 4 := by exact_mod_cast hr
    have er : (n : ℝ) * ε ≤ 12 * r := by linarith
    have goal : (n : ℝ) ≤ D * (r : ℝ) := by
      apply le_of_mul_le_mul_right _ pos
      calc
        (n : ℝ) * ε ≤ 12 * r := er
        _ ≤ (D * ε) * r := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = D * (r : ℝ) * ε := by ring
    exact_mod_cast goal

theorem shrink {n D K w r : ℕ} (hd : 1 ≤ D) (size : n ≤ D*r)
    (fits : D^2 * K * bits w ≤ n^2) : K * bits w ≤ r^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < D^2 by positivity)
  rw [← mul_assoc, ← mul_pow]
  exact fits.trans (Nat.pow_le_pow_left size 2)

end DenseHC.Join
