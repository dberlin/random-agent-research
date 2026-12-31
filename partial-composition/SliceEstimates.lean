module

public import GapGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace PartialComposition.Unbounded
open Real

private lemma binary_scale {m : ℕ} (hm : 1 ≤ m) :
    1 + log m ≤ 2 * ((Nat.log 2 m : ℝ) + 1) ∧
    (Nat.log 2 m : ℝ) + 1 ≤ 2 * (1 + log m) := by
  have l : (2:ℝ)^Nat.log 2 m ≤ m := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have u : (m:ℝ) < 2^(Nat.log 2 m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have p := log_le_log (by positivity) l
  have q := log_le_log (show (0:ℝ) < m by exact_mod_cast hm) u.le
  rw [log_pow] at p q
  push_cast at q
  have d : 1/2 ≤ log 2 := by
    have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at z
    linarith
  have z : (0:ℝ) ≤ Nat.log 2 m := by positivity
  have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  constructor
  · linarith only [q,z,mul_le_mul_of_nonneg_left t (add_nonneg z zero_le_one)]
  · linarith only [p,mul_le_mul_of_nonneg_left d z]

/-- Proposition 15 on a single scale. The upper estimate uses the registered
    Chebyshev bound, while the lower estimate uses the legal-error obstruction. -/
theorem slice_gap_estimate {m k : ℕ} (hm : 1 ≤ m) (hk : 16 ≤ k) :
    let d := udeg (blocks fun _ : Fin (2*m-1) => Fin k) (SliceGap m k) (1/3)
    let s := min (k:ℝ) (1 + log m)
    s ≤ 96 * (d:ℝ) ∧ (d:ℝ) ≤ 6 * s := by
  intro d s
  obtain ⟨lo,hi⟩ := binary_scale hm
  have low : min (k:ℝ) ((Nat.log 2 m:ℝ) + 1) ≤ 48 * (d:ℝ) := by
    exact_mod_cast slice_gap_lower hm (by omega : 1 ≤ k)
  have high : (d:ℝ) ≤ k := by exact_mod_cast slice_gap_upper_k m k
  have hd : 24 * m ≤ 13 ^ (Nat.log 2 m + 1 + 2) := by
    rw [pow_add, mul_comm 24]
    exact Nat.mul_le_mul ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le.trans
      (Nat.pow_le_pow_left (by decide) _)) (by decide)
  have top : (d:ℝ) ≤ (Nat.log 2 m:ℝ) + 1 + 2 := by
    exact_mod_cast slice_gap_upper_log m k hk _ hd
  constructor
  · rcases min_choice (k:ℝ) ((Nat.log 2 m:ℝ) + 1) with h|h <;> rw [h] at low
    · exact (min_le_left _ _).trans (by linarith only [low,Nat.cast_nonneg (α:=ℝ) d])
    · exact (min_le_right _ _).trans (by linarith only [lo,low])
  · have pos := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
    change (d:ℝ) ≤ 6 * min (k:ℝ) (1 + log m)
    rcases min_choice (k:ℝ) (1 + log m) with h|h <;> rw [h]
    · linarith only [high,Nat.cast_nonneg (α:=ℝ) k]
    · linarith only [hi,top,pos]

theorem slice_growth_estimate : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
    1 + log m ≤ C * bdeg (slice (2*m-1)) := by
  obtain ⟨C,pos,bound⟩ := slice_bdeg_growth
  refine ⟨2*C,by positivity,fun m hm => ?_⟩
  have h : (Nat.log 2 m : ℝ) + 1 ≤ C * (bdeg (slice (2*m-1)) : ℝ) := by
    exact_mod_cast bound m hm
  rw [mul_assoc]
  exact (binary_scale hm).1.trans (mul_le_mul_of_nonneg_left h (by norm_num))

end PartialComposition.Unbounded
