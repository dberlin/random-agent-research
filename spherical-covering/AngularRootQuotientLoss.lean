module

public import AngularRootQuotientStream

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.Stream
open Finset
local notation "Q" => Division.quotient (speed 46 6.5)

variable {f : ℕ → ℕ → ℝ} {N : ℕ}

/-- The whole omitted rectangle costs less than the allocated loss even if
one charges every entry at the same bound and ignores geometric decay. -/
private lemma rectangle_loss {g : ℕ → ℕ → ℝ} (hN : N ≤ 2278)
    (h : ∀ k < N, ∀ j, |g (144+k) j| ≤ 1e-14) :
    ∑ a ∈ Ico 145 N, ∑ j ∈ range 1123, |g a j| ≤ 1e-7 := by
  calc
    _ ≤ ∑ _a ∈ Ico 145 N, ∑ _j ∈ range 1123, (1e-14:ℝ) := by
      refine sum_le_sum fun a ha => sum_le_sum fun j _ => ?_
      obtain ⟨hl,hu⟩ := mem_Ico.mp ha
      simpa only [Nat.add_sub_of_le (by omega : 144 ≤ a)] using h (a-144) (by omega) j
    _ = ((N-145:ℕ):ℝ) * (1123 * 1e-14) := by
      rw [sum_const,sum_const,card_range,Nat.card_Ico,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
    _ ≤ 2278 * (1123 * 1e-14) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show N-145 ≤ 2278 by omega)) (by norm_num)
    _ ≤ _ := by norm_num

lemma tail_loss (hp : ∀ i j, 32 ≤ i → f i j = 0)
    (hq : ∀ j, |Q f 144 j| ≤ 1e-17) (hN : N ≤ 2278) :
    ∑ a ∈ Ico 145 N, ∑ j ∈ range 1123, |Q f a j| ≤ 1e-7 := by
  apply rectangle_loss hN
  intro k _ j
  exact (tail_bound hp (by decide) hq k j).trans
    ((mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))).trans
      (by norm_num))

lemma tail_loss₂ (hp : ∀ i j, 32 ≤ i → f i j = 0)
    (hq : ∀ j, |Q f 144 j| ≤ 1e-17) (hqq : ∀ j, |Q (Q f) 144 j| ≤ 1e-17) (hN : N ≤ 2278) :
    ∑ a ∈ Ico 145 N, ∑ j ∈ range 1123, |Q (Q f) a j| ≤ 1e-7 := by
  apply rectangle_loss hN
  intro k hk j
  have hk' : (k:ℝ) ≤ 2278 := by exact_mod_cast hk.le.trans hN
  apply (tail_bound₂ hp (by decide) hq hqq k j).trans
  apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans
  linarith only [hk']

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.Stream
