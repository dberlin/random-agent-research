module

public import ExactLower
public import JointExponent
public import PrimaryTheorem
public import CommonProbe
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
namespace SliceCore.Block.Joint
open Filter TwoList TwoList.AuxPencil.Stair

/-- The bound in Theorem 15, with the factor two of the squared estimate
and the denominator of `(3/2)^n` cleared. -/
theorem upper_growth (n : ℕ) (hn : 2 ≤ n) : 2^n * (twicePower n + 3) ≤ 4 * 3^n := by
  let m := (n-2)/2
  have h : 8^m ≤ 9^m := Nat.pow_le_pow_left (by decide) _
  rcases (show n = 2*m+2 ∨ n = 2*m+3 by unfold m; omega) with he|he
  · rw [he, (power_parities m).1, pow_add, pow_add (3:ℕ), pow_mul, pow_mul (3:ℕ)]
    rw [show (2^2)^m * 2^2 * (7 * 2^m) = 28 * 8^m by
      rw [show (8:ℕ) = 2^2 * 2 by decide, mul_pow]; ring]
    change 28 * 8^m ≤ 4 * (9^m * 9)
    omega
  · rw [he, (power_parities m).2, pow_add, pow_add (3:ℕ), pow_mul, pow_mul (3:ℕ)]
    rw [show (2^2)^m * 2^3 * (10 * 2^m) = 80 * 8^m by
      rw [show (8:ℕ) = 2^2 * 2 by decide, mul_pow]; ring]
    change 80 * 8^m ≤ 4 * (9^m * 27)
    omega

/-- Even the one-list exponents eventually exceed any fixed polynomial
majorant in the order, in both parities. -/
theorem list_superpolynomial (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ u : ℕ, u ≤ 1 →
      C * (2*(m:ℝ)+3+u)^k < (power m u : ℝ) / 2 := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)
  have pos : 0 < 1 / (C * 6^k) := by positivity
  filter_upwards [lim.eventually (gt_mem_nhds pos), eventually_ge_atTop 1] with m hm hm1
  intro u hu
  change (m:ℝ)^k / 2^m < 1 / (C * 6^k) at hm
  have small := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hm
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have u1 : (u:ℝ) ≤ 1 := by exact_mod_cast hu
  have lo : 2 * 2^m ≤ power m u := by
    have h := Nat.mul_le_mul_right (2^m) (show 6 ≤ 6 + 3*u by omega)
    have h' : 0 < (2:ℕ)^m := by positivity
    unfold power
    omega
  calc
    _ ≤ C * (6 * (m:ℝ))^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le
    _ < (2:ℝ)^m := by rw [mul_pow]; linarith
    _ ≤ _ := by
      have : (2:ℝ) * 2^m ≤ power m u := by exact_mod_cast lo
      linarith

/-- Theorems 14 and 16: the two-list obstruction and the actual simultaneous
side budget use the same doubled exponent. -/
theorem sharp_small_orders (n r : ℕ) (h : (n = 4 ∧ r = 11) ∨ (n = 5 ∧ r = 17)) :
    (∀ s q : ℕ, 0 < q → (s * cost q n)^2 ≤ (s * n.factorial)^2 * (8 * (n^n)^2 * q)^r) ∧
    twicePower n = r ∧ (∃ K q₀ : ℕ, 0 < K ∧ ∀ q ≥ q₀, ∀ s : ℕ, 0 < s → Forcing n q s K) := by
  have hn : 3 ≤ n := by omega
  have eq : twicePower n = r := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  exact ⟨fun s q hq => eq ▸ family_cost_square s q n hq (by omega),eq,extension_lower n hn⟩

#check upper_growth
#print axioms upper_growth
#check list_superpolynomial
#print axioms list_superpolynomial
#check sharp_small_orders
#print axioms sharp_small_orders
end SliceCore.Block.Joint
