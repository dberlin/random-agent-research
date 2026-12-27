module

public import Mathlib

/-!
# Theorem 6, products: counting lemmas for the union bound

* `sum_pow_weight`: `∑_y z^{|y|} = (1+z)^{|α|}` over `y : α → Bool`.
* `sum_pow_card_powerset`, `card_small_subsets`: subsets of size at most `j`.
* `choose_ge`: `k! binom(d,k) ≥ d^k - binom(k,2) d^(k-1)`.
* `pow_sub_pow_ge`: `d^k - x^k ≥ (d - x) d^(k-1)`.
* `ev_rpow_ge`: `b^e` is eventually above any constant.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6S

open Finset
open scoped Classical

noncomputable section

/-- **Weight generating function.** -/
theorem sum_pow_weight {α : Type*} [Fintype α] [DecidableEq α] (z : ℝ) :
    (∑ y : α → Bool, z ^ (univ.filter fun u => y u = true).card) = (1 + z) ^ Fintype.card α := by
  have h1 : ∀ y : α → Bool, z ^ (univ.filter fun u => y u = true).card =
      ∏ u, (if y u = true then z else 1) := by
    intro y
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  simp only [h1]
  rw [← Fintype.prod_sum (fun (_ : α) (c : Bool) => if c = true then z else 1)]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  rw [prod_const, card_univ, add_comm]

theorem sum_pow_card_powerset {ι : Type*} (X : Finset ι) (z : ℝ) :
    (∑ s ∈ X.powerset, z ^ s.card) = (1 + z) ^ X.card := by
  have := sum_pow_mul_eq_add_pow z 1 X
  simp only [one_pow, mul_one] at this
  rw [this, add_comm]

/-- Subsets of size at most `j`: `#{s} t^j ≤ (1+t)^{|X|}` for `0 < t ≤ 1`. -/
theorem card_small_subsets {ι : Type*} (X : Finset ι) (j : ℕ) (t : ℝ) (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    ((X.powerset.filter fun s => s.card ≤ j).card : ℝ) * t ^ j ≤ (1 + t) ^ X.card := by
  rw [← sum_pow_card_powerset, ← nsmul_eq_mul, ← sum_const]
  calc ∑ _s ∈ X.powerset.filter (fun s => s.card ≤ j), t ^ j
      ≤ ∑ s ∈ X.powerset.filter (fun s => s.card ≤ j), t ^ s.card :=
        sum_le_sum fun s hs => pow_le_pow_of_le_one ht0.le ht1 (mem_filter.mp hs).2
    _ ≤ ∑ s ∈ X.powerset, t ^ s.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

/-- Falling factorial: `n^(k) ≥ n^k - binom(k,2) n^(k-1)`. -/
theorem descFactorial_ge (n k : ℕ) :
    (n : ℝ) ^ k - (k * (k - 1) / 2 : ℝ) * (n : ℝ) ^ (k - 1) ≤ (n.descFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    by_cases hnk : k ≤ n
    · push_cast [Nat.cast_sub hnk]
      have hd : (0 : ℝ) ≤ (n : ℝ) - k := by
        have : (k : ℝ) ≤ n := by exact_mod_cast hnk
        linarith
      have h2 := mul_le_mul_of_nonneg_left ih hd
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel] at h2 ⊢
        push_cast at h2 ⊢
        have e1 : (n : ℝ) ^ (k + 1) = n * n ^ k := by ring
        have e2 : (n : ℝ) ^ (k + 1 + 1) = n * n * n ^ k := by ring
        rw [e2, e1]
        rw [e1] at h2
        have hk : (0 : ℝ) ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) * (k : ℝ) / 2) * n ^ k := by
          positivity
        nlinarith
    · push Not at hnk
      rw [Nat.sub_eq_zero_of_le hnk.le, zero_mul, Nat.cast_zero]
      simp only [Nat.add_sub_cancel]
      have hlt : (n : ℝ) < k := by exact_mod_cast hnk
      have hle : (n : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_of_lt hnk
        nlinarith
      push_cast
      have : (n : ℝ) ^ (k + 1) = n * n ^ k := by ring
      rw [this]
      have hp : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
      nlinarith

/-- `k! binom(n,k) ≥ n^k - binom(k,2) n^(k-1)`. -/
theorem choose_ge (n k : ℕ) :
    ((n : ℝ) ^ k - (k * (k - 1) / 2 : ℝ) * (n : ℝ) ^ (k - 1)) / k.factorial ≤ (n.choose k : ℝ) := by
  have h := descFactorial_ge n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf]
  linarith

/-- `d^k - x^k ≥ (d - x) d^(k-1)` for `0 ≤ x ≤ d`, `k ≥ 1`. -/
theorem pow_sub_pow_ge (d x : ℝ) (hx : 0 ≤ x) (hxd : x ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    (d - x) * d ^ (k - 1) ≤ d ^ k - x ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : x ^ j ≤ d ^ j := pow_le_pow_left₀ hx hxd j
  have e1 : d ^ (j + 1) = d * d ^ j := by ring
  have e2 : x ^ (j + 1) = x * x ^ j := by ring
  rw [e1, e2]
  nlinarith

/-- `b^e` is eventually above any constant. -/
theorem ev_rpow_ge (K e : ℝ) (he : 0 < e) : ∃ N : ℕ, ∀ b ≥ N, K ≤ (b : ℝ) ^ e := by
  refine ⟨⌈|K| ^ (1 / e)⌉₊, fun b hb => ?_⟩
  have h1 : |K| ^ (1 / e) ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast hb)
  have h2 : (|K| ^ (1 / e)) ^ e = |K| := by
    rw [← Real.rpow_mul (abs_nonneg K), one_div_mul_cancel he.ne', Real.rpow_one]
  calc K ≤ |K| := le_abs_self K
    _ = (|K| ^ (1 / e)) ^ e := h2.symm
    _ ≤ (b : ℝ) ^ e := Real.rpow_le_rpow (by positivity) h1 he.le

end

end Thm6S

end SelectiveLookup
