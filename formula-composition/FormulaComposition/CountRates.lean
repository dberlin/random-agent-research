module

public import FormulaComposition.CountTail
public import FormulaComposition.CountScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Filter Real Finset
open scoped Classical
noncomputable section

variable {k u : ℕ} {a e r : ℝ}

def cap (k u : ℕ) := 2 * k * 2 ^ u

theorem linear_info (C : ℝ) (hr : 0 < r) : ∀ᶠ u : ℕ in atTop, C * u ≤ r * info u := by
  have hp : 0 < r * log 2 := mul_pos hr (log_pos (by norm_num))
  filter_upwards [poly_pow (C / (r * log 2)) 1] with u hu
  rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hp] at hu
  unfold info; linarith

theorem info_large (C : ℝ) (hr : 0 < r) : ∀ᶠ u : ℕ in atTop, C ≤ r * info u := by
  have hp : 0 < r * log 2 := mul_pos hr (log_pos (by norm_num))
  filter_upwards [poly_pow (C / (r * log 2)) 0] with u hu
  rw [pow_zero, mul_one, div_le_iff₀ hp] at hu
  unfold info; linarith

theorem alpha_pos (k u : ℕ) : 1 < alpha k u := by
  unfold alpha; linarith [show 0 ≤ (k : ℝ) * u by positivity]

theorem price_pos (k u : ℕ) : 0 < price k u := div_pos (log_pos (alpha_pos k u)) (info_pos u)

theorem alpha_bound (k : ℕ) (hu : 1 ≤ (u : ℝ)) : alpha k u ≤ 16 * (k + 1 : ℝ) * u := by
  unfold alpha; linarith

theorem log_alpha_small (k : ℕ) (hr : 0 < r) : ∀ᶠ u : ℕ in atTop, log (alpha k u) ≤ r * info u := by
  filter_upwards [linear_info (16 * (k + 1 : ℝ)) hr, eventually_cast 1] with u hu h1
  have hh := log_le_sub_one_of_pos (lt_trans zero_lt_one (alpha_pos k u))
  linarith [alpha_bound k h1]

theorem log_cap_small (k : ℕ) (hr : 0 < r) : ∀ᶠ u : ℕ in atTop, log (buckets k (cap k u)) ≤ r * info u := by
  have hr' : 0 < r / 2 := by positivity
  filter_upwards [linear_info (2 * log 2) hr',
    info_large (2 * log (2 * (k : ℝ) + 1) + 2 * k * log 2) hr'] with u hu hv
  have hm : (cap k u : ℝ) + 1 ≤ (2 * (k : ℝ) + 1) * 2 ^ u := by
    unfold cap; push_cast; linarith [one_le_pow₀ (n := u) (by norm_num : (1 : ℝ) ≤ 2)]
  have hh := log_le_log (by positivity) hm
  rw [log_mul (by positivity) (by positivity), log_pow] at hh
  rw [buckets, log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  push_cast; linarith

theorem letter_bound (k : ℕ) (hu : 1 ≤ (u : ℝ)) :
    log ((Fintype.card (Letter k u) : ℝ) + 1) ≤
      ((Fintype.card Rule : ℝ) + 3 + (k + 1 : ℝ) * log 2) * u := by
  let N := (2 : ℝ) ^ u
  have hn : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hn' := one_le_pow₀ (n := k) hn
  have he : (Fintype.card (Letter k u) : ℝ) = N ^ k * Fintype.card Rule + N * 2 := by
    simp only [Letter, Input, Bits, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, N]
  have hh : (Fintype.card (Letter k u) : ℝ) + 1 ≤ (Fintype.card Rule + 3 : ℝ) * N ^ (k+1) := by
    rw [he, pow_succ]
    have ht := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith : 0 ≤ N^k) hn)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card Rule))
    have hv := le_mul_of_one_le_left (by linarith : 0 ≤ N) hn'
    linarith
  refine (log_le_log (by positivity) hh).trans ?_
  unfold N
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos (by positivity : 0 < (Fintype.card Rule : ℝ) + 3),
    le_mul_of_one_le_right (by positivity : 0 ≤ (Fintype.card Rule : ℝ) + 3) hu]

theorem transcript_small (k : ℕ) (hr : 0 < r) : ∀ᶠ u : ℕ in atTop,
    (k : ℝ) * ((2 * (2 ^ u / u ^ 2) : ℕ) : ℝ) * log ((Fintype.card (Letter k u) : ℝ) + 1) ≤ r * info u := by
  let C := (Fintype.card Rule : ℝ) + 3 + (k + 1 : ℝ) * log 2
  have hp : 0 < r * log 2 := mul_pos hr (log_pos (by norm_num))
  filter_upwards [eventually_cast (2 * k * C / (r * log 2)), eventually_cast 1] with u hu h1
  have ht := (div_le_iff₀ hp).mp hu
  have hd : 0 < (u : ℝ) := by linarith
  have hdiv : (((2 ^ u / u ^ 2 : ℕ) : ℝ)) * (u : ℝ) ^ 2 ≤ (2 : ℝ) ^ u := by
    exact_mod_cast Nat.div_mul_le_self (2 ^ u) (u^2)
  refine (mul_le_mul_of_nonneg_left (letter_bound k h1) (by positivity)).trans ?_
  change _ * (C * u) ≤ _
  apply le_of_mul_le_mul_right _ hd
  rw [Nat.cast_mul, Nat.cast_ofNat]
  unfold info
  linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ ((2 ^ u / u ^ 2 : ℕ) : ℝ) * (u : ℝ) ^ 2 by positivity),
    mul_le_mul_of_nonneg_right hdiv (show 0 ≤ (u : ℝ) * (r * log 2) by positivity)]

theorem good_eventually (k : ℕ) (he : r < e) : ∀ᶠ u : ℕ in atTop,
    prob (fun R : Tables k (Bits u) => ¬Good (u^2) (cap k u) (price k u) e R) ≤ exp (-r * info u) := by
  have hp : 0 < (e - r) / 4 := by linarith
  filter_upwards [log_alpha_small k hp, log_cap_small k hp, transcript_small k hp,
    info_large (log (Fintype.card (Option Rule))) hp] with u ha hb hc hd
  apply good_tail; unfold overhead; linarith

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.good_eventually
