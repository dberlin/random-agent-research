module

public import Fourier
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace ThresholdCounting
open Finset

lemma index_exists (i : ℕ) : ∃ p, Nat.Prime p ∧ Nat.count Nat.Prime p = i :=
  ⟨Nat.nth Nat.Prime i, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i,
   Nat.count_nth (fun hf => False.elim (Nat.infinite_setOfPred_prime hf))⟩

/-- Search for the prime with exactly `i` primes below it. -/
def primeAt {K : ℕ} (i : Fin K) := Nat.find (index_exists i.val)

lemma primeAt_eq {K : ℕ} (i : Fin K) : primeAt i = Nat.nth Nat.Prime i.val := by
  obtain ⟨hp, hc⟩ := Nat.find_spec (index_exists i.val)
  rw [← hc, Nat.nth_count hp]; rfl

/-- Enumeration bound for the first K primes. -/
theorem prime_bound {K : ℕ} (i : Fin K) : primeAt i ≤ 32*(K+1)^2 := by
  rw [primeAt_eq]
  let n := 32*(K+1)^2
  have hn : 4 ≤ n := by unfold n; nlinarith [Nat.zero_le K]
  have h : K ≤ Nat.primeCounting n := by
    suffices (K : ℝ) ≤ Nat.primeCounting n by exact_mod_cast this
    refine le_trans ?_ (Chebyshev.pi_ge_of_four_le hn)
    have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
      have t := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
      rw [Real.log_inv] at t; linarith
    have hl : Real.log (n : ℝ) ≤ 5 + 2 * K := by
      unfold n; push_cast
      rw [show (32:ℝ) = 2^5 by norm_num, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
        Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < K + 1)]
    rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))]
    refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg K)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)))
    unfold n; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) K]
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := n+1) (i.isLt.trans_le h))

lemma isPrime {K : ℕ} (i : Fin K) : Nat.Prime (primeAt i) :=
  (Nat.find_spec (index_exists i.val)).1

lemma few_divisors (K : ℕ) {r : ℤ} (hr : r ≠ 0) {b : ℕ} (hs : r.natAbs ≤ 2^b) :
    #{i : Fin K | (primeAt i : ℤ) ∣ r} ≤ b := by
  have h := Int.natAbs_ne_zero.mpr hr
  refine le_trans (b := r.natAbs.primeFactors.card) ?_ ?_
  · apply card_le_card_of_injOn primeAt
    · intro i hi
      exact Nat.mem_primeFactors.mpr ⟨isPrime i, Int.natCast_dvd.mp (mem_filter.mp hi).2, h⟩
    · intro i _ j _ he
      rw [primeAt_eq, primeAt_eq] at he
      exact Fin.ext (Nat.nth_injective (p := Nat.Prime) Nat.infinite_setOfPred_prime he)
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    calc
      _ = ∏ _ ∈ r.natAbs.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ r.natAbs.primeFactors, p := prod_le_prod fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ r.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd _)
      _ ≤ _ := hs

lemma centered {m : ℕ} (hm : 0 < m) (k : ℕ) : ∃ r : ℤ, 2 * r.natAbs ≤ m ∧
    ∀ j : ℕ, turn ((k : ℝ) * j / m) = turn ((r : ℝ) / m * j) := by
  have h := Nat.mod_lt k hm
  by_cases hl : 2 * (k%m) ≤ m
  · refine ⟨((k%m : ℕ) : ℤ), by rw [Int.natAbs_natCast]; exact hl, fun j => ?_⟩
    rw [← turn_mod_nat k m hm, Int.cast_natCast, div_mul_eq_mul_div]
  · refine ⟨((k%m : ℕ) : ℤ) - m, ?_, fun j => ?_⟩
    · omega
    · rw [← turn_mod_nat k m hm, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show (((k%m : ℕ) : ℝ) - m) / m * j = ((k%m : ℕ) : ℝ) * j / m + (↑(-(j : ℤ)) : ℝ) by
          push_cast; field_simp; ring, turn_period]

lemma cyclic_cancel {p : ℕ} (hp : 0 < p) {r : ℤ} (h : ¬ (p : ℤ) ∣ r) :
    ∑ j : Fin p, turn ((r : ℝ) / p * j.val) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => turn ((r : ℝ) / p * j))]
  apply turn_sum_zero
  · intro ht
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp ht
    have t := mul_right_cancel₀ (show 2 * (Real.pi : ℂ) * Complex.I ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero) hn
    have he : (r : ℝ) / p = n := Complex.ofReal_injective (by simpa using t)
    rw [div_eq_iff (by positivity), mul_comm] at he
    exact h ⟨n, by exact_mod_cast he⟩
  · rw [div_mul_cancel₀ _ (by positivity), turn_int]

lemma shift_bound {x η : ℝ} {Q : ℕ} (he : 0 < η) (hq : 32 / η^2 ≤ Q)
    (hs : |x| ≤ 1/2) (hl : η/32 ≤ |x|) :
    ‖(Q : ℂ)⁻¹ * ∑ a : Fin Q, turn (x * a.val)‖ ≤ η / 2 := by
  have hp : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hq
  have h1 := turn_lower x hs
  have h2 : 0 < ‖turn x - 1‖ := by linarith
  rw [norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul, div_le_iff₀ hp,
    ← mul_le_mul_iff_of_pos_right h2, ← norm_mul,
    Fin.sum_univ_eq_sum_range (fun j => turn (x * j))]
  simp only [turn_mul_nat, geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, norm_turn, one_pow, norm_one]
  have t := (div_le_iff₀ (by positivity : 0 < η^2)).mp hq
  nlinarith [mul_le_mul_of_nonneg_left (show η/8 ≤ ‖turn x - 1‖ by linarith)
    (show 0 ≤ η / 2 * Q by positivity)]

lemma floor_error {x η : ℝ} {p m : ℕ} (hp : 0 < p) (hl : |x| ≤ η/32) (j : ℕ) :
    ‖turn (x * ((m*j/p : ℕ) : ℝ)) - turn (x * ((m : ℝ) * j / p))‖ ≤ η / 4 := by
  have e : ((m*j/p : ℕ) : ℝ) - (m : ℝ) * j / p = -(((m*j%p : ℕ) : ℝ) / p) := by
    have t : (p : ℝ) * ((m*j/p : ℕ) : ℝ) + ((m*j%p : ℕ) : ℝ) = m * (j : ℝ) := by
      exact_mod_cast Nat.div_add_mod (m*j) p
    field_simp; linarith
  rw [turn_dist, ← mul_sub, e]
  refine (turn_upper _).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ ((m*j%p : ℕ) : ℝ) / p)]
  have t : ((m*j%p : ℕ) : ℝ) / p ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (Nat.mod_lt _ hp).le)
  linarith [mul_le_of_le_one_right (abs_nonneg x) t]

end ThresholdCounting
