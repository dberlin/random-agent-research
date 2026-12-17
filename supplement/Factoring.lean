import Divisor
import CogenticWithGRH

/-!
The external dependency is gldanoob/int-fac, revision
d77c21fc89ce983e917282b5b6ba165292a8b0d4, formal/short-grh.
The cost below is its binary trace charge, plus one head dispatch. Prime
words have already been written and charged by BinaryRecursion.emit.
This does not assert a simulation of Lean evaluation by a Turing machine.
-/

namespace Factoring

open Cogentic Cogentic.Companion Filter Real

abbrev Generates (k : ℕ) := ∀ n : ℕ, 2 ≤ n →
  generatesUnits n (List.range' 1 (polyCutoff k (n.log2 + 1)))

/-- The two natural constants are fixed for the full input family. The
    generation proof is a proposition, not a per-input computational oracle. -/
def run (s k : ℕ) (gen : Generates k) (n : ℕ) (hn : 2 ≤ n) : List Bool × ℕ :=
  let result := factorWords (localExponentSplitter s) k gen n hn
  (first result.1, result.2 + 1)

private theorem scale_nonneg {n : ℕ} (hn : 4 ≤ n) : 0 ≤ CompanionSplitCost.scale n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 1 ≤ log n := (le_log_iff_exp_le (by linarith : (0 : ℝ) < n)).mpr
    (by linarith [exp_one_lt_d9])
  exact mul_nonneg (rpow_nonneg (by linarith : 0 ≤ log n) _) (rpow_nonneg (log_nonneg h) _)

/-- A uniform deterministic binary proper-divisor bound, including the finite
    initial interval. No cost function or successful-search premise is supplied. -/
theorem deterministic_divisor_two_thirds :
    ∃ (s k : ℕ) (gen : Generates k) (A C : ℝ), 0 < A ∧ 0 < C ∧
      ∀ (n : ℕ) (hn : 4 ≤ n), ¬ Nat.Prime n →
        let result := run s k gen n (by omega)
        let d := BinaryDivision.value result.1
        Nat.Prime d ∧ 1 < d ∧ d < n ∧ d ∣ n ∧
        (result.2 : ℝ) ≤ A * exp (C * ((log n) ^ (2 / 3 : ℝ) * (log (log n)) ^ (1 / 3 : ℝ))) := by
  obtain ⟨s, k, gen, C, hc, correct, time⟩ := Cogentic.binary_factorization_two_thirds
  obtain ⟨n₀, large⟩ := eventually_atTop.1 (time 1 zero_lt_one)
  let steps (n : ℕ) := if h : 2 ≤ n then (run s k gen n h).2 else 0
  obtain ⟨B, small⟩ := ((Set.finite_Iio n₀).image steps).bddAbove
  have hc' : 0 < C + 1 := by linarith
  refine ⟨s, k, gen, (B : ℝ) + 2, C + 1, by positivity, hc', ?_⟩
  intro n hn composite
  have h₂ : 2 ≤ n := by omega
  obtain ⟨prod, primes, _⟩ := correct n h₂
  obtain ⟨hp, lo, hi, divides⟩ := first_prime_divisor h₂ composite
    (fun _ h => Nat.Prime.one_lt h) prod primes
  refine ⟨hp, lo, hi, divides, ?_⟩
  let E := exp ((C + 1) * CompanionSplitCost.scale n)
  have hE : 1 ≤ E := one_le_exp_iff.mpr (mul_nonneg hc'.le (scale_nonneg hn))
  change ((run s k gen n h₂).2 : ℝ) ≤ ((B : ℝ) + 2) * E
  by_cases h : n₀ ≤ n
  · have ht : ((factorWords (localExponentSplitter s) k gen n h₂).2 : ℝ) ≤ E := large n h h₂
    simp only [run, Nat.cast_add, Nat.cast_one]
    have hB : 0 ≤ (B : ℝ) * E := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  · have hs : steps n ≤ B := small ⟨n, show n < n₀ from Nat.lt_of_not_ge h, rfl⟩
    simp only [steps, dif_pos h₂] at hs
    have hb : ((run s k gen n h₂).2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hs
    exact (by linarith : ((run s k gen n h₂).2 : ℝ) ≤ (B : ℝ) + 2).trans
      (le_mul_of_one_le_right (by positivity) hE)

open Lean Elab Command in
run_cmd
  for ax in ← collectAxioms ``deterministic_divisor_two_thirds do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom: {ax}"

#print axioms deterministic_divisor_two_thirds

end Factoring
