module

public import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith

@[expose] public section
-- Elementary density proof from growing-budget/PrimeDensity.lean.
namespace Wire
open Finset Nat

/-- The bin `(N, 2N]`. -/
def primeBin (N : ℕ) := (Ioc N (2*N)).filter Nat.Prime

/-- Erdős's argument with the large prime factors retained, instead of
assuming the bin empty as in Bertrand's postulate. -/
theorem centralBinom_le_bin (N : ℕ) (hN : 2 < N) :
    centralBinom N ≤ (2*N) ^ (sqrt (2*N) + (primeBin N).card) * 4 ^ (2*N/3) := by
  let S := (range (2*N/3+1)).filter Nat.Prime
  let f := fun p => p ^ N.centralBinom.factorization p
  have hpos : 1 ≤ 2*N := by omega
  have factor : (∏ p ∈ S ∪ primeBin N, f p) = centralBinom N := by
    refine Eq.trans ?_ (prod_pow_factorization_centralBinom N)
    apply Finset.prod_subset
    · intro p hp
      simp only [S, primeBin, mem_union, mem_filter, mem_range, mem_Ioc] at hp
      rw [mem_range]; omega
    intro p hp h
    simp only [S, primeBin, mem_union, mem_filter, mem_range, mem_Ioc] at h
    rw [mem_range] at hp
    by_cases hp' : p.Prime
    · have h₁ : p ≤ N := by grind
      have h₂ : 2*N < 3*p := by simp only [hp', and_true] at h; omega
      simp [f, factorization_centralBinom_of_two_mul_self_lt_three_mul hN h₁ h₂]
    · simp [f, factorization_eq_zero_of_not_prime _ hp']
  have disj : Disjoint S (primeBin N) := by
    rw [Finset.disjoint_left]
    intro p h k
    have := mem_range.mp (mem_filter.mp h).1
    have := mem_Ioc.mp (mem_filter.mp k).1
    omega
  have small (A : Finset ℕ) : ∏ p ∈ A, f p ≤ (2*N)^A.card := by
    rw [← prod_const]
    exact prod_le_prod fun p _ => pow_factorization_choose_le hpos
  have low : ∏ p ∈ S.filter (· ≤ sqrt (2*N)), f p ≤ (2*N)^sqrt (2*N) := by
    apply (small _).trans
    apply pow_right_mono₀ hpos
    have sub : S.filter (· ≤ sqrt (2*N)) ⊆ Icc 1 (sqrt (2*N)) := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_filter.mp ha).2.one_lt.le,hb⟩
    simpa using card_le_card sub
  have mid : ∏ p ∈ S.filter (fun p => ¬ p ≤ sqrt (2*N)), f p ≤ 4^(2*N/3) := by
    apply le_trans _ (primorial_le_four_pow _)
    refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      refine (pow_right_mono₀ (mem_filter.mp h₁).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp h₂))
    refine Finset.prod_le_prod_of_subset_of_one_le (filter_subset _ _) ?_
    exact fun p hp _ => (mem_filter.mp hp).2.one_lt.le
  rw [← factor, prod_union disj, ← prod_filter_mul_prod_filter_not S (· ≤ sqrt (2*N)),
    pow_add, mul_right_comm ((2*N)^sqrt (2*N))]
  exact Nat.mul_le_mul (Nat.mul_le_mul low mid) (small _)

theorem power_dominates (m : ℕ) (hm : 20 ≤ m) : 128 * (m+1)^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ 2 m]; nlinarith

/-- A uniform elementary lower bound on the number of `(m+1)`-bit primes.
No prime number theorem or asymptotic hypothesis is required. -/
theorem dyadic_density (m : ℕ) (hm : 20 ≤ m) :
    2^m ≤ 3 * (m+1) * (primeBin (2^m)).card := by
  let N : ℕ := 2^m
  have hd : 128 * (m+1)^2 ≤ N := power_dominates m hm
  have hN : 2 < N := by nlinarith
  have hs : 8*(m+1)*sqrt (2*N) ≤ N := by
    have hh : (8*(m+1)*sqrt (2*N))^2 ≤ N^2 := by
      rw [mul_pow]
      calc
        _ ≤ (8*(m+1))^2 * (2*N) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
        _ ≤ N^2 := by nlinarith only [Nat.mul_le_mul_right N hd]
    nlinarith
  have up := (four_pow_lt_mul_centralBinom N (by nlinarith)).trans_le
    (Nat.mul_le_mul_left N (centralBinom_le_bin N hN))
  have hfour : (4 : ℕ) = 2^2 := rfl
  have hdouble (t : ℕ) : (2*N)^t = 2^((m+1)*t) := by
    rw [pow_mul, pow_succ 2 m, mul_comm 2 N]
  rw [hfour, hdouble, ← pow_mul, ← pow_mul] at up
  change 2^(2*N) < 2^m * _ at up
  rw [← pow_add, ← pow_add] at up
  have ul := (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp up
  change N ≤ _
  nlinarith only [ul, hs, hd, Nat.div_mul_le_self (2*N) 3, Nat.zero_le (m^2)]

#print axioms dyadic_density
end Wire
