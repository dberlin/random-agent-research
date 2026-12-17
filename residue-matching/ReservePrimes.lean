import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecificLimits.Normed

/-! A quantitative version of the elementary Bertrand argument. The product of
primes in the reserve band eventually exceeds the square root of `2^n`. -/
namespace ResidueMatching
open Finset Filter

def band (n : ℕ) := (Ioc n (2*n)).filter Nat.Prime

lemma mem_band {n p : ℕ} : p ∈ band n ↔ n < p ∧ p ≤ 2*n ∧ p.Prime := by
  simp [band, and_assoc]

lemma card_band (n : ℕ) : (band n).card ≤ n := by
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Ioc]; omega

open Nat in
private lemma binom_bound (n : ℕ) (hn : 2 < n) :
    centralBinom n ≤ (2*n)^sqrt (2*n) * 4^(2*n/3) * ∏ p ∈ band n, p := by
  let S := (range (2*n/3+1)).filter Nat.Prime
  let f := fun p => p ^ (centralBinom n).factorization p
  have split : centralBinom n = (∏ p ∈ S, f p) * ∏ p ∈ band n, f p := by
    have hdis : Disjoint S (band n) := by
      simp only [disjoint_left, S, mem_filter, mem_range, mem_band]
      omega
    rw [← prod_union hdis, ← prod_pow_factorization_centralBinom]
    symm
    apply prod_subset
    · intro p hp
      simp only [mem_union, S, mem_filter, mem_range, mem_band] at hp
      rw [mem_range]; omega
    intro p hp hnp
    rw [mem_range] at hp
    dsimp [f]
    by_cases pr : p.Prime
    · have h1 : ¬p < 2*n/3+1 := fun h => hnp
        (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h, pr⟩))
      have h2 : ¬n < p := fun h => hnp
        (mem_union_right _ (mem_band.mpr ⟨h, by omega, pr⟩))
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn (by omega : p ≤ n)
        (by omega), pow_zero]
    · rw [factorization_eq_zero_of_not_prime _ pr, pow_zero]
  have big (p : ℕ) (hp : p.Prime) (h : sqrt (2*n) < p) : f p ≤ p := by
    exact (pow_right_mono₀ hp.one_lt.le (factorization_choose_le_one (sqrt_lt'.mp h))).trans
      (pow_one p).le
  have pos : 1 ≤ 2*n := by omega
  rw [split, ← prod_filter_mul_prod_filter_not S (· ≤ sqrt (2*n))]
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_
  · refine (Finset.prod_le_prod fun p _ => (show f p ≤ 2*n from
      pow_factorization_choose_le pos)).trans ?_
    rw [prod_const]
    apply pow_right_mono₀ pos
    have he : (Icc 1 (sqrt (2*n))).card = sqrt (2*n) := by simp
    refine (card_le_card ?_).trans he.le
    intro p hp
    obtain ⟨hs, hle⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hs).2.one_lt.le, hle⟩
  · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    refine (Finset.prod_le_prod fun p hp => big p (mem_filter.mp (mem_filter.mp hp).1).2
      (lt_of_not_ge (mem_filter.mp hp).2)).trans ?_
    exact Finset.prod_le_prod_of_subset_of_one_le (filter_subset _ _) fun p hp _ =>
      (mem_filter.mp hp).2.one_lt.le
  · apply Finset.prod_le_prod
    intro p hp
    obtain ⟨h, _, pr⟩ := mem_band.mp hp
    exact big p pr (sqrt_lt.mpr (by nlinarith))

lemma poly_small (k : ℕ) : ∀ᶠ n : ℕ in atTop, n^k ≤ 2^n := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  have h : (n:ℝ)^k ≤ 2^n := by
    simpa using (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp hn |>.le
  exact_mod_cast h

lemma band_large : ∀ᶠ n : ℕ in atTop, 2^n < (∏ p ∈ band n, p)^2 := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (poly_small 64)
  filter_upwards [eventually_ge_atTop (K*K), eventually_ge_atTop 16] with n hn hn'
  let s := Nat.sqrt (2*n) + 1
  have s1 : 2*n < s*s := Nat.lt_succ_sqrt _
  have s2 : s*s ≤ 4*n := by
    have h : 4 ≤ Nat.sqrt (2*n) := Nat.le_sqrt.mpr (by omega)
    dsimp [s]; nlinarith [Nat.sqrt_le (2*n)]
  have small : ((2*n)^s)^32 ≤ 2^(4*n) := by
    calc
      _ ≤ ((s*s)^s)^32 := by gcongr
      _ = (s^64)^s := by rw [← sq, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ (2^s)^s := by
        apply Nat.pow_le_pow_left
        exact hK _ (by nlinarith)
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) s2
  let P := ∏ p ∈ band n, p
  have h : 4^n < (2*n)^s * 4^(2*n/3) * P := by
    refine (Nat.four_pow_lt_mul_centralBinom n (by omega)).trans_le ?_
    have h' := Nat.mul_le_mul (by omega : n ≤ 2*n) (binom_bound n (by omega))
    exact h'.trans_eq (by dsimp [s, P]; rw [pow_succ]; ring)
  by_contra! bad
  have h' := Nat.pow_lt_pow_left h (by decide : 32 ≠ 0)
  rw [mul_pow, mul_pow, show (32:ℕ) = 2*16 from rfl, pow_mul P] at h'
  have hw := h'.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_right _ small)
    (Nat.pow_le_pow_left bad 16))
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_mul, ← pow_add, ← pow_add] at hw
  exact hw.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

lemma missing_prime {n d : ℕ} (h : 2^n < (∏ p ∈ band n, p)^2) (hd : 0 < d)
    (hle : d^2 ≤ 2^n) : ∃ p ∈ band n, ¬p ∣ d := by
  by_contra! bad
  have sub : band n ⊆ d.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(mem_band.mp hp).2.2, bad p hp, hd.ne'⟩
  have le := (Finset.prod_le_prod_of_subset_of_one_le sub fun p hp _ =>
    (Nat.mem_primeFactors.mp hp).1.one_lt.le).trans (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))
  exact h.not_ge ((Nat.pow_le_pow_left le 2).trans hle)

end ResidueMatching
