module

public import SharedSummaries.Basic
import PrimeDensity

@[expose] public section
namespace SharedSummaries
open Finset
open scoped Classical
noncomputable section
variable {b : ℕ}

/-- The elementary bin estimate uses the other half-open convention.
The missing upper endpoint is even, so no prime is lost. -/
theorem prime_density (hb : 21 ≤ b) : 2^b ≤ 6*b*(primes b).card := by
  have he : 2*2^(b-1) = 2^b := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have hs : GrowingBudget.primeBin (2^(b-1)) ⊆ primes b := by
    intro p hp
    obtain ⟨hr,hp⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    have hn : p ≠ 2*2^(b-1) := by
      intro hh
      have hd : 2 ∣ p := by rw [hh]; exact dvd_mul_right _ _
      have := hp.eq_one_or_self_of_dvd 2 hd
      have hh' : 2 < 2^b := Nat.pow_lt_pow_right (m := 1) (by decide : 1 < 2) (by omega)
      omega
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl.le,(lt_of_le_of_ne hu hn).trans_eq he⟩,hp⟩
  have hd := GrowingBudget.dyadic_density (b-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hd
  calc
    _ = 2*2^(b-1) := he.symm
    _ ≤ 2*(3*b*(primes b).card) := Nat.mul_le_mul_left _
      (hd.trans (Nat.mul_le_mul_left _ (card_le_card hs)))
    _ = _ := by ring

theorem prime_count_pos (hb : 21 ≤ b) : 0 < (primes b).card := by
  by_contra! hn
  have h := prime_density hb
  rw [Nat.eq_zero_of_le_zero hn, mul_zero] at h
  exact (Nat.two_pow_pos _).not_ge h

private theorem prime_lt {p : ℕ} (hp : p ∈ primes b) : p < 2^b :=
  (mem_Ico.mp (mem_filter.mp hp).1).2

private theorem product_lt {p q : ℕ} (hp : p ∈ primes b) (hq : q ∈ primes b) : p*q < 2^(2*b) := by
  rw [two_mul,pow_add]
  exact (Nat.mul_lt_mul_of_pos_right (prime_lt hp) (mem_filter.mp hq).2.pos).trans_le
    (Nat.mul_le_mul_left _ (prime_lt hq).le)

/-- Fix the first prime. Multiplication by it is injective on the
cofactors, and encoding the product in 2b digits preserves injectivity. -/
theorem count_first (F : Word (2*b) → Word b → ℝ) (hn : ∀ x p, 0 ≤ F x p) :
    (∑ p ∈ primes b, ∑ q ∈ primes b, F (bits (2*b) (p*q)) (bits b p)) ≤
      ∑ x : Word (2*b), ∑ p ∈ primes b, if p ∣ value x then F x (bits b p) else 0 := by
  rw [sum_comm (s := (univ : Finset (Word (2*b))))]
  refine sum_le_sum fun p hp => ?_
  let enc (q : ℕ) := bits (2*b) (p*q)
  let f (x : Word (2*b)) := if p ∣ value x then F x (bits b p) else 0
  have hf (x) : 0 ≤ f x := by unfold f; split; exact hn _ _; exact le_rfl
  have hi : Set.InjOn enc ↑(primes b) := by
    intro q hq r hr he
    have hh := congrArg value he
    unfold enc at hh
    rw [value_bits (product_lt hp hq),value_bits (product_lt hp hr)] at hh
    exact Nat.eq_of_mul_eq_mul_left (mem_filter.mp hp).2.pos hh
  calc
    _ = ∑ x ∈ (primes b).image enc, f x := by
      rw [sum_image hi]
      refine sum_congr rfl fun q hq => ?_
      simp [f,enc,value_bits (product_lt hp hq)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x)

/-- Equation (1), with the density cost made explicit. The two
orientations are counted by a union bound, including on the diagonal. -/
theorem success_le (hb : 21 ≤ b) (D : Word (2*b) → Word b → Prop)
    (F : Word (2*b) → Word b → ℝ) (hn : ∀ x p, 0 ≤ F x p)
    (hd : ∀ x p, D x p → 1 ≤ F x p) :
    success b D ≤ 72*(b:ℝ)^2*((∑ x : Word (2*b), ∑ p ∈ primes b,
      if p ∣ value x then F x (bits b p) else 0)/(2:ℝ)^(2*b)) := by
  let T := ∑ x : Word (2*b), ∑ p ∈ primes b, if p ∣ value x then F x (bits b p) else 0
  have ht : 0 ≤ T := by
    apply sum_nonneg; intro x _; apply sum_nonneg; intro p _
    split; exact hn _ _; exact le_rfl
  have hcard : (0:ℝ) < (primes b).card := by exact_mod_cast prime_count_pos hb
  have hpow : (2:ℝ)^(2*b) ≤ (6*b*(primes b).card : ℝ)^2 := by
    rw [mul_comm 2 b, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast prime_density hb) 2
  have hq : (∑ p ∈ primes b, ∑ q ∈ primes b, F (bits (2*b) (p*q)) (bits b q)) ≤ T := by
    rw [sum_comm]
    simpa only [mul_comm] using count_first F hn
  unfold success
  rw [div_le_iff₀ (by positivity), ← sum_boole, sum_product]
  calc
    _ ≤ ∑ p ∈ primes b, ∑ q ∈ primes b,
        (F (bits (2*b) (p*q)) (bits b p) + F (bits (2*b) (p*q)) (bits b q)) := by
      refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
      split
      · rename_i h
        rcases h with h|h
        · exact (hd _ _ h).trans (le_add_of_nonneg_right (hn _ _))
        · exact (hd _ _ h).trans (le_add_of_nonneg_left (hn _ _))
      · exact add_nonneg (hn _ _) (hn _ _)
    _ ≤ 2*T := by
      simp only [sum_add_distrib, two_mul T]
      exact add_le_add (count_first F hn) hq
    _ ≤ _ := by
      rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      apply (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2*T)).trans
      unfold T; exact le_of_eq (by ring)

/-- Majorization of a nonnegative word test by twice its uniform mean.
This comparison is not applied termwise to signed transforms. -/
theorem majorize (hb : 21 ≤ b) (F : Word b → ℝ) (hn : ∀ p, 0 ≤ F p) :
    (∑ p ∈ primes b, F (bits b p)/(p:ℝ)) ≤ 2*((∑ p, F p)/(2:ℝ)^b) := by
  have hi : Set.InjOn (bits b) ↑(primes b) := by
    intro p hp q hq h
    have he := congrArg value h
    rwa [value_bits (prime_lt hp),value_bits (prime_lt hq)] at he
  have hs : (∑ p ∈ primes b, F (bits b p)) ≤ ∑ p, F p := by
    rw [← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => hn p)
  calc
    _ ≤ ∑ p ∈ primes b, 2 * F (bits b p) / (2:ℝ)^b := by
      refine sum_le_sum fun p hp => ?_
      have hpos : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
      have hpow : (2:ℝ)^b ≤ 2*p := by
        have h := Nat.mul_le_mul_left 2 (mem_Ico.mp (mem_filter.mp hp).1).1
        rw [mul_comm 2 (2^(b-1)),← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
        exact_mod_cast h
      rw [div_le_div_iff₀ hpos (by positivity)]
      exact (mul_le_mul_of_nonneg_left hpow (hn _)).trans_eq (by ring)
    _ ≤ _ := by
      simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)

#print axioms prime_density
#print axioms count_first
#print axioms success_le
#print axioms majorize
end
end SharedSummaries
