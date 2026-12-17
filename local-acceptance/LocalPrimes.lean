import LocalKernel
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Log

namespace LocalAcceptance
open Finset
variable {m : ℕ}

/-- Little-endian digits below the compulsory leading one. -/
def digits (x : Cube m) := List.ofFn (fun i : Fin m => if i ∈ x then 1 else 0 : Fin m → ℕ)

def number (x : Cube m) : ℕ := 2^m + Nat.ofDigits 2 (digits x)

def primes (m : ℕ) := univ.filter fun x : Cube m => (number x).Prime

def bin (n : ℕ) := (Ioc n (2*n)).filter Nat.Prime

def divisors (d : ℕ) (x : Cube m) := (bin (2^(d-1))).filter fun p => p ∣ number x

def negatives (m d : ℕ) := univ.filter fun x : Cube m => 0 < (divisors d x).card

theorem digit_lt (x : Cube m) : ∀ l ∈ digits x, l < 2 := by
  intro l hl
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  split <;> decide

theorem number_injective : Function.Injective (number (m := m)) := by
  intro x y he
  have h := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 2) (by simp [digits])
    (digit_lt x) (digit_lt y) (Nat.add_left_cancel he)
  have hh := List.ofFn_injective h
  ext i
  have hi := congrFun hh i
  by_cases hi' : i ∈ x <;> by_cases hj : i ∈ y <;> simp [hi', hj] at hi ⊢

theorem number_range (x : Cube m) : number x ∈ Ico (2^m) (2*2^m) := by
  have h := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 2) (digit_lt x)
  rw [show (digits x).length = m by simp [digits]] at h
  rw [mem_Ico, number]; omega

theorem number_image : univ.image (number (m := m)) = Ico (2^m) (2*2^m) := by
  apply eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    exact number_range x
  · rw [card_image_of_injective _ number_injective, card_univ, Nat.card_Ico]
    simp only [Cube, Fintype.card_finset, Fintype.card_fin]; omega

theorem negative_composite {d : ℕ} (hd : 1 ≤ d) (hdm : d < m) {x : Cube m}
    (hx : x ∈ negatives m d) : ¬(number x).Prime := by
  intro hn
  obtain ⟨p, hp⟩ := card_pos.mp (mem_filter.mp hx).2
  obtain ⟨hbin, hdiv⟩ := mem_filter.mp hp
  obtain ⟨hr, hpr⟩ := mem_filter.mp hbin
  have hle := (mem_Ioc.mp hr).2
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd] at hle
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hdm
  have hl := (mem_Ico.mp (number_range x)).1
  exact (hle.trans_lt (hlt.trans_le hl)).ne ((hn.eq_one_or_self_of_dvd p hdiv).resolve_left hpr.ne_one)

/-- Each distinct bin divisor consumes at least d−1 bits of product. -/
theorem divisor_cap (x : Cube m) (d : ℕ) : (d-1) * (divisors d x).card ≤ m := by
  have hl := mem_Ico.mp (number_range x)
  have hn : number x ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) hl.1).ne'
  have hs : divisors d x ⊆ (number x).primeFactors := by
    intro p hp
    obtain ⟨h, hv⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h).2, hv, hn⟩
  have he : 2 ^ ((d-1) * (divisors d x).card) < 2^(m+1) := by
    rw [pow_mul, pow_succ, mul_comm (2^m), ← prod_const]
    calc
      _ ≤ ∏ p ∈ divisors d x, p := prod_le_prod fun p hp =>
        (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1.le
      _ ≤ ∏ p ∈ (number x).primeFactors, p := prod_le_prod_of_subset_of_one_le hs
        (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      _ ≤ number x := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd _)
      _ < _ := hl.2
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he)

/-- Quantitative Bertrand estimate: keep the product of the primes in
(n,2n] rather than arguing by absence of such primes. -/
theorem central_upper (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^((2*n).sqrt+1) * (4^(2*n/3) * (2*n)^(bin n).card) := by
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  let S := n.centralBinom.primeFactors
  let T := S.filter fun p => ¬p ≤ (2*n).sqrt
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors h
  have hfac (p) (h : p ∈ S) : 0 < n.centralBinom.factorization p := by
    apply Nat.pos_of_ne_zero
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact h
  have hsmall : (∏ p ∈ S with p ≤ (2*n).sqrt, f p) ≤ (2*n)^((2*n).sqrt+1) := by
    have hc : (S.filter fun p => p ≤ (2*n).sqrt).card ≤ (2*n).sqrt+1 := by
      rw [← card_range ((2*n).sqrt+1)]
      exact card_le_card fun p h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
    calc
      _ ≤ ∏ _p ∈ S.filter (fun p => p ≤ (2*n).sqrt), 2*n :=
        prod_le_prod fun _ _ => Nat.pow_factorization_choose_le (by omega : 0 < 2*n)
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by omega) hc
  have hlarge : (∏ p ∈ T, f p) ≤ ∏ p ∈ T, p := by
    apply prod_le_prod
    intro p h
    have hp' := Nat.sqrt_lt'.mp (lt_of_not_ge (mem_filter.mp h).2)
    simpa [f, Nat.centralBinom_eq_two_mul_choose] using Nat.pow_le_pow_right (hp p (mem_filter.mp h).1).pos
      (Nat.factorization_choose_le_one (k := n) hp')
  have hmid : (∏ p ∈ T with p ≤ n, p) ≤ 4^(2*n/3) := by
    refine le_trans ?_ (primorial_le_four_pow _)
    rw [primorial]
    apply prod_le_prod_of_subset_of_one_le
    · intro p h
      obtain ⟨ht, hn'⟩ := mem_filter.mp h
      have hs := (mem_filter.mp ht).1
      have hle : p ≤ 2*n/3 := by
        by_contra! he
        have := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hn' (by omega)
        have := hfac p hs
        omega
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp p hs⟩
    · exact fun _ h _ => (mem_filter.mp h).2.one_lt.le
  have hbin : (∏ p ∈ T with ¬p ≤ n, p) ≤ (2*n)^(bin n).card := by
    have hs : (T.filter fun p => ¬p ≤ n) ⊆ bin n := by
      intro p h
      obtain ⟨ht, hn'⟩ := mem_filter.mp h
      have hs' := (mem_filter.mp ht).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hn',
        Nat.le_two_mul_of_factorization_centralBinom_pos (hfac p hs')⟩, hp p hs'⟩
    calc
      _ ≤ ∏ _p ∈ T.filter (fun p => ¬p ≤ n), 2*n :=
        prod_le_prod fun _ h => (mem_Ioc.mp (mem_filter.mp (hs h)).1).2
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by omega) (card_le_card hs)
  calc
    _ = ∏ p ∈ S, f p := Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero _)
    _ = (∏ p ∈ S with p ≤ (2*n).sqrt, f p) * ∏ p ∈ T, f p :=
      (prod_filter_mul_prod_filter_not S _ _).symm
    _ ≤ _ := Nat.mul_le_mul hsmall (hlarge.trans ((prod_filter_mul_prod_filter_not T
      (fun p => p ≤ n) (fun p => p)).symm.le.trans (Nat.mul_le_mul hmid hbin)))

theorem small_prime_cost (m : ℕ) (hm : 32 ≤ m) :
    3 * (m + (m+1)*((2*2^m).sqrt + 1)) ≤ 2^m := by
  have exp (k : ℕ) (hk : 16 ≤ k) : 64*(k+1) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  let k := m/2
  have hk : 16 ≤ k := by unfold k; omega
  have hk' : m+1 ≤ 2*(k+1) := by unfold k; omega
  have hq := exp k hk
  have hr : (2*2^m).sqrt < 2^(k+2) := by
    rw [Nat.sqrt_lt', ← pow_mul, mul_comm, ← pow_succ]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [pow_add] at hr
  have hmul := Nat.mul_le_mul (show 32*(m+1) ≤ 2^k by omega)
    (show (2*2^m).sqrt + 1 ≤ 4*2^k by omega)
  have hpow : 2^k * 2^k ≤ 2^m := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  have hm' : m ≤ (m+1)*((2*2^m).sqrt + 1) := by rw [mul_add]; omega
  nlinarith only [hm', hmul, hpow]

theorem bin_density (m : ℕ) (hm : 32 ≤ m) : 2^m ≤ 3 * (m+1) * (bin (2^m)).card := by
  have h4 : 4 ≤ 2^m := by
    exact Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega)
  have hle := (Nat.four_pow_lt_mul_centralBinom _ h4).trans_le
    (Nat.mul_le_mul_left _ (central_upper (2^m) (by omega)))
  simp only [show (4:ℕ) = 2^2 by decide, show (2:ℕ)*2^m = 2^(m+1) by rw [pow_succ, mul_comm],
    ← pow_mul, ← pow_add] at hle
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hle
  rw [pow_succ 2 m, mul_comm (2^m) 2] at h
  have hc := small_prime_cost m hm
  rw [mul_assoc]; omega

theorem prime_density (m : ℕ) (hm : 32 ≤ m) : 2^m ≤ 3 * (m+1) * (primes m).card := by
  have hn : 2 < 2^m := Nat.pow_lt_pow_right (m := 1) (by decide : 1 < 2) (by omega)
  have hs : bin (2^m) ⊆ (primes m).image number := by
    intro p hp
    obtain ⟨hi, hpr⟩ := mem_filter.mp hp
    have hne : p ≠ 2 * 2^m := by
      intro he
      have h2 := hpr.eq_one_or_self_of_dvd 2 (he.symm ▸ dvd_mul_right 2 (2^m))
      omega
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    have hh : p ∈ Ico (2^m) (2*2^m) := mem_Ico.mpr ⟨hl.le, lt_of_le_of_ne hu hne⟩
    rw [← number_image] at hh
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hh
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hpr⟩, rfl⟩
  exact (bin_density m hm).trans (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_image_le))

#print axioms prime_density
#print axioms divisor_cap
#print axioms negative_composite
end LocalAcceptance
