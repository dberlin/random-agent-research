import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith

/-! Adapted from the elementary bin argument in growing-budget/PrimeDensity.
Here the upper endpoint need not be a power of two. -/
namespace ModularFactorBounds
open scoped Classical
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


/-- Uniform prime count, including the variable dyadic bins for cofactors. -/
theorem bin_density (n N : ℕ) (hn : 0 < n) (hd : 128*n^2 ≤ N) (hu : 2*N ≤ 2^n) :
    N ≤ 3*n*(primeBin N).card := by
  have hN : 4 ≤ N := by nlinarith
  have hs : 8*n*sqrt (2*N) ≤ N := by
    have hh : (8*n*sqrt (2*N))^2 ≤ N^2 := by
      rw [mul_pow]
      calc
        _ ≤ (8*n)^2 * (2*N) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
        _ ≤ N^2 := by nlinarith only [Nat.mul_le_mul_right N hd]
    nlinarith
  have up := (four_pow_lt_mul_centralBinom N hN).trans_le
    (Nat.mul_le_mul_left N (centralBinom_le_bin N (by omega)))
  have H := up.trans_le (Nat.mul_le_mul (show N ≤ 2^n by omega)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _)))
  rw [show (4:ℕ) = 2^2 from rfl, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at H
  have ul := (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp H
  nlinarith only [ul, hs, hd, Nat.div_mul_le_self (2*N) 3, show n ≤ n^2 by nlinarith]

/-- The paper's P_k and S_n; the latter is a set of distinct integers. -/
def primes (k : ℕ) := (Ico (2^(k-1)) (2^k)).filter Nat.Prime

noncomputable def promise (n k : ℕ) := (Ico (2^(n-1)) (2^n)).filter fun x =>
  ∃ r ∈ primes k, ∃ q : ℕ, q.Prime ∧ x = r*q

variable {n k r x q : ℕ}

theorem mem_primes (hr : r ∈ primes k) : 2^(k-1) ≤ r ∧ r < 2^k ∧ r.Prime := by
  simpa only [primes, mem_filter, mem_Ico, and_assoc] using hr

private theorem dbl (hk : 0 < k) : (2:ℕ)^k = 2*2^(k-1) := by
  conv_lhs => rw [← Nat.succ_pred_eq_of_pos hk, pow_succ']
  rfl

private theorem first_factor (hp : r.Prime) (hq : q.Prime) (hlt : r < q) : (r*q).minFac = r := by
  have h2 := hp.two_le
  have hl := Nat.minFac_le_of_dvd h2 (dvd_mul_right r q)
  have hpr := Nat.minFac_prime (show r*q ≠ 1 by nlinarith)
  rcases hpr.dvd_mul.mp (Nat.minFac_dvd (r*q)) with h | h
  · exact ((Nat.dvd_prime hp).mp h).resolve_left hpr.ne_one
  · have := ((Nat.dvd_prime hq).mp h).resolve_left hpr.ne_one
    omega

theorem promise_factor (hsep : k+k < n) (hx : x ∈ promise n k) :
    x < 2^n ∧ x.minFac ∈ primes k ∧ ∃ q : ℕ, q.Prime ∧ x.minFac < q ∧ x = x.minFac*q := by
  obtain ⟨h, r, hr, q, hq, rfl⟩ := mem_filter.mp hx
  obtain ⟨h0,h1⟩ := mem_Ico.mp h
  obtain ⟨_,hrk,hp⟩ := mem_primes hr
  have hlt : r < q := by
    by_contra! hh
    have hw : 2^k * 2^k ≤ (2:ℕ)^(n-1) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_lt.mpr (hw.trans h0)) (Nat.mul_lt_mul_of_lt_of_le hrk (hh.trans hrk.le) (by positivity))
  rw [first_factor hp hq hlt]; exact ⟨h1,hr,q,hq,hlt,rfl⟩

theorem promise_card (hk : 3 ≤ k) (hsep : k+k < n)
    (hbig : 128*n^2 ≤ (2:ℕ)^(k-1)) :
    2^n ≤ 72*n*k*(promise n k).card := by
  have hn : 0 < n := by omega
  have hk' : 0 < k := by omega
  have hk2 : 2^k = 2*2^(k-1) := dbl hk'
  have hn2 : 2^n = 2*2^(n-1) := dbl hn
  have hsmall : 2^k ≤ 6*k*(primes k).card := by
    have hsub : primeBin (2^(k-1)) ⊆ primes k := by
      intro r hr
      obtain ⟨h,hp⟩ := mem_filter.mp hr
      obtain ⟨hl,hu⟩ := mem_Ioc.mp h
      have hne : r ≠ 2^k := by rintro rfl; exact Nat.Prime.not_prime_pow (by omega) hp
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl.le, by omega⟩,hp⟩
    have H := bin_density k (2^(k-1)) hk' ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (show k ≤ n by omega) _)).trans hbig) hk2.ge
    linarith only [hk2,H.trans (Nat.mul_le_mul_left _ (card_le_card hsub))]
  let T := promise n k
  have fiber (r : ℕ) (hr : r ∈ primes k) : 2^n ≤
      12*2^k*n*(T.filter (fun x => x.minFac = r)).card := by
    obtain ⟨_,hrk,hp⟩ := mem_primes hr
    let M := (2^(n-1)-1)/r
    have hM : r*M < 2^(n-1) := by
      have := Nat.mul_div_le (2^(n-1)-1) r
      have : 0 < (2:ℕ)^(n-1) := by positivity
      unfold M; omega
    have hM' : 2^(n-1) ≤ r*(M+1) := by
      have h := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self M)
      rw [mul_comm, Nat.succ_eq_add_one] at h; omega
    have hlarge : 2^k ≤ M := by
      have hw : r*2^k < (2:ℕ)^(n-1) := by
        refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hrk (by positivity : 0 < 2^k)) ?_
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (hw.trans_le hM'))
    have hbig' : 2^(k-1) ≤ M := by omega
    have hcard : (primeBin M).card ≤ (T.filter (fun x => x.minFac = r)).card := by
      apply card_le_card_of_injOn (r*·) _ (fun q _ q' _ he => Nat.eq_of_mul_eq_mul_left hp.pos he)
      intro q hq
      obtain ⟨h,hp'⟩ := mem_filter.mp hq
      obtain ⟨hl,hu⟩ := mem_Ioc.mp h
      have hm : r*q ∈ T := by
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hM'.trans (Nat.mul_le_mul_left r hl),?_⟩,r,hr,q,hp',rfl⟩
        nlinarith only [hM, hn2, Nat.mul_le_mul_left r hu]
      exact mem_filter.mpr ⟨hm,first_factor hp hp' (by omega)⟩
    have hb := bin_density n M hn (hbig.trans hbig')
      (by have := Nat.le_mul_of_pos_left M hp.pos; omega)
    have H := hb.trans (Nat.mul_le_mul_left _ hcard)
    have H' : 2^n ≤ 4*2^k*M := by
      have hm : 1 ≤ M := (show 0 < 2^(k-1) by positivity).trans_le hbig'
      nlinarith only [hn2, hM', Nat.mul_le_mul_right (M+1) hrk.le, Nat.mul_le_mul_left (2^k) hm]
    exact H'.trans (by nlinarith only [Nat.mul_le_mul_left (4*2^k) H])
  have hf := sum_le_sum fiber
  rw [sum_const, smul_eq_mul, ← mul_sum] at hf
  have eq := sum_fiberwise_of_maps_to (s := T) (t := primes k) (g := Nat.minFac)
    (fun _ hx => (promise_factor hsep hx).2.1) (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at eq
  rw [eq] at hf
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^k)
  change 2^k * 2^n ≤ 2^k * (72*n*k*T.card)
  nlinarith only [Nat.mul_le_mul_right (2^n) hsmall, Nat.mul_le_mul_left (6*k) hf]

#print axioms promise_card
end ModularFactorBounds
